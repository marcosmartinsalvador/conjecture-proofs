import conjectures.hibbard_deletion_coin.Trees
import conjectures.hibbard_deletion_coin.StampsT
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Function.Basic

/-! From trees to stamps. -/

namespace Coin

open Finset Function

variable {n T : ℕ}

/-- The keys of the tree are the keys in the slots, and every key is at least as old as the keys
below it. -/
structure Inv (θ : ℕ) (t : BinaryTree ℕ) (c b : Fin n → ℕ) : Prop where
  sorted : t.Sorted
  mem : ∀ a, a ∈ t.keys ↔ ∃ k, c k = a
  lt : ∀ k, b k < θ
  inj : Injective b
  heap : ∃ β : ℕ → ℕ, (∀ k, β (c k) = b k) ∧ t.Heap β

/-- The rule for the deletions: the coin counts for all of them, or as in the textbooks. -/
def joinOf : Bool → Bool → BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ
  | false => BinaryTree.fullJoin
  | true => BinaryTree.textbookJoin

/-- The tree after the updates in the list. -/
def trt (x : Bool) (t : BinaryTree ℕ) (c : Fin n → ℕ) : List (Fin n × Bool × ℕ) → BinaryTree ℕ
  | [] => t
  | p :: l => trt x ((t.delete (joinOf x p.2.1) (c p.1)).insert p.2.2) (update c p.1 p.2.2) l

lemma Inv.nb {θ : ℕ} {t : BinaryTree ℕ} {c b : Fin n → ℕ} (h : Inv θ t c b) (e : Bool)
    (j k : Fin n) : BinaryTree.NB e t (c j) (c k) ↔ IsNb e c j k := by
  unfold BinaryTree.NB IsNb
  cases e
  · simp only [Bool.false_eq_true, ite_false]
    refine and_congr Iff.rfl ⟨fun g x hx => g _ ((h.mem _).2 ⟨x, rfl⟩) hx, fun g z hz hzx => ?_⟩
    obtain ⟨x, rfl⟩ := (h.mem z).1 hz
    exact g x hzx
  · simp only [ite_true]
    refine and_congr Iff.rfl ⟨fun g x hx => g _ ((h.mem _).2 ⟨x, rfl⟩) hx, fun g z hz hzx => ?_⟩
    obtain ⟨x, rfl⟩ := (h.mem z).1 hz
    exact g x hzx

lemma Inv.step0 {θ : ℕ} {t : BinaryTree ℕ} {c b : Fin n → ℕ} (h : Inv θ t c b) (hc : Injective c)
    {j : Fin n} {v : ℕ} (hc' : Injective (update c j v)) (e : Bool) :
    Inv (θ + 1) ((t.delete (BinaryTree.fullJoin e) (c j)).insert v) (update c j v) (bstep θ c b j e) := by
  classical
  have hmem : ∀ y, y ∈ (t.delete (BinaryTree.fullJoin e) (c j)).keys ↔ ∃ k, k ≠ j ∧ c k = y := by
    intro y
    rw [BinaryTree.mem_keys_delete h.sorted, h.mem]
    constructor
    · rintro ⟨h1, k, rfl⟩
      exact ⟨k, fun hk => h1 (by rw [hk]), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨fun h1 => hk (hc h1), k, rfl⟩
  have hnew : v ∉ (t.delete (BinaryTree.fullJoin e) (c j)).keys := by
    rw [hmem]
    rintro ⟨k, hk, hk'⟩
    have := @hc' k j (by rw [update_of_ne hk, update_self, hk'])
    exact hk this
  obtain ⟨β, hβ, hH⟩ := h.heap
  refine ⟨BinaryTree.sorted_insert (BinaryTree.sorted_delete h.sorted) hnew, fun a => ?_,
    fun k => ?_, ?_, extend (update c j v) (bstep θ c b j e) 0, fun k => hc'.extend_apply _ _ k, ?_⟩
  · rw [BinaryTree.mem_keys_insert, hmem]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨j, update_self ..⟩
      · exact ⟨k, update_of_ne hk ..⟩
    · rintro ⟨k, hk⟩
      by_cases hkj : k = j
      · subst hkj; rw [update_self] at hk; exact Or.inl hk.symm
      · rw [update_of_ne hkj] at hk; exact Or.inr ⟨k, hkj, hk⟩
  · have := h.lt k
    unfold bstep; split_ifs <;> omega
  · have hnb : ∀ x y, IsNb e c j x → IsNb e c j y → x = y := by
      intro x y hx hy
      apply hc
      unfold IsNb at hx hy
      cases e
      · simp only [Bool.false_eq_true, ite_false] at hx hy
        exact le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
      · simp only [ite_true] at hx hy
        exact le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
    intro x y hxy
    have b1 := h.lt x
    have b2 := h.lt y
    have b3 := h.lt j
    have b4 : b x = b y → x = y := fun h' => h.inj h'
    have b5 : b x = b j → x = j := fun h' => h.inj h'
    have b6 : b y = b j → y = j := fun h' => h.inj h'
    unfold bstep at hxy
    split_ifs at hxy with g1 g2 g3 g4 g5 g6 g7 g8
    · rw [g1, g2]
    all_goals first | omega | exact hnb x y ‹_› ‹_›
  · have e1 : ∀ k, k ≠ j → extend (update c j v) (bstep θ c b j e) 0 (c k) =
        bstep θ c b j e k := by
      intro k hk
      have := hc'.extend_apply (bstep θ c b j e) 0 k
      rwa [update_of_ne hk] at this
    have e2 : extend (update c j v) (bstep θ c b j e) 0 v = θ := by
      have := hc'.extend_apply (bstep θ c b j e) 0 j
      rw [update_self] at this
      rw [this]; unfold bstep; simp
    refine BinaryTree.Heap.insert ?_ ?_
    · refine hH.delete h.sorted ((h.mem _).2 ⟨j, rfl⟩) ?_ ?_
      · intro y hy hyx hnb
        obtain ⟨k, rfl⟩ := (h.mem y).1 hy
        have hk : k ≠ j := fun hk => hyx (by rw [hk])
        rw [h.nb] at hnb
        rw [e1 k hk, hβ, hβ]; unfold bstep
        rw [ite_eq_right hk, ite_eq_left hnb]
      · intro y hy hyx hnb
        obtain ⟨k, rfl⟩ := (h.mem y).1 hy
        have hk : k ≠ j := fun hk => hyx (by rw [hk])
        rw [h.nb] at hnb
        rw [e1 k hk, hβ]; unfold bstep
        rw [ite_eq_right hk, ite_eq_right hnb]
    · intro y hy
      obtain ⟨k, hk, rfl⟩ := (hmem y).1 hy
      rw [e1 k hk, e2]
      have := h.lt k
      unfold bstep; split_ifs <;> omega

lemma Inv.step (x : Bool) {θ : ℕ} {t : BinaryTree ℕ} {c b : Fin n → ℕ} (h : Inv θ t c b)
    (hc : Injective c) {j : Fin n} {v : ℕ} (hc' : Injective (update c j v)) (e : Bool) :
    Inv (θ + 1) ((t.delete (joinOf x e) (c j)).insert v) (update c j v) (stepS x θ c b j e) := by
  classical
  cases x
  · exact h.step0 hc hc' e
  obtain ⟨β, hβ, hH⟩ := h.heap
  obtain ⟨d, h1, h2⟩ := BinaryTree.textbook_full e h.sorted hH (by
    intro y hy z hz hyz
    obtain ⟨k, rfl⟩ := (h.mem y).1 hy
    obtain ⟨k', rfl⟩ := (h.mem z).1 hz
    rw [hβ, hβ] at hyz
    rw [h.inj hyz]) ((h.mem _).2 ⟨j, rfl⟩)
  have h3 : bstepT θ c b j e = bstep θ c b j d := by
    funext u
    unfold bstepT bstep
    by_cases hu : u = j
    · rw [ite_eq_left hu, ite_eq_left hu]
    rw [ite_eq_right hu, ite_eq_right hu]
    rcases h2 with ⟨rfl, y, hy, h2, h4⟩ | h2
    · obtain ⟨k, rfl⟩ := (h.mem y).1 hy
      rw [h.nb] at h2
      rw [hβ, hβ] at h4
      by_cases hn : IsNb d c j u
      · rw [ite_eq_left hn, ite_eq_left ⟨hn, k, h2, h4⟩]
      · rw [ite_eq_right hn, ite_eq_right fun h => hn h.1]
    · have h5 : ∀ k, IsNb d c j k → b k ≤ b j := by
        intro k hk
        have := h2 (c k) ((h.mem _).2 ⟨k, rfl⟩) ((h.nb _ _ _).2 hk)
        rwa [hβ, hβ] at this
      have h6 : (if IsNb d c j u then min (b u) (b j) else b u) = b u := by
        split_ifs with hn
        · exact min_eq_left (h5 u hn)
        · rfl
      rw [h6]
      split_ifs with hn
      · obtain ⟨hn, k, hk, hk'⟩ := hn
        by_cases hde : d = e
        · subst hde; exact min_eq_left (h5 u hn)
        · have : (!e) = d := by cases d <;> cases e <;> simp_all
          rw [this] at hk
          have := h5 k hk; omega
      · rfl
  change Inv (θ + 1) ((t.delete (BinaryTree.textbookJoin e) (c j)).insert v) (update c j v)
    (bstepT θ c b j e)
  rw [h1, h3]
  exact h.step0 hc hc' d

lemma Inv.run (x : Bool) {l : List (Fin n × Bool × ℕ)} :
    ∀ {θ : ℕ} {t : BinaryTree ℕ} {c b : Fin n → ℕ},
    Inv θ t c b → Good c l → Inv (θ + l.length) (trt x t c l) (krun c l) (runS x θ c b l) := by
  induction l with
  | nil => intro θ t c b h _; rw [runS_nil]; exact h
  | cons p l ih =>
    intro θ t c b h hg
    have := ih (h.step x hg.1 hg.2.inj p.2.1) hg.2
    rw [List.length_cons, show θ + (l.length + 1) = θ + 1 + l.length by ring, runS_cons]
    exact this

/-- The keys as a function on all numbers. -/
def ext {N : ℕ} (κ : Fin N → ℕ) (i : ℕ) : ℕ := if h : i < N then κ ⟨i, h⟩ else 0

lemma insertAll_congr {f g : ℕ → ℕ} {m : ℕ} (h : ∀ i < m, f i = g i) :
    insertAll f m = insertAll g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [insertAll, insertAll, ih fun i hi => h i (by omega), h m (by omega)]

lemma inv_insertAll (c : Fin n → ℕ) (hc : Injective c) (m : ℕ) (hm : m ≤ n) :
    (insertAll (ext c) m).Sorted ∧
      (∀ a, a ∈ (insertAll (ext c) m).keys ↔ ∃ k : Fin n, k.1 < m ∧ c k = a) ∧
      (insertAll (ext c) m).Heap (extend c (fun k => (k : ℕ)) 0) := by
  induction m with
  | zero => exact ⟨by simp [insertAll, BinaryTree.Sorted, BinaryTree.keys],
      fun a => by simp [insertAll, BinaryTree.keys], trivial⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hx : ext c m = c ⟨m, hm⟩ := by unfold ext; rw [dite_eq_left_of_eq_true]; simpa using hm
    have hnot : ext c m ∉ (insertAll (ext c) m).keys := by
      rw [h2, hx]
      rintro ⟨k, hk, hk'⟩
      have := congrArg Fin.val (hc hk')
      simp only at this
      omega
    refine ⟨BinaryTree.sorted_insert h1 hnot, fun a => ?_, h3.insert fun y hy => ?_⟩
    · rw [insertAll, BinaryTree.mem_keys_insert, h2, hx]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩)
        · exact ⟨⟨m, hm⟩, by simp, rfl⟩
        · exact ⟨k, by omega, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
        · exact Or.inr ⟨k, h, rfl⟩
        · left; congr 1; exact Fin.ext h
    · obtain ⟨k, hk, rfl⟩ := (h2 y).1 hy
      rw [hx, hc.extend_apply, hc.extend_apply]
      exact hk.le

/-- The first tree. -/
lemma inv_start (c : Fin n → ℕ) (hc : Injective c) :
    Inv n (insertAll (ext c) n) c (fun k => (k : ℕ)) := by
  obtain ⟨h1, h2, h3⟩ := inv_insertAll c hc n le_rfl
  exact ⟨h1, fun a => (h2 a).trans ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, k.2, hk⟩⟩,
    fun k => k.2, Fin.val_injective, _, fun k => hc.extend_apply _ _ k, h3⟩

/-- The sum of the depths is at most the number of pairs. -/
lemma Inv.depth {θ : ℕ} {t : BinaryTree ℕ} {c b : Fin n → ℕ} (h : Inv θ t c b) {P : ℕ → Prop}
    (hP : ∀ x, P x) : t.depthSum 0 ≤ cnt P c b + cntL P c b := by
  classical
  obtain ⟨β, hβ, hH⟩ := h.heap
  rw [← BinaryTree.card_above h.sorted]
  unfold cnt cntL
  refine le_trans ?_ (card_union_le _ _)
  refine le_trans (card_le_card ?_) (card_image_le (f := fun q : Fin n × Fin n => (c q.1, c q.2)))
  intro q hq
  obtain ⟨h1, h2⟩ := BinaryTree.mem_above hq
  obtain ⟨i, hi⟩ := (h.mem _).1 h1
  obtain ⟨v, hv⟩ := (h.mem _).1 h2
  have h3 := hH.above h.sorted hq
  rw [mem_image]
  refine ⟨(i, v), ?_, by simp [hi, hv]⟩
  rw [← hi, ← hv] at h3
  have h4 : ∀ x, min (c i) (c v) ≤ c x → c x ≤ max (c i) (c v) → b v ≤ b x := by
    intro x a1 a2
    have := h3 (c x) ((h.mem _).2 ⟨x, rfl⟩) a1 a2
    rwa [hβ, hβ] at this
  rw [mem_union, mem_filter, mem_filter]
  rcases le_total (c i) (c v) with g | g
  · exact Or.inl ⟨mem_univ _, g, hP _, fun x a1 a2 =>
      h4 x (by rw [min_eq_left g]; exact a1) (by rw [max_eq_right g]; exact a2)⟩
  · exact Or.inr ⟨mem_univ _, g, hP _, fun x a1 a2 =>
      h4 x (by rw [min_eq_right g]; exact a1) (by rw [max_eq_left g]; exact a2)⟩

lemma Inv.keys_length {θ : ℕ} {t : BinaryTree ℕ} {c b : Fin n → ℕ} (h : Inv θ t c b)
    (hc : Injective c) : t.keys.length = n := by
  have h1 : t.keys.toFinset = univ.image c := by
    ext a; rw [List.mem_toFinset, h.mem, mem_image]; simp
  rw [← List.toFinset_card_of_nodup (h.sorted.imp fun h => h.ne), h1,
    card_image_of_injective _ hc, card_univ, Fintype.card_fin]

/-! ### Ranks and slots -/

/-- Updates in which the key to delete is given by its rank. -/
def rrun (x : Bool) (t : BinaryTree ℕ) : List (ℕ × Bool × ℕ) → BinaryTree ℕ
  | [] => t
  | p :: l => rrun x ((t.delete (joinOf x p.2.1) (t.keys.getD p.1 0)).insert p.2.2) l

lemma rrun_append (x : Bool) (t : BinaryTree ℕ) (l l' : List (ℕ × Bool × ℕ)) :
    rrun x t (l ++ l') = rrun x (rrun x t l) l' := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih => simp only [List.cons_append, rrun, ih]

lemma afterUpdates_eq (x : Bool) (key pick : ℕ → ℕ) (coin : ℕ → Bool) (T : ℕ) :
    afterUpdates (joinOf x) n key pick coin T =
      rrun x (insertAll key n) ((List.range T).map fun j => (pick j, coin j, key (n + j))) := by
  induction T with
  | zero => rfl
  | succ T ih => rw [List.range_succ, List.map_append, rrun_append, ← ih]; rfl

/-- Summing over ranks is the same as summing over slots. -/
lemma sum_rank {θ : ℕ} {t : BinaryTree ℕ} {c b : Fin n → ℕ} (h : Inv θ t c b) (hc : Injective c)
    (G : ℕ → ℝ) : ∑ r : Fin n, G (t.keys.getD r 0) = ∑ i, G (c i) := by
  have hlen := h.keys_length hc
  have hnd : t.keys.Nodup := h.sorted.imp fun h => h.ne
  have h1 : ∑ i, G (c i) = ∑ a ∈ t.keys.toFinset, G a := by
    have : t.keys.toFinset = univ.image c := by
      ext a; rw [List.mem_toFinset, h.mem, mem_image]; simp
    rw [this, sum_image fun a _ b _ hab => hc hab]
  rw [h1, List.sum_toFinset _ hnd]
  have h2 : t.keys = List.ofFn fun r : Fin n => t.keys.getD r 0 := by
    refine List.ext_getElem (by simp [hlen]) fun i hi hi' => ?_
    simp [hi]
  conv_rhs => rw [h2]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

/-- The keys that are still to come are new and different. -/
structure Fresh (c : Fin n → ℕ) (us : Fin T → ℕ) : Prop where
  inj : Injective c
  inj' : Injective us
  ne : ∀ k j, c k ≠ us j

lemma Fresh.upd {c : Fin n → ℕ} {us : Fin (T + 1) → ℕ} (h : Fresh c us) (i : Fin n) :
    Fresh (update c i (us 0)) (fun j => us j.succ) where
  inj := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · subst ha; rw [update_self, update_of_ne hb] at hab; exact absurd hab.symm (h.ne _ _)
    · subst hb; rw [update_self, update_of_ne ha] at hab; exact absurd hab (h.ne _ _)
    · rw [update_of_ne ha, update_of_ne hb] at hab; exact h.inj hab
  inj' := fun a b hab => Fin.succ_injective _ (h.inj' hab)
  ne := by
    intro k j
    by_cases hk : k = i
    · subst hk; rw [update_self]; exact fun h' => (Fin.succ_ne_zero j).symm (h.inj' h')
    · rw [update_of_ne hk]; exact h.ne _ _

lemma Fresh.good {c : Fin n → ℕ} {us : Fin T → ℕ} (h : Fresh c us) (i : Fin T → Fin n)
    (ε : Fin T → Bool) : Good c (List.ofFn fun j => (i j, ε j, us j)) := by
  induction T generalizing c with
  | zero => simpa [Good] using h.inj
  | succ T ih =>
    rw [List.ofFn_succ]
    exact ⟨h.inj, ih (h.upd (i 0)) (fun j => i j.succ) (fun j => ε j.succ)⟩

lemma ranks_slots (x : Bool) (Ψ : BinaryTree ℕ → ℝ) (ε : Fin T → Bool) {θ : ℕ} {t : BinaryTree ℕ}
    {c b : Fin n → ℕ} (h : Inv θ t c b) {us : Fin T → ℕ} (hf : Fresh c us) :
    ∑ d : Fin T → Fin n, Ψ (rrun x t (List.ofFn fun j => ((d j : ℕ), ε j, us j))) =
      ∑ i : Fin T → Fin n, Ψ (trt x t c (List.ofFn fun j => (i j, ε j, us j))) := by
  induction T generalizing θ t c b with
  | zero => simp [rrun, trt]
  | succ T ih =>
    have e : ∀ F : (Fin (T + 1) → Fin n) → ℝ, ∑ d, F d =
        ∑ a : Fin n, ∑ d : Fin T → Fin n, F (Fin.cons a d) := by
      intro F
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n) _ _ fun _ => rfl).symm
    rw [e, e]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, rrun, trt]
    rw [sum_rank h hf.inj (fun a => ∑ d : Fin T → Fin n,
      Ψ (rrun x ((t.delete (joinOf x (ε 0)) a).insert (us 0))
        (List.ofFn fun j => ((d j : ℕ), ε j.succ, us j.succ))))]
    exact sum_congr rfl fun i _ =>
      ih (fun j => ε j.succ) (h.step x hf.inj (hf.upd i).inj (ε 0)) (hf.upd i)

/-! ### The sum over the slots -/

/-- The first keys. -/
def fst (κ : Fin (n + T) → ℕ) : Fin n → ℕ := fun k => κ (Fin.castAdd T k)

/-- The updates. -/
def lst (κ : Fin (n + T) → ℕ) (i : Fin T → Fin n) (ε : Fin T → Bool) : List (Fin n × Bool × ℕ) :=
  List.ofFn fun j => (i j, ε j, κ (Fin.natAdd n j))

lemma fresh_of {κ : Fin (n + T) → ℕ} (hκ : Injective κ) :
    Fresh (fst κ) (fun j => κ (Fin.natAdd n j)) where
  inj := fun a b h => Fin.castAdd_injective n T (hκ h)
  inj' := fun a b h => Fin.natAdd_injective T n (hκ h)
  ne := by
    intro k j h
    have := congrArg Fin.val (hκ h)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega

/-- The number of pairs after random updates, for given keys, slots and coins. -/
noncomputable def one (x : Bool) (P : ℕ → Prop) (κ : Fin (n + T) → ℕ) (i : Fin T → Fin n)
    (ε : Fin T → Bool) : ℕ :=
  cnt P (krun (fst κ) (lst κ i ε)) (runS x n (fst κ) (fun k => (k : ℕ)) (lst κ i ε))

/-- The same on the other side. -/
noncomputable def oneL (x : Bool) (P : ℕ → Prop) (κ : Fin (n + T) → ℕ) (i : Fin T → Fin n)
    (ε : Fin T → Bool) : ℕ :=
  cntL P (krun (fst κ) (lst κ i ε)) (runS x n (fst κ) (fun k => (k : ℕ)) (lst κ i ε))

/-- The depths after random updates, as trees with slots. -/
lemma sum_depth (x : Bool) (Ψ : BinaryTree ℕ → ℝ) {κ : Fin (n + T) → ℕ} (hκ : Injective κ)
    (ε : Fin T → Bool) :
    ∑ d : Fin T → Fin n, Ψ (afterUpdates (joinOf x) n (ext κ)
      (fun t => if h : t < T then d ⟨t, h⟩ else 0)
      (fun t => if h : t < T then ε ⟨t, h⟩ else false) T) =
    ∑ i : Fin T → Fin n, Ψ (trt x (insertAll (ext (fst κ)) n) (fst κ) (lst κ i ε)) := by
  have h0 : insertAll (ext κ) n = insertAll (ext (fst κ)) n := by
    refine insertAll_congr fun i hi => ?_
    have h1 : i < n + T := by omega
    simp only [ext, hi, h1, dite_true, fst]
    rfl
  have h1 : ∀ d : Fin T → Fin n, afterUpdates (joinOf x) n (ext κ)
      (fun t => if h : t < T then d ⟨t, h⟩ else 0)
      (fun t => if h : t < T then ε ⟨t, h⟩ else false) T =
        rrun x (insertAll (ext (fst κ)) n)
          (List.ofFn fun j => ((d j : ℕ), ε j, κ (Fin.natAdd n j))) := by
    intro d
    rw [afterUpdates_eq, h0]
    congr 1
    refine List.ext_getElem (by simp) fun i hi hi' => ?_
    have h2 : i < T := by simpa using hi
    have h3 : n + i < n + T := by omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, h2, dite_true, ext, h3]
    rfl
  simp only [h1]
  exact ranks_slots x Ψ ε (inv_start _ (fresh_of hκ).inj) (fresh_of hκ)

/-- What a tree after random updates is like. -/
lemma inv_end (x : Bool) {κ : Fin (n + T) → ℕ} (hκ : Injective κ) (i : Fin T → Fin n) (ε : Fin T → Bool) :
    ((trt x (insertAll (ext (fst κ)) n) (fst κ) (lst κ i ε)).depthSum 0 ≤
      one x (fun _ => True) κ i ε + oneL x (fun _ => True) κ i ε) ∧
    (trt x (insertAll (ext (fst κ)) n) (fst κ) (lst κ i ε)).keys.length = n := by
  have hg := (fresh_of hκ).good i ε
  have h := (inv_start _ (fresh_of hκ).inj).run x hg
  exact ⟨h.depth fun _ => trivial, h.keys_length (good_run hg)⟩

end Coin
