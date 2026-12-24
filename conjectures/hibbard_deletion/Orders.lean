import conjectures.hibbard_deletion.Lower

/-! From random orders and random ranks to random keys and random slots. -/

namespace HD

open Finset Function

variable {n T : ℕ}

/-- The keys as a function on all numbers. -/
def ext {N : ℕ} (κ : Fin N → ℕ) (i : ℕ) : ℕ := if h : i < N then κ ⟨i, h⟩ else 0

/-- The tree of the first keys. -/
def start (c : Fin n → ℕ) : BinaryTree ℕ := insertAll (ext c) n

lemma insertAll_congr {f g : ℕ → ℕ} {m : ℕ} (h : ∀ i < m, f i = g i) :
    insertAll f m = insertAll g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [insertAll, insertAll, ih fun i hi => h i (by omega), h m (by omega)]

lemma inv_insertAll (c : Fin n → ℕ) (hc : Injective c) (m : ℕ) (hm : m ≤ n) :
    (insertAll (ext c) m).Sorted ∧
      ∀ a, a ∈ (insertAll (ext c) m).keys ↔ ∃ k : Fin n, k.1 < m ∧ c k = a := by
  induction m with
  | zero => exact ⟨by simp [insertAll, BinaryTree.Sorted, BinaryTree.keys],
      fun a => by simp [insertAll, BinaryTree.keys]⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hx : ext c m = c ⟨m, hm⟩ := by unfold ext; rw [dite_eq_left_of_eq_true]; simpa using hm
    have hnot : ext c m ∉ (insertAll (ext c) m).keys := by
      rw [h2, hx]
      rintro ⟨k, hk, hk'⟩
      have := congrArg Fin.val (hc hk')
      simp only at this
      omega
    refine ⟨BinaryTree.sorted_insert h1 hnot, fun a => ?_⟩
    rw [insertAll, BinaryTree.mem_keys_insert, h2, hx]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨⟨m, hm⟩, by simp, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact Or.inr ⟨k, h, rfl⟩
      · left; congr 1; exact Fin.ext h

lemma inv_start (c : Fin n → ℕ) (hc : Injective c) : Inv (start c) c := by
  obtain ⟨h1, h2⟩ := inv_insertAll c hc n le_rfl
  exact ⟨h1, fun a => (h2 a).trans ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ => ⟨k, k.2, hk⟩⟩⟩

/-! ### Ranks and slots -/

/-- Updates in which the key to delete is given by its rank. -/
def rrun (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (t : BinaryTree ℕ) :
    List (ℕ × ℕ) → BinaryTree ℕ
  | [] => t
  | p :: l => rrun join ((t.delete join (t.keys.getD p.1 0)).insert p.2) l

variable {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ}

lemma rrun_append (t : BinaryTree ℕ) (l l' : List (ℕ × ℕ)) :
    rrun join t (l ++ l') = rrun join (rrun join t l) l' := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih => simp only [List.cons_append, rrun, ih]

lemma afterUpdates_eq (key pick : ℕ → ℕ) (T : ℕ) :
    afterUpdates join n key pick T =
      rrun join (insertAll key n) ((List.range T).map fun j => (pick j, key (n + j))) := by
  induction T with
  | zero => rfl
  | succ T ih => rw [List.range_succ, List.map_append, rrun_append, ← ih]; rfl

/-- Summing over ranks is the same as summing over slots. -/
lemma sum_rank {t : BinaryTree ℕ} {c : Fin n → ℕ} (h : Inv t c) (hc : Injective c) (G : ℕ → ℝ) :
    ∑ r : Fin n, G (t.keys.getD r 0) = ∑ i, G (c i) := by
  have hlen := keys_length h hc
  have hnd : t.keys.Nodup := h.1.imp fun h => h.ne
  have h1 : ∑ i, G (c i) = ∑ a ∈ t.keys.toFinset, G a := by
    have : t.keys.toFinset = univ.image c := by
      ext a; rw [List.mem_toFinset, h.2, mem_image]; simp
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

lemma Fresh.good {c : Fin n → ℕ} {us : Fin T → ℕ} (h : Fresh c us) (i : Fin T → Fin n) :
    Good c (List.ofFn fun j => (i j, us j)) := by
  induction T generalizing c with
  | zero => simpa [Good] using h.inj
  | succ T ih =>
    rw [List.ofFn_succ]
    exact ⟨h.inj, ih (h.upd (i 0)) (fun j => i j.succ)⟩

lemma ranks_slots (hj : BinaryTree.Keeps join) (Ψ : BinaryTree ℕ → ℝ) {t : BinaryTree ℕ}
    {c : Fin n → ℕ} (h : Inv t c) {us : Fin T → ℕ} (hf : Fresh c us) :
    ∑ d : Fin T → Fin n, Ψ (rrun join t (List.ofFn fun j => ((d j : ℕ), us j))) =
      ∑ i : Fin T → Fin n, Ψ (trun join t c (List.ofFn fun j => (i j, us j))) := by
  induction T generalizing t c with
  | zero => simp [rrun, trun]
  | succ T ih =>
    have e : ∀ F : (Fin (T + 1) → Fin n) → ℝ, ∑ d, F d =
        ∑ a : Fin n, ∑ d : Fin T → Fin n, F (Fin.cons a d) := by
      intro F
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n) _ _ fun _ => rfl).symm
    rw [e, e]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, rrun, trun]
    rw [sum_rank h hf.inj (fun a => ∑ d : Fin T → Fin n,
      Ψ (rrun join ((t.delete join a).insert (us 0))
        (List.ofFn fun j => ((d j : ℕ), us j.succ))))]
    exact sum_congr rfl fun i _ =>
      ih (inv_step hj h hf.inj (hf.upd i).inj) (hf.upd i)

/-! ### The sum over the slots -/

/-- The first keys. -/
def fst (κ : Fin (n + T) → ℕ) : Fin n → ℕ := fun k => κ (Fin.castAdd T k)

/-- The updates. -/
def snd (κ : Fin (n + T) → ℕ) (i : Fin T → Fin n) : List (Fin n × ℕ) :=
  List.ofFn fun j => (i j, κ (Fin.natAdd n j))

/-- The sum over all choices of slots. -/
noncomputable def total (F : (Fin n → ℕ) → List (Fin n × ℕ) → ℝ) (κ : Fin (n + T) → ℕ) : ℝ :=
  ∑ i : Fin T → Fin n, F (fst κ) (snd κ i)

lemma fresh_of {κ : Fin (n + T) → ℕ} (hκ : Injective κ) :
    Fresh (fst κ) (fun j => κ (Fin.natAdd n j)) where
  inj := fun a b h => Fin.castAdd_injective n T (hκ h)
  inj' := fun a b h => Fin.natAdd_injective T n (hκ h)
  ne := by
    intro k j h
    have := congrArg Fin.val (hκ h)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega

/-- The depths after random updates, for given keys. -/
noncomputable def deep (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (c : Fin n → ℕ)
    (l : List (Fin n × ℕ)) : ℝ := ((trun join (start c) c l).depthSum 0 : ℝ)

lemma total_eq (hj : BinaryTree.Keeps join) {κ : Fin (n + T) → ℕ} (hκ : Injective κ) :
    ∑ d : Fin T → Fin n, ((afterUpdates join n (ext κ)
      (fun t => if h : t < T then d ⟨t, h⟩ else 0) T).depthSum 0 : ℝ) = total (deep join) κ := by
  have h0 : insertAll (ext κ) n = start (fst κ) := by
    refine insertAll_congr fun i hi => ?_
    have h1 : i < n + T := by omega
    simp only [ext, hi, h1, dite_true, fst]
    rfl
  have h1 : ∀ d : Fin T → Fin n, afterUpdates join n (ext κ)
      (fun t => if h : t < T then d ⟨t, h⟩ else 0) T =
        rrun join (start (fst κ)) (List.ofFn fun j => ((d j : ℕ), κ (Fin.natAdd n j))) := by
    intro d
    rw [afterUpdates_eq, h0]
    congr 1
    refine List.ext_getElem (by simp) fun i hi hi' => ?_
    have h2 : i < T := by simpa using hi
    have h3 : n + i < n + T := by omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, h2, dite_true, ext, h3]
    rfl
  simp only [h1]
  exact ranks_slots hj (fun t => (t.depthSum 0 : ℝ)) (inv_start _ (fresh_of hκ).inj) (fresh_of hκ)

/-! ### Only the order of the keys matters -/

lemma start_map {e : ℕ → ℕ} (he : StrictMono e) (c : Fin n → ℕ) :
    start (fun k => e (c k)) = (start c).map e := by
  have h : ∀ m ≤ n, insertAll (ext fun k => e (c k)) m = (insertAll (ext c) m).map e := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      have h1 : m < n := hm
      rw [insertAll, insertAll, ih (by omega), BinaryTree.map_insert he]
      simp only [ext, h1, dite_true]
  exact h n le_rfl

lemma trun_map (hb : BinaryTree.Blind join) {e : ℕ → ℕ} (he : StrictMono e) (t : BinaryTree ℕ)
    (c : Fin n → ℕ) (l : List (Fin n × ℕ)) :
    trun join (t.map e) (fun k => e (c k)) (l.map fun p => (p.1, e p.2)) =
      (trun join t c l).map e := by
  induction l generalizing t c with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, trun]
    rw [← BinaryTree.map_delete hb he, ← BinaryTree.map_insert he, ← ih]
    congr 1
    ext k
    by_cases hk : k = p.1
    · subst hk; simp
    · simp [hk]

lemma total_map (hb : BinaryTree.Blind join) {e : ℕ → ℕ} (he : StrictMono e)
    (κ : Fin (n + T) → ℕ) : total (deep join) (fun k => e (κ k)) = total (deep join) κ := by
  refine sum_congr rfl fun i _ => ?_
  have h1 : fst (fun k => e (κ k)) = fun k => e (fst κ k) := rfl
  have h2 : snd (fun k => e (κ k)) i = (snd κ i).map fun p => (p.1, e p.2) := by
    simp only [snd, List.map_ofFn]; rfl
  unfold deep
  rw [h1, h2, start_map he, trun_map hb he, BinaryTree.depthSum_map]

/-- Different keys are the values of an increasing function at a permutation. -/
lemma exists_order {N M : ℕ} {K : Fin N → ℕ} (hK : Injective K) (hM : ∀ k, K k ≤ M) :
    ∃ (e : ℕ → ℕ) (τ : Equiv.Perm (Fin N)), StrictMono e ∧ ∀ k, K k = e (τ k) := by
  classical
  have hcard : (univ.image K).card = N := by
    rw [card_image_of_injective _ hK, card_univ, Fintype.card_fin]
  set o := (univ.image K).orderEmbOfFin hcard with ho
  have h1 : ∀ k, ∃ j, o j = K k := by
    intro k
    have h2 : K k ∈ Set.range o := by
      rw [ho, range_orderEmbOfFin]
      simp
    exact h2
  choose τ0 hτ using h1
  have hinj : Injective τ0 := fun a b hab => hK (by rw [← hτ a, ← hτ b, hab])
  have hle : ∀ j, o j ≤ M := by
    intro j
    have : o j ∈ univ.image K := orderEmbOfFin_mem _ _ _
    obtain ⟨k, _, hk⟩ := mem_image.1 this
    rw [← hk]; exact hM k
  refine ⟨fun x => if h : x < N then o ⟨x, h⟩ else M + 1 + x,
    Equiv.ofBijective τ0 (Finite.injective_iff_bijective.1 hinj), ?_, ?_⟩
  · intro x y hxy
    by_cases hy : y < N
    · have hx : x < N := by omega
      simp only [hx, hy, dite_true]
      exact o.strictMono (by simpa using hxy)
    · by_cases hx : x < N
      · simp only [hx, hy, dite_true, dite_false]
        have := hle ⟨x, hx⟩
        omega
      · simp only [hx, hy, dite_false]; omega
  · intro k
    simp only [Equiv.ofBijective_apply, Fin.is_lt, dite_true, Fin.eta, hτ]

/-- The average over the orders is the average over the different keys. -/
lemma sum_perm (hb : BinaryTree.Blind join) {M : ℕ} (I : Finset (Fin (n + T) → ℕ))
    (hI : ∀ K, K ∈ I ↔ Injective K ∧ ∀ k, K k ∈ Icc 1 M) :
    ((n + T).factorial : ℝ) * ∑ K ∈ I, total (deep join) K =
      I.card * ∑ σ : Equiv.Perm (Fin (n + T)), total (deep join) (fun k => (σ k : ℕ)) := by
  have h1 : ∀ σ : Equiv.Perm (Fin (n + T)), ∑ K ∈ I, total (deep join) K =
      ∑ K ∈ I, total (deep join) (fun k => K (σ k)) := by
    intro σ
    refine sum_nbij' (fun K k => K (σ.symm k)) (fun K k => K (σ k)) ?_ ?_ ?_ ?_ ?_
    · intro K hK
      rw [hI] at hK ⊢
      exact ⟨hK.1.comp σ.symm.injective, fun k => hK.2 _⟩
    · intro K hK
      rw [hI] at hK ⊢
      exact ⟨hK.1.comp σ.injective, fun k => hK.2 _⟩
    · intro K _; ext k; simp
    · intro K _; ext k; simp
    · intro K _
      congr 1
      ext k; simp
  have h2 : ∀ K ∈ I, ∑ σ : Equiv.Perm (Fin (n + T)), total (deep join) (fun k => K (σ k)) =
      ∑ σ : Equiv.Perm (Fin (n + T)), total (deep join) (fun k => (σ k : ℕ)) := by
    intro K hK
    rw [hI] at hK
    obtain ⟨e, τ, he, hKe⟩ := exists_order hK.1 fun k => (mem_Icc.1 (hK.2 k)).2
    rw [← Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : Equiv.Perm (Fin (n + T)) => total (deep join) (fun k => (σ k : ℕ)))]
    refine sum_congr rfl fun σ _ => ?_
    have : (fun k => K (σ k)) = fun k => e ((Equiv.mulLeft τ σ : Equiv.Perm _) k : ℕ) := by
      ext k; rw [hKe]; rfl
    rw [this, total_map hb he (fun k => ((Equiv.mulLeft τ σ : Equiv.Perm _) k : ℕ))]
  calc _ = ∑ _σ : Equiv.Perm (Fin (n + T)), ∑ K ∈ I, total (deep join) K := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin (n + T)), ∑ K ∈ I, total (deep join) (fun k => K (σ k)) :=
        sum_congr rfl fun σ _ => h1 σ
    _ = ∑ K ∈ I, ∑ σ : Equiv.Perm (Fin (n + T)), total (deep join) (fun k => K (σ k)) := sum_comm
    _ = _ := by rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]

end HD
