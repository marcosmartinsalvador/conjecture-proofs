import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Order.Interval.Finset.Fin

/-! The age of a key: when a key is deleted, its neighbour on the chosen side takes over its age,
if that neighbour is younger. Here only the order of the keys matters. -/

namespace Coin

open Finset Function

variable {n : ℕ}

/-- `u` is the next key after `j` on the side `e`. -/
def IsNb (e : Bool) (c : Fin n → ℕ) (j u : Fin n) : Prop :=
  if e then c j < c u ∧ ∀ x, c j < c x → c u ≤ c x else c u < c j ∧ ∀ x, c x < c j → c x ≤ c u

open Classical in
/-- The new stamps, after the key in slot `j` is deleted with the coin `e`; the new key of slot `j`
gets the stamp `θ`. -/
noncomputable def bstep (θ : ℕ) (c b : Fin n → ℕ) (j : Fin n) (e : Bool) (u : Fin n) : ℕ :=
  if u = j then θ else if IsNb e c j u then min (b u) (b j) else b u

/-- The keys after the updates in the list. -/
def krun (c : Fin n → ℕ) : List (Fin n × Bool × ℕ) → Fin n → ℕ
  | [] => c
  | p :: l => krun (update c p.1 p.2.2) l

/-- The stamps after the updates in the list. -/
noncomputable def brun (θ : ℕ) (c b : Fin n → ℕ) : List (Fin n × Bool × ℕ) → Fin n → ℕ
  | [] => b
  | p :: l => brun (θ + 1) (update c p.1 p.2.2) (bstep θ c b p.1 p.2.1) l

/-- Where the ages are after one update. -/
def tstep (c : Fin n → ℕ) (A : Fin n → Fin n → Prop) (j : Fin n) (e : Bool) (a u : Fin n) : Prop :=
  u ≠ j ∧ (A a u ∨ A a j ∧ IsNb e c j u)

/-- Where the ages are after the updates in the list. -/
def trun (c : Fin n → ℕ) (A : Fin n → Fin n → Prop) :
    List (Fin n × Bool × ℕ) → Fin n → Fin n → Prop
  | [] => A
  | p :: l => trun (update c p.1 p.2.2) (tstep c A p.1 p.2.1) l

/-- The keys are different at all times. -/
def Good (c : Fin n → ℕ) : List (Fin n × Bool × ℕ) → Prop
  | [] => Injective c
  | p :: l => Injective c ∧ Good (update c p.1 p.2.2) l

lemma Good.inj {c : Fin n → ℕ} {l : List (Fin n × Bool × ℕ)} (h : Good c l) : Injective c := by
  cases l with
  | nil => exact h
  | cons p l => exact h.1

lemma krun_append (c : Fin n → ℕ) (l l' : List (Fin n × Bool × ℕ)) :
    krun c (l ++ l') = krun (krun c l) l' := by
  induction l generalizing c with
  | nil => rfl
  | cons p l ih => simp only [List.cons_append, krun, ih]

lemma brun_append (θ : ℕ) (c b : Fin n → ℕ) (l l' : List (Fin n × Bool × ℕ)) :
    brun θ c b (l ++ l') = brun (θ + l.length) (krun c l) (brun θ c b l) l' := by
  induction l generalizing c b θ with
  | nil => rfl
  | cons p l ih =>
    simp only [List.cons_append, krun, brun, ih, List.length_cons]
    congr 1; omega

lemma good_append {c : Fin n → ℕ} {l l' : List (Fin n × Bool × ℕ)} :
    Good c (l ++ l') ↔ Good c l ∧ Good (krun c l) l' := by
  induction l generalizing c with
  | nil => exact ⟨fun h => ⟨h.inj, h⟩, fun h => h.2⟩
  | cons p l ih => simp only [List.cons_append, krun, Good, ih, and_assoc]

lemma good_run {c : Fin n → ℕ} {l : List (Fin n × Bool × ℕ)} (h : Good c l) :
    Injective (krun c l) := by
  have := (good_append (l' := [])).1 (by rwa [List.append_nil])
  exact this.2

/-- Stamps are smaller than the clock. -/
lemma brun_lt {θ : ℕ} {c b : Fin n → ℕ} (h : ∀ a, b a < θ) (l : List (Fin n × Bool × ℕ)) :
    ∀ u, brun θ c b l u < θ + l.length := by
  induction l generalizing θ c b with
  | nil => simpa [brun] using h
  | cons p l ih =>
    intro u
    have := ih (θ := θ + 1) (c := update c p.1 p.2.2) (b := bstep θ c b p.1 p.2.1) (by
      intro a
      have h1 := h a
      unfold bstep
      split_ifs <;> omega) u
    simp only [brun, List.length_cons]; omega

/-- A stamp from before is the stamp of one of the ages that are there. -/
lemma trun_brun {θ : ℕ} {β : Fin n → ℕ} (hβ : ∀ a, β a < θ) (l : List (Fin n × Bool × ℕ)) :
    ∀ (θ' : ℕ) (c b : Fin n → ℕ) (A : Fin n → Fin n → Prop), θ ≤ θ' →
      (∀ a u, A a u → b u ≤ β a) → (∀ u, b u < θ → ∃ a, A a u ∧ b u = β a) →
      (∀ a u, trun c A l a u → brun θ' c b l u ≤ β a) ∧
        ∀ u, brun θ' c b l u < θ → ∃ a, trun c A l a u ∧ brun θ' c b l u = β a := by
  induction l with
  | nil => intro θ' c b A _ h1 h2; exact ⟨h1, h2⟩
  | cons p l ih =>
    intro θ' c b A hθ h1 h2
    refine ih (θ' + 1) _ _ _ (by omega) ?_ ?_
    · rintro a u ⟨hu, h | ⟨h, h'⟩⟩
      · have := h1 a u h
        unfold bstep; rw [ite_eq_right hu]
        split_ifs
        · exact (min_le_left _ _).trans this
        · exact this
      · have := h1 a _ h
        unfold bstep; rw [ite_eq_right hu, ite_eq_left h']
        exact (min_le_right _ _).trans this
    · intro u hu
      unfold bstep at hu ⊢
      by_cases huj : u = p.1
      · rw [ite_eq_left huj] at hu; omega
      · rw [ite_eq_right huj] at hu ⊢
        by_cases hnb : IsNb p.2.1 c p.1 u
        · rw [ite_eq_left hnb] at hu ⊢
          rcases le_total (b u) (b p.1) with h | h
          · rw [min_eq_left h] at hu ⊢
            obtain ⟨a, ha, ha'⟩ := h2 u hu
            exact ⟨a, ⟨huj, Or.inl ha⟩, ha'⟩
          · rw [min_eq_right h] at hu ⊢
            obtain ⟨a, ha, ha'⟩ := h2 _ hu
            exact ⟨a, ⟨huj, Or.inr ⟨ha, hnb⟩⟩, ha'⟩
        · rw [ite_eq_right hnb] at hu ⊢
          obtain ⟨a, ha, ha'⟩ := h2 u hu
          exact ⟨a, ⟨huj, Or.inl ha⟩, ha'⟩

/-- The ages stay in order, and each is at one place. -/
lemma trun_mono (c0 : Fin n → ℕ) (l : List (Fin n × Bool × ℕ)) :
    ∀ (c : Fin n → ℕ) (A : Fin n → Fin n → Prop), Good c l →
      (∀ a a' u u', A a u → A a' u' → c0 a < c0 a' → c u ≤ c u') →
      (∀ a u u', A a u → A a u' → u = u') →
      (∀ a a' u u', trun c A l a u → trun c A l a' u' → c0 a < c0 a' →
        krun c l u ≤ krun c l u') ∧ ∀ a u u', trun c A l a u → trun c A l a u' → u = u' := by
  induction l with
  | nil => intro c A _ h1 h2; exact ⟨h1, h2⟩
  | cons p l ih =>
    obtain ⟨j, e, v⟩ := p
    intro c A hg h1 h2
    have hinj : Injective c := hg.1
    have hne : ∀ u, u ≠ j → c u ≠ c j := fun u hu h => hu (hinj h)
    refine ih _ _ hg.2 ?_ ?_
    · rintro a a' u u' ⟨hu, h⟩ ⟨hu', h'⟩ haa
      rw [update_of_ne hu, update_of_ne hu']
      have g1 := hne u hu
      have g2 := hne u' hu'
      rcases h with h | ⟨h, hb⟩ <;> rcases h' with h' | ⟨h', hb'⟩
      · exact h1 a a' u u' h h' haa
      · have g := h1 a a' u j h h' haa
        unfold IsNb at hb'
        cases e
        · simp only [Bool.false_eq_true, ite_false] at hb'
          exact hb'.2 u (by omega)
        · simp only [ite_true] at hb'
          have := hb'.1; omega
      · have g := h1 a a' j u' h h' haa
        unfold IsNb at hb
        cases e
        · simp only [Bool.false_eq_true, ite_false] at hb
          have := hb.1; omega
        · simp only [ite_true] at hb
          exact hb.2 u' (by omega)
      · unfold IsNb at hb hb'
        cases e
        · simp only [Bool.false_eq_true, ite_false] at hb hb'
          exact hb'.2 u hb.1
        · simp only [ite_true] at hb hb'
          exact hb.2 u' hb'.1
    · rintro a u u' ⟨hu, h⟩ ⟨hu', h'⟩
      rcases h with h | ⟨h, hb⟩ <;> rcases h' with h' | ⟨h', hb'⟩
      · exact h2 a u u' h h'
      · exact absurd (h2 a u j h h') hu
      · exact absurd (h2 a u' j h' h) hu'
      · unfold IsNb at hb hb'
        cases e
        · simp only [Bool.false_eq_true, ite_false] at hb hb'
          exact hinj (le_antisymm (hb'.2 u hb.1) (hb.2 u' hb'.1))
        · simp only [ite_true] at hb hb'
          exact hinj (le_antisymm (hb.2 u' hb'.1) (hb'.2 u hb.1))

/-! ### Only the order matters -/

/-- The same order, up to the names `τ` of the slots, and reversed if `r`. -/
def SameOrd (r : Bool) (τ : Equiv.Perm (Fin n)) (c c' : Fin n → ℕ) : Prop :=
  ∀ x y, c x < c y ↔ if r then c' (τ y) < c' (τ x) else c' (τ x) < c' (τ y)

/-- Two runs with the same order at all times. -/
def Same (r : Bool) (τ : Equiv.Perm (Fin n)) : (Fin n → ℕ) → List (Fin n × Bool × ℕ) →
    (Fin n → ℕ) → List (Fin n × Bool × ℕ) → Prop
  | c, [], c', [] => SameOrd r τ c c'
  | c, p :: l, c', p' :: l' => SameOrd r τ c c' ∧ p'.1 = τ p.1 ∧ p'.2.1 = xor r p.2.1 ∧
      Same r τ (update c p.1 p.2.2) l (update c' p'.1 p'.2.2) l'
  | _, _, _, _ => False

lemma SameOrd.nb {r : Bool} {τ : Equiv.Perm (Fin n)} {c c' : Fin n → ℕ} (h : SameOrd r τ c c')
    (e : Bool) (j u : Fin n) : IsNb (xor r e) c' (τ j) (τ u) ↔ IsNb e c j u := by
  have h1 : ∀ x y, c' x < c' y ↔ if r then c (τ.symm y) < c (τ.symm x) else
      c (τ.symm x) < c (τ.symm y) := by
    intro x y
    have a1 := h (τ.symm x) (τ.symm y)
    have a2 := h (τ.symm y) (τ.symm x)
    simp only [Equiv.apply_symm_apply] at a1 a2
    cases r
    · simpa using a1.symm
    · simpa using a2.symm
  have h2 : ∀ P : Fin n → Prop, (∀ x, P (τ.symm x)) ↔ ∀ x, P x := fun P =>
    ⟨fun h x => by simpa using h (τ x), fun h x => h _⟩
  unfold IsNb
  cases r <;> cases e <;>
    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true, ite_true,
      Bool.false_eq_true, ite_false, ← not_lt, h1, Equiv.symm_apply_apply]
  · rw [h2 fun x => c x < c j → ¬ c u < c x]
  · rw [h2 fun x => c j < c x → ¬ c x < c u]
  · rw [h2 fun x => c x < c j → ¬ c u < c x]
  · rw [h2 fun x => c j < c x → ¬ c x < c u]

lemma Same.ord {r : Bool} {τ : Equiv.Perm (Fin n)} : ∀ {l l' : List (Fin n × Bool × ℕ)}
    {c c' : Fin n → ℕ}, Same r τ c l c' l' → SameOrd r τ (krun c l) (krun c' l')
  | [], [], _, _, h => h
  | _ :: l, _ :: l', _, _, h => Same.ord (l := l) (l' := l') h.2.2.2
  | [], _ :: _, _, _, h => absurd h id
  | _ :: _, [], _, _, h => absurd h id

lemma Same.brun {r : Bool} {τ : Equiv.Perm (Fin n)} : ∀ {l l' : List (Fin n × Bool × ℕ)}
    {θ : ℕ} {c c' b b' : Fin n → ℕ}, Same r τ c l c' l' → (∀ u, b' (τ u) = b u) →
    ∀ u, Coin.brun θ c' b' l' (τ u) = Coin.brun θ c b l u
  | [], [], _, _, _, _, _, _, hb => hb
  | p :: l, p' :: l', θ, c, c', b, b', h, hb => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine Same.brun (l := l) (l' := l') h4 fun u => ?_
    unfold bstep
    rw [h2, h3, hb, hb]
    simp only [EmbeddingLike.apply_eq_iff_eq]
    by_cases hnb : IsNb p.2.1 c p.1 u
    · rw [ite_eq_left hnb, ite_eq_left ((h1.nb p.2.1 p.1 u).2 hnb)]
    · rw [ite_eq_right hnb, ite_eq_right fun h' => hnb ((h1.nb p.2.1 p.1 u).1 h')]
  | [], _ :: _, _, _, _, _, _, h, _ => absurd h id
  | _ :: _, [], _, _, _, _, _, h, _ => absurd h id

/-! ### Counting pairs -/

open Classical in
/-- The number of pairs `i, v` such that `v` is at or after `i` and has the smallest stamp from `i`
to `v`, and this stamp satisfies `P`. -/
noncomputable def cnt (P : ℕ → Prop) (c b : Fin n → ℕ) : ℕ :=
  (univ.filter fun q : Fin n × Fin n => c q.1 ≤ c q.2 ∧ P (b q.2) ∧
    ∀ x, c q.1 ≤ c x → c x ≤ c q.2 → b q.2 ≤ b x).card

open Classical in
/-- The same with `v` at or before `i`. -/
noncomputable def cntL (P : ℕ → Prop) (c b : Fin n → ℕ) : ℕ :=
  (univ.filter fun q : Fin n × Fin n => c q.2 ≤ c q.1 ∧ P (b q.2) ∧
    ∀ x, c q.2 ≤ c x → c x ≤ c q.1 → b q.2 ≤ b x).card

lemma SameOrd.cnt {τ : Equiv.Perm (Fin n)} {c c' b b' : Fin n → ℕ} (h : SameOrd false τ c c')
    (hb : ∀ u, b' (τ u) = b u) (P : ℕ → Prop) : Coin.cnt P c b = Coin.cnt P c' b' := by
  classical
  unfold Coin.cnt
  refine card_bij' (fun q _ => (τ q.1, τ q.2)) (fun q _ => (τ.symm q.1, τ.symm q.2)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and, ← not_lt, h _ _, Bool.false_eq_true, ite_false,
      ← hb] at hq ⊢
    refine ⟨hq.1, hq.2.1, fun x => ?_⟩
    have := hq.2.2 (τ.symm x)
    simpa using this
  · intro q hq
    simp only [mem_filter, mem_univ, true_and, ← not_lt, h _ _, Bool.false_eq_true, ite_false,
      ← hb, Equiv.apply_symm_apply] at hq ⊢
    exact ⟨hq.1, hq.2.1, fun x => hq.2.2 (τ x)⟩
  · intro q _; simp
  · intro q _; simp

lemma SameOrd.cntL {τ : Equiv.Perm (Fin n)} {c c' b b' : Fin n → ℕ} (h : SameOrd true τ c c')
    (hb : ∀ u, b' (τ u) = b u) (P : ℕ → Prop) : Coin.cntL P c b = Coin.cnt P c' b' := by
  classical
  unfold Coin.cnt Coin.cntL
  refine card_bij' (fun q _ => (τ q.1, τ q.2)) (fun q _ => (τ.symm q.1, τ.symm q.2)) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and, ← not_lt, h _ _, ite_true, ← hb] at hq ⊢
    refine ⟨hq.1, hq.2.1, fun x h1 h2 => ?_⟩
    have := hq.2.2 (τ.symm x)
    simp only [Equiv.apply_symm_apply] at this
    exact this h2 h1
  · intro q hq
    simp only [mem_filter, mem_univ, true_and, ← not_lt, h _ _, ite_true, ← hb,
      Equiv.apply_symm_apply] at hq ⊢
    exact ⟨hq.1, hq.2.1, fun x h1 h2 => hq.2.2 (τ x) h2 h1⟩
  · intro q _; simp
  · intro q _; simp

/-- Splitting by the stamp. -/
lemma cnt_le_add {P P1 P2 : ℕ → Prop} (h : ∀ x, P x → P1 x ∨ P2 x) (c b : Fin n → ℕ) :
    cnt P c b ≤ cnt P1 c b + cnt P2 c b := by
  classical
  unfold cnt
  refine le_trans (card_le_card fun q hq => ?_) (card_union_le _ _)
  rw [mem_filter] at hq
  rw [mem_union, mem_filter, mem_filter]
  rcases h _ hq.2.2.1 with h1 | h1
  · exact Or.inl ⟨hq.1, hq.2.1, h1, hq.2.2.2⟩
  · exact Or.inr ⟨hq.1, hq.2.1, h1, hq.2.2.2⟩

end Coin
