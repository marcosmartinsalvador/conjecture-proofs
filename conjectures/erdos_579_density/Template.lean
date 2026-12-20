import conjectures.erdos_579_density.Defs
import Mathlib.Tactic.Linarith

open SimpleGraph Finset Classical
noncomputable section
namespace Oct

variable {I B X : Type}

lemma count_sum [Fintype I] (f : I → Prop) :
    countP f = ∑ i, if f i then 1 else 0 := card_filter _ _

lemma count_prod [Fintype I] [Fintype X] (f : X × I → Prop) :
    countP f = ∑ x, countP (fun i => f (x,i)) := by
  simp only [count_sum, Fintype.sum_prod_type]

lemma count_le [Fintype I] (f : I → Prop) : countP f ≤ Fintype.card I :=
  card_le_univ _

lemma pick [Fintype I] (f : I → Prop) (s : Finset I) (h : s.card < countP f) :
    ∃ i, f i ∧ i ∉ s := by
  by_contra! h'
  exact h.not_ge (card_le_card (fun i hi => h' i (mem_filter.mp hi).2))

/-- The possible coordinates of a path on a fixed pair of ends. -/
def bad (R : SimpleGraph B) (S : B → Finset I) (p : B × B) : Finset I :=
  (S p.1).filter (fun i => p.1 ≠ p.2 ∧ ∃ w, R.Adj p.1 w ∧ R.Adj p.2 w ∧ i ∈ S w ∧ i ∈ S p.2)

def banned (R : SimpleGraph B) (S : B → Finset I) (U : Finset B) : Finset I :=
  (U ×ˢ U).biUnion (bad R S)

lemma banned_size {R : SimpleGraph B} {S : B → Finset I} {t : ℕ}
    (hr : ShortFree R) (hs : ∀ z w, R.Adj z w → (S z ∩ S w).card < t)
    {U : Finset B} (hu : U.card < t) : (banned R S U).card ≤ t * t * t := by
  have aux (p : B × B) : (bad R S p).card ≤ t := by
    by_cases hn : (bad R S p).Nonempty
    · obtain ⟨i, hi⟩ := hn
      obtain ⟨_, hne, w, hw, hw', _⟩ := mem_filter.mp hi
      apply le_trans _ (hs _ _ hw).le
      apply card_le_card
      intro j hj
      obtain ⟨h1, _, v, hv, hv', h2⟩ := mem_filter.mp hj
      have := hr.2 _ _ _ _ hne hv hv' hw hw'
      exact mem_inter.mpr ⟨h1, this ▸ h2.1⟩
    · simp [not_nonempty_iff_eq_empty.mp hn]
  calc
    _ ≤ ∑ p ∈ U ×ˢ U, (bad R S p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ U ×ˢ U, t := sum_le_sum (fun p _ => aux p)
    _ = U.card * U.card * t := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hu.le hu.le)

def template (R : SimpleGraph B) (S : B → Finset I) (Y : X → Finset B) (t : ℕ) :
    SimpleGraph (X × I) where
  Adj a b := (overlap Y t).Adj a.1 b.1 ∧ a.2 ≠ b.2 ∧
    a.2 ∉ banned R S (Y a.1 ∩ Y b.1) ∧ b.2 ∉ banned R S (Y a.1 ∩ Y b.1)
  symm := by
    constructor
    intro a b hab
    rw [inter_comm]
    exact ⟨hab.1.symm, hab.2.1.symm, hab.2.2.2, hab.2.2.1⟩
  loopless := ⟨fun _ h => h.2.1 rfl⟩

lemma template_small [Fintype I] [Fintype X] {R : SimpleGraph B}
    {S : B → Finset I} {Y : X → Finset B} {h t : ℕ}
    (hd : h * (t * t * t + 1) ≤ Fintype.card I)
    (hr : ShortFree R) (hs : ∀ z w, R.Adj z w → (S z ∩ S w).card < t)
    (hy : Small (overlap Y t) h 1) :
    Small (template R S Y t) h 2 := by
  intro f hf
  let fib (x : X) (i : I) := f (x, i)
  let pop (x : X) := Fintype.card I < h * countP (fib x)
  have many (x : X) (hx : pop x) : t * t * t + 1 < countP (fib x) :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hd hx)
  have hind : ∀ x y, pop x → pop y → ¬ (overlap Y t).Adj x y := by
    intro x y hx hy' hxy
    let D := banned R S (Y x ∩ Y y)
    have hD : D.card ≤ t * t * t := banned_size hr hs hxy.2
    obtain ⟨i, hi, hid⟩ := pick _ D (lt_trans (Nat.lt_succ_of_le hD) (many x hx))
    have hiD : (insert i D).card ≤ t * t * t + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right hD _)
    obtain ⟨j, hj, hjd⟩ := pick _ _ (lt_of_le_of_lt hiD (many y hy'))
    exact hf _ _ hi hj ⟨hxy, fun e => hjd (mem_insert.mpr (.inl e.symm)), hid,
      fun h' => hjd (mem_insert_of_mem h')⟩
  have hpop := hy pop hind
  rw [one_mul, count_sum] at hpop
  have bnd (x : X) : h * countP (fib x) ≤
      Fintype.card I + (if pop x then 1 else 0) * (h * Fintype.card I) := by
    split
    · rw [one_mul]
      exact (Nat.mul_le_mul_left h (count_le _)).trans (Nat.le_add_left _ _)
    · rw [zero_mul, add_zero]
      exact le_of_not_gt (by assumption)
  rw [count_prod, mul_sum, Fintype.card_prod]
  apply le_trans (sum_le_sum (fun x _ => bnd x))
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, smul_eq_mul]
  have := Nat.mul_le_mul_right (Fintype.card I) hpop
  nlinarith
end Oct
