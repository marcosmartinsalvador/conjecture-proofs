import conjectures.queue_by_stack.Toolkit1

/-!
# Toolkit, part 2: lists as unit step functions, and `JUnitAverage`

The rank `lrank Y W` maps each list into `[0, fibreCard)`, injectively when `Y` is injective,
so `listVals` lists the values of `g` on a list by rank. With `integral_unitHilbert` this gives
`JUnitAverage` (which does not need `Y` injective).
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

variable {m : ℕ}

namespace Toolkit2

variable {ι : Type} [DecidableEq ι]

theorem fibreCard_congr (W : Pt m → ι) {x y : Pt m} (h : W y = W x) :
    fibreCard W y = fibreCard W x := by
  unfold fibreCard; rw [h]

theorem lrank_lt_fibreCard (Y : Pt m → ℕ) (W : Pt m → ι) {x y : Pt m} (h : W y = W x) :
    lrank Y W y < fibreCard W x := by
  rw [← fibreCard_congr W h]
  unfold lrank fibreCard
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨y, by simp, by simp⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.1

theorem lrank_lt_of_lt (Y : Pt m → ℕ) (W : Pt m → ι) {x y : Pt m} (h : W x = W y)
    (hxy : Y x < Y y) : lrank Y W x < lrank Y W y := by
  unfold lrank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨x, by simp [h, hxy], by simp⟩
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨hz.1.trans h, hz.2.trans hxy⟩

theorem lrank_inj (Y : Pt m → ℕ) (W : Pt m → ι) (hY : Function.Injective Y) {x y : Pt m}
    (h : W x = W y) (hr : lrank Y W x = lrank Y W y) : x = y := by
  rcases lt_trichotomy (Y x) (Y y) with hl | he | hg
  · exact absurd hr (lrank_lt_of_lt Y W h hl).ne
  · exact hY he
  · exact absurd hr (lrank_lt_of_lt Y W h.symm hg).ne'

/-- Exchange the sum over ranks with the sum over the points of the list. -/
theorem sum_rank_swap {M : Type} [AddCommMonoid M] (Y : Pt m → ℕ) (W : Pt m → ι) (x : Pt m)
    (F : Pt m → ℕ → M) :
    ∑ j : Fin (fibreCard W x), ∑ y, (if W y = W x ∧ lrank Y W y = j.val then F y j.val else 0) =
      ∑ y, if W y = W x then F y (lrank Y W y) else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : W y = W x
  · simp only [hy, true_and, ite_true]
    have hl := lrank_lt_fibreCard Y W hy
    rw [Finset.sum_eq_single (⟨lrank Y W y, hl⟩ : Fin (fibreCard W x))]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
    · simp
  · simp [hy]

theorem J_eq_listVals (Y : Pt m → ℕ) (W : Pt m → ι) (g : Pt m → ℂ) (x : Pt m) :
    J Y W g x = ∑ j : Fin (fibreCard W x),
      ((kappa ((lrank Y W x : ℤ) - (j.val : ℤ)) : ℝ) : ℂ) *
        listVals Y W g (W x) (fibreCard W x) j := by
  unfold listVals
  simp_rw [Finset.mul_sum, mul_ite, mul_zero]
  rw [sum_rank_swap Y W x (fun y j => ((kappa ((lrank Y W x : ℤ) - (j : ℤ)) : ℝ) : ℂ) * g y)]
  rfl

/-- Each rank is taken by at most one point of a list, so the `q`-th power of the norm of a
list value is the sum of the `q`-th powers. -/
theorem norm_listVals_pow (Y : Pt m → ℕ) (W : Pt m → ι) (hY : Function.Injective Y)
    (g : Pt m → ℂ) (x : Pt m) (N : ℕ) (j : Fin N) {q : ℕ} (hq : q ≠ 0) :
    ‖listVals Y W g (W x) N j‖ ^ q =
      ∑ y, if W y = W x ∧ lrank Y W y = j.val then ‖g y‖ ^ q else 0 := by
  unfold listVals
  by_cases h : ∃ y0, W y0 = W x ∧ lrank Y W y0 = j.val
  · obtain ⟨y0, hy0⟩ := h
    have hu : ∀ y, W y = W x ∧ lrank Y W y = j.val → y = y0 := fun y hy =>
      lrank_inj Y W hY (hy.1.trans hy0.1.symm) (hy.2.trans hy0.2.symm)
    rw [Finset.sum_eq_single y0, Finset.sum_eq_single y0]
    · simp [hy0]
    · intro y _ hy; rw [ite_eq_right_iff]; exact fun h => absurd (hu y h) hy
    · simp
    · intro y _ hy; rw [ite_eq_right_iff]; exact fun h => absurd (hu y h) hy
    · simp
  · have h1 : ∀ y, ¬ (W y = W x ∧ lrank Y W y = j.val) := fun y hy => h ⟨y, hy⟩
    simp [h1, hq]

theorem cellWidth_unit (N : ℕ) (j : Fin N) :
    cellWidth (fun k : Fin (N + 1) => (k.val : ℝ)) j = 1 := by
  unfold cellWidth; simp

theorem unit_monotone (N : ℕ) : Monotone (fun k : Fin (N + 1) => (k.val : ℝ)) := by
  intro a b h; simp only; exact_mod_cast h

/-- `∫ |step function of the list of x|^q` is the sum of `‖g‖^q` over the list. -/
theorem stepPow_listVals (Y : Pt m → ℕ) (W : Pt m → ι) (hY : Function.Injective Y)
    (g : Pt m → ℂ) (x : Pt m) {q : ℕ} (hq : q ≠ 0) :
    stepPow q (fun k : Fin (fibreCard W x + 1) => (k.val : ℝ))
        (listVals Y W g (W x) (fibreCard W x)) =
      ∑ y, if W y = W x then ‖g y‖ ^ q else 0 := by
  unfold stepPow
  simp_rw [cellWidth_unit, one_mul, norm_listVals_pow Y W hY g x _ _ hq]
  exact sum_rank_swap Y W x (fun y _ => ‖g y‖ ^ q)

end Toolkit2

open Toolkit2 in
theorem jUnitAverage : JUnitAverage := by
  intro m Y ι _ W g x _
  rw [integral_unitHilbert, J_eq_listVals]

end

end QueueByStack.Analysis
