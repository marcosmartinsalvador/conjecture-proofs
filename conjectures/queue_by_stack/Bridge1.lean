import conjectures.queue_by_stack.Classical
import conjectures.queue_by_stack.CStep1

/-!
# From the general step data to the step functions of `Classical.lean`, part 1

A step function of `Classical.lean` has edges `e : Fin (N + 1) → ℝ` (monotone) and values
`u : Fin N → ℂ`. Its real and imaginary parts are real step functions; the jumps of a real
step function `u : Fin N → ℝ` are `jumpR u`, they sum to `0`, and
* `stepR e (jumpR u)` is the function that equals `u j` on `[e j, e (j+1))` and `0` elsewhere;
* `∫ (stepR e (jumpR u))^n = ∑ j, cellWidth e j * u j ^ n` for `n ≠ 0`;
* `stepHilbert e u = hilbR e (jumps of Re u) + i · hilbR e (jumps of Im u)`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

/-- The jumps of a real step function with values `u` (as `jump`, for real values). -/
def jumpR {N : ℕ} (u : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  (if h : k.val < N then u ⟨k.val, h⟩ else 0) -
    (if h : 0 < k.val then u ⟨k.val - 1, by omega⟩ else 0)

namespace Bridge1

/-- Summation by parts against the jumps. -/
theorem sum_jumpR_mul {N : ℕ} (u : Fin N → ℝ) (G : Fin (N + 1) → ℝ) :
    ∑ k, jumpR u k * G k = ∑ j : Fin N, u j * (G j.castSucc - G j.succ) := by
  unfold jumpR
  simp only [sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    simp
  · rw [Fin.sum_univ_succ]
    simp

theorem sum_jumpR {N : ℕ} (u : Fin N → ℝ) : ∑ k, jumpR u k = 0 := by
  have := sum_jumpR_mul u (fun _ => 1)
  simpa using this

theorem jump_re {N : ℕ} (u : Fin N → ℂ) (k : Fin (N + 1)) :
    (jump u k).re = jumpR (fun j => (u j).re) k := by
  unfold jump jumpR
  split_ifs <;> simp

theorem jump_im {N : ℕ} (u : Fin N → ℂ) (k : Fin (N + 1)) :
    (jump u k).im = jumpR (fun j => (u j).im) k := by
  unfold jump jumpR
  split_ifs <;> simp

theorem jumpR_const_mul {N : ℕ} (t : ℝ) (u : Fin N → ℝ) (k : Fin (N + 1)) :
    jumpR (fun j => t * u j) k = t * jumpR u k := by
  unfold jumpR
  split_ifs <;> ring

theorem cellWidth_nonneg {N : ℕ} {e : Fin (N + 1) → ℝ} (he : Monotone e) (j : Fin N) :
    0 ≤ cellWidth e j := by
  unfold cellWidth
  have : e j.castSucc ≤ e j.succ := he (Fin.castSucc_le_succ j)
  linarith

/-- `stepR e (jumpR u)` is the step function with value `u j` on `[e j, e (j+1))`. -/
theorem stepR_jumpR {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e) (u : Fin N → ℝ) (x : ℝ) :
    stepR e (jumpR u) x = ∑ j : Fin N, if e j.castSucc ≤ x ∧ x < e j.succ then u j else 0 := by
  have h1 : stepR e (jumpR u) x = ∑ k, jumpR u k * (if e k ≤ x then 1 else 0) := by
    unfold stepR
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  rw [h1, sum_jumpR_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : e j.castSucc ≤ e j.succ := he (Fin.castSucc_le_succ j)
  by_cases ha : e j.castSucc ≤ x <;> by_cases hb : e j.succ ≤ x
  · simp [ha, hb, not_lt.2 hb]
  · simp [ha, hb, lt_of_not_ge hb]
  · exact absurd (hm.trans hb) ha
  · simp [ha, hb]

private theorem disjoint_cells {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e) (x : ℝ)
    (i j : Fin N) (hij : i < j) (hi : e i.castSucc ≤ x ∧ x < e i.succ)
    (hj : e j.castSucc ≤ x ∧ x < e j.succ) : False := by
  have hle : i.succ ≤ j.castSucc := by
    rw [Fin.le_iff_val_le_val]
    simp only [Fin.val_succ, Fin.val_castSucc]
    exact hij
  have := he hle
  linarith [hi.2, hj.1]

private theorem pow_sum_cells {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e) (u : Fin N → ℝ)
    (n : ℕ) (hn : n ≠ 0) (x : ℝ) :
    (∑ j : Fin N, if e j.castSucc ≤ x ∧ x < e j.succ then u j else 0) ^ n =
      ∑ j : Fin N, if e j.castSucc ≤ x ∧ x < e j.succ then u j ^ n else 0 := by
  by_cases h : ∃ j : Fin N, e j.castSucc ≤ x ∧ x < e j.succ
  · obtain ⟨j, hj⟩ := h
    have hother : ∀ i : Fin N, i ≠ j → ¬ (e i.castSucc ≤ x ∧ x < e i.succ) := by
      intro i hi hc
      rcases lt_or_gt_of_ne hi with h' | h'
      · exact disjoint_cells e he x i j h' hc hj
      · exact disjoint_cells e he x j i h' hj hc
    rw [Finset.sum_eq_single j (fun i _ hi => ite_eq_right_iff.2 (fun hc => absurd hc (hother i hi))) (by simp),
      Finset.sum_eq_single j (fun i _ hi => ite_eq_right_iff.2 (fun hc => absurd hc (hother i hi))) (by simp)]
    simp [hj]
  · push Not at h
    have h' : ∀ j : Fin N, ¬ (e j.castSucc ≤ x ∧ x < e j.succ) := fun j hc => absurd hc.2 (not_lt.2 (h j hc.1))
    simp only [h', ite_false, Finset.sum_const_zero]
    exact zero_pow hn

theorem integral_stepR_pow {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e) (u : Fin N → ℝ)
    (n : ℕ) (hn : n ≠ 0) :
    ∫ x : ℝ, stepR e (jumpR u) x ^ n = ∑ j : Fin N, cellWidth e j * u j ^ n := by
  have hpt : ∀ x, stepR e (jumpR u) x ^ n =
      ∑ j : Fin N, (Set.Ico (e j.castSucc) (e j.succ)).indicator (fun _ => u j ^ n) x := by
    intro x
    rw [stepR_jumpR e he, pow_sum_cells e he u n hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Set.indicator_apply, Set.mem_Ico]
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_indicator_const _ measurableSet_Ico]
    simp only [MeasureTheory.measureReal_def, Real.volume_Ico, smul_eq_mul]
    change (ENNReal.ofReal (cellWidth e j)).toReal * u j ^ n = cellWidth e j * u j ^ n
    rw [ENNReal.toReal_ofReal (cellWidth_nonneg he j)]
  · intro j _
    exact (MeasureTheory.integrable_indicator_iff measurableSet_Ico).2
      (MeasureTheory.integrableOn_const (by simp [Real.volume_Ico]))

theorem stepHilbert_eq {N : ℕ} (e : Fin (N + 1) → ℝ) (u : Fin N → ℂ) (x : ℝ) :
    stepHilbert e u x =
      (hilbR e (jumpR fun j => (u j).re) x : ℂ) + I * (hilbR e (jumpR fun j => (u j).im) x : ℂ) := by
  apply Complex.ext
  · simp [stepHilbert, hilbR, Complex.re_sum, jump_re]
  · simp [stepHilbert, hilbR, Complex.im_sum, jump_im]

end Bridge1

end

end QueueByStack.Analysis
