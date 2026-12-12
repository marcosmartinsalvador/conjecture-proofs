import conjectures.queue_by_stack.Prim2

/-!
# A primitive of `F_a' · F_c`, part 3: the imaginary part of `prim` on the real line

For real `x` different from all edges, as `ε → 0+`,

`Im prim e a c (x + iε) → stepR e c x · hilbR e a x + tfun e a c x / π`,

where `tfun e a c x = ∑_{e k < x < e l} (a k c l - a l c k) log |e l - e k|`.

From `Prim2`: the limit is `-(1/π) ∑ₖ ∑ₗ a k c l · limW x (e k) (e l)`. Since `∑ c = 0` the
base-point terms of `limW` drop out, and (for `x` not an edge)
* for `x < e k`: `∑ₗ c l log |min (e l) x - e k|
    = ∑_{e l < x} c l log |e l - e k| - stepR e c x · log |x - e k|`;
* for `e k < x`: `∑ₗ c l log |max (e l) x - e k|
    = ∑_{x < e l} c l log |e l - e k| + stepR e c x · log |x - e k|`.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

variable {ι : Type} [Fintype ι]

/-- The piecewise constant function behind Calderón's commutator on step functions. -/
def tfun (e a c : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ k, ∑ l, if e k < x ∧ x < e l then (a k * c l - a l * c k) * Real.log |e l - e k| else 0

namespace Prim3

private lemma term_eq (e a c : ι → ℝ) {x : ℝ} (hx : ∀ k, x ≠ e k) (k l : ι) :
    a k * c l * Prim2.limW x (e k) (e l) =
      a k * c l * (if x < e k then Real.log |x - e k| - Real.log |min 0 x - e k|
        else Real.log |max 0 x - e k|)
      - (if e l ≤ x then c l else 0) * (a k * Real.log |x - e k|)
      + (if x < e k ∧ e l < x then a k * c l * Real.log |e l - e k| else 0)
      - (if e k < x ∧ x < e l then a k * c l * Real.log |e l - e k| else 0) := by
  unfold Prim2.limW
  rcases lt_or_gt_of_ne (hx k) with hk | hk <;> rcases lt_or_gt_of_ne (hx l) with hl | hl
  · have h1 : ¬ e l ≤ x := not_le.mpr hl
    have h2 : ¬ e l < x := not_lt.mpr hl.le
    have h3 : ¬ e k < x := not_lt.mpr hk.le
    simp only [hk, hl, h1, h2, h3, ite_true, ite_false, and_false, false_and,
      min_eq_right hl.le]
    ring
  · have h1 : e l ≤ x := hl.le
    have h3 : ¬ e k < x := not_lt.mpr hk.le
    have h4 : ¬ x < e l := not_lt.mpr hl.le
    simp only [hk, hl, h1, h3, h4, ite_true, ite_false, and_false, false_and, and_self,
      min_eq_left hl.le]
    ring
  · have h1 : ¬ e l ≤ x := not_le.mpr hl
    have h2 : ¬ e l < x := not_lt.mpr hl.le
    have h3 : ¬ x < e k := not_lt.mpr hk.le
    simp only [hk, hl, h1, h2, h3, ite_true, ite_false, and_false, false_and, and_self,
      max_eq_left hl.le]
    ring
  · have h1 : e l ≤ x := hl.le
    have h3 : ¬ x < e k := not_lt.mpr hk.le
    have h4 : ¬ x < e l := not_lt.mpr hl.le
    simp only [hk, hl, h1, h3, h4, ite_true, ite_false, and_false, false_and,
      max_eq_right hl.le]
    ring

private lemma tfun_split (e a c : ι → ℝ) (x : ℝ) :
    tfun e a c x =
      (∑ k, ∑ l, if e k < x ∧ x < e l then a k * c l * Real.log |e l - e k| else 0)
      - ∑ k, ∑ l, if x < e k ∧ e l < x then a k * c l * Real.log |e l - e k| else 0 := by
  have hswap : (∑ k, ∑ l, if x < e k ∧ e l < x then a k * c l * Real.log |e l - e k| else 0)
      = ∑ k, ∑ l, if e k < x ∧ x < e l then a l * c k * Real.log |e l - e k| else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [abs_sub_comm (e k) (e l)]
    exact if_congr and_comm rfl rfl
  rw [hswap, ← Finset.sum_sub_distrib]
  unfold tfun
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

/-- The algebra: the limit from `Prim2`, summed, is `stepR · hilbR + tfun / π`. -/
theorem sum_limW (e a c : ι → ℝ) (hc : ∑ l, c l = 0) {x : ℝ} (hx : ∀ k, x ≠ e k) :
    -(1 / Real.pi) * ∑ k, ∑ l, a k * c l * Prim2.limW x (e k) (e l) =
      stepR e c x * hilbR e a x + tfun e a c x / Real.pi := by
  set B : ι → ℝ := fun k => if x < e k then Real.log |x - e k| - Real.log |min 0 x - e k|
    else Real.log |max 0 x - e k| with hB
  set L : ι → ℝ := fun k => a k * Real.log |x - e k| with hL
  have hterm : ∀ k l, a k * c l * Prim2.limW x (e k) (e l) =
      a k * c l * B k - (if e l ≤ x then c l else 0) * L k
      + (if x < e k ∧ e l < x then a k * c l * Real.log |e l - e k| else 0)
      - (if e k < x ∧ x < e l then a k * c l * Real.log |e l - e k| else 0) :=
    fun k l => term_eq e a c hx k l
  have hsum : ∑ k, ∑ l, a k * c l * Prim2.limW x (e k) (e l) =
      (∑ k, ∑ l, a k * c l * B k) - (∑ k, ∑ l, (if e l ≤ x then c l else 0) * L k)
      + (∑ k, ∑ l, if x < e k ∧ e l < x then a k * c l * Real.log |e l - e k| else 0)
      - (∑ k, ∑ l, if e k < x ∧ x < e l then a k * c l * Real.log |e l - e k| else 0) := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h0 : ∑ k, ∑ l, a k * c l * B k = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have : ∀ l, a k * c l * B k = (a k * B k) * c l := fun l => by ring
    simp only [this, ← Finset.mul_sum, hc, mul_zero]
  have hS : ∑ k, ∑ l, (if e l ≤ x then c l else 0) * L k = stepR e c x * ∑ k, L k := by
    simp only [← Finset.sum_mul, stepR, Finset.mul_sum]
  rw [hsum, h0, hS, tfun_split, hilbR]
  simp only [hL]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem tendsto_im_prim (e a c : ι → ℝ) (hc : ∑ l, c l = 0) {x : ℝ} (hx : ∀ k, x ≠ e k) :
    Filter.Tendsto (fun ε : ℝ => (prim e a c ((x : ℂ) + (ε : ℂ) * I)).im)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (stepR e c x * hilbR e a x + tfun e a c x / Real.pi)) := by
  have him : ∀ z : ℂ, (prim e a c z).im =
      -(1 / Real.pi ^ 2) * ∑ k, ∑ l, a k * c l * (primW z (e k) (e l)).im := by
    intro z
    have hz : prim e a c z = ((-(1 / Real.pi ^ 2) : ℝ) : ℂ) *
        ∑ k, ∑ l, ((a k * c l : ℝ) : ℂ) * primW z (e k) (e l) := by
      unfold prim
      push_cast
      rfl
    rw [hz, Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.im_ofReal_mul]
  simp only [him]
  have hlim := ((tendsto_finsetSum (Finset.univ : Finset ι) fun k _ =>
      tendsto_finsetSum (Finset.univ : Finset ι) fun l _ =>
        (Prim2.tendsto_im_primW x (e k) (e l) (hx k)).const_mul (a k * c l)).const_mul
      (-(1 / Real.pi ^ 2)))
  convert hlim using 2
  rw [← sum_limW e a c hc hx]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr : ∀ k l, a k * c l * (Real.pi * Prim2.limW x (e k) (e l)) =
      Real.pi * (a k * c l * Prim2.limW x (e k) (e l)) := fun k l => by ring
  simp only [hr, ← Finset.mul_sum]
  field_simp

theorem measurable_tfun (e a c : ι → ℝ) : Measurable (tfun e a c) := by
  unfold tfun
  refine Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ => ?_
  exact Measurable.ite (measurableSet_Ioo : MeasurableSet (Set.Ioo (e k) (e l)))
    measurable_const measurable_const

/-- `tfun` is bounded and vanishes outside a bounded set, so its square is integrable. -/
theorem integrable_tfun_sq (e a c : ι → ℝ) :
    MeasureTheory.Integrable (fun x => tfun e a c x ^ 2) := by
  set R : ℝ := ∑ k, |e k| with hR
  set M : ℝ := ∑ k, ∑ l, abs ((a k * c l - a l * c k) * Real.log |e l - e k|) with hM
  have heR : ∀ k, |e k| ≤ R := fun k =>
    Finset.single_le_sum (f := fun k => |e k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
  have hbound : ∀ x, |tfun e a c x| ≤ M := by
    intro x
    unfold tfun
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    split_ifs
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  have hzero : ∀ x, x ∉ Set.Icc (-R) R → tfun e a c x = 0 := by
    intro x hx
    unfold tfun
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    refine ite_eq_right_iff.mpr fun hkl => absurd ?_ hx
    obtain ⟨h1, h2⟩ := hkl
    constructor
    · have := neg_abs_le (e k)
      linarith [heR k]
    · have := le_abs_self (e l)
      linarith [heR l]
  have hg : MeasureTheory.Integrable ((Set.Icc (-R) R).indicator fun _ : ℝ => M ^ 2) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' ((measurable_tfun e a c).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  by_cases hx : x ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem hx]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound x) 2
  · rw [Set.indicator_of_notMem hx, hzero x hx]
    simp

end Prim3

end

end QueueByStack.Analysis
