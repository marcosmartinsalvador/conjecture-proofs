import Mathlib

/-!
# Section 4, shared layer 6: variance on unit cells by small translations

Pure real analysis, no Hilbert transform. If every
translate `h(· + z)` with `|z| ≤ 1` is `L²`-close to `h`, at rate `B |z|`, then the total
variance of `h` on any family of distinct unit cells `[i, i+1)` is at most `B / 2`.
(`∫_cell |h - avg|² = ½ ∫∫_{cell²} |h(t) - h(u)|²`; put `u = t + z`, enlarge to `|z| ≤ 1`.)
-/

namespace QueueByStack.Analysis

open Finset MeasureTheory

noncomputable section

namespace Step6

private theorem re_mul_conj_comm (a b : ℂ) :
    (a * (starRingEnd ℂ) b).re = (b * (starRingEnd ℂ) a).re := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem sq_norm_sub_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_sub_le a b
  have h0 := norm_nonneg (a - b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]

/-- Expansion of `∫ ‖h - d‖²` on a unit cell. -/
private theorem expand (h : ℝ → ℂ) (a : ℝ) (d : ℂ) (h1 : IntervalIntegrable h volume a (a + 1))
    (h2 : IntervalIntegrable (fun t => ‖h t‖ ^ 2) volume a (a + 1)) :
    ∫ t in a..(a + 1), ‖h t - d‖ ^ 2 =
      (∫ t in a..(a + 1), ‖h t‖ ^ 2) + ‖d‖ ^ 2 -
        2 * ((∫ t in a..(a + 1), h t) * (starRingEnd ℂ) d).re := by
  have hpt : (fun t => ‖h t - d‖ ^ 2) =
      fun t => (‖h t‖ ^ 2 + ‖d‖ ^ 2) - 2 * (h t * (starRingEnd ℂ) d).re := by
    funext t
    simp only [Complex.sq_norm, Complex.normSq_sub]
  have hm := h1.mul_const ((starRingEnd ℂ) d)
  have hre : IntervalIntegrable (fun t => (h t * (starRingEnd ℂ) d).re) volume a (a + 1) :=
    ⟨hm.1.re, hm.2.re⟩
  have hre_int : ∫ t in a..(a + 1), (h t * (starRingEnd ℂ) d).re =
      ((∫ t in a..(a + 1), h t) * (starRingEnd ℂ) d).re := by
    rw [← intervalIntegral.integral_mul_const]
    have := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hm
    simpa using this
  rw [hpt, intervalIntegral.integral_sub (h2.add intervalIntegrable_const) (hre.const_mul 2),
    intervalIntegral.integral_add h2 intervalIntegrable_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, hre_int]
  simp

/-- Pythagoras on a unit cell. -/
theorem cell_pyth (h : ℝ → ℂ) (a : ℝ) (h1 : IntervalIntegrable h volume a (a + 1))
    (h2 : IntervalIntegrable (fun t => ‖h t‖ ^ 2) volume a (a + 1)) :
    ∫ t in a..(a + 1), ‖h t‖ ^ 2 =
      ‖∫ t in a..(a + 1), h t‖ ^ 2 + ∫ t in a..(a + 1), ‖h t - ∫ s in a..(a + 1), h s‖ ^ 2 := by
  rw [expand h a _ h1 h2, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]
  ring

/-- Disjoint unit cells: the sum of cell integrals of a nonnegative integrable function is at
most its integral over the line. -/
private theorem cells_le (Φ : ℝ → ℝ) (hΦ : Integrable Φ) (h0 : ∀ t, 0 ≤ Φ t) (I : Finset ℤ) :
    ∑ i ∈ I, ∫ t in (i : ℝ)..((i : ℝ) + 1), Φ t ≤ ∫ t, Φ t := by
  have e : ∀ i ∈ I, ∫ t in (i : ℝ)..((i : ℝ) + 1), Φ t = ∫ t in Set.Ioc (i : ℝ) ((i : ℝ) + 1), Φ t :=
    fun i _ => intervalIntegral.integral_of_le (by linarith)
  rw [Finset.sum_congr rfl e, ← integral_biUnion_finset I (fun i _ => measurableSet_Ioc)
    ?_ (fun i _ => hΦ.integrableOn)]
  · exact setIntegral_le_integral hΦ (Filter.Eventually.of_forall h0)
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [Set.Ioc_disjoint_Ioc]
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [min_le_iff]; left; exact le_trans this (le_max_right _ _)
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [min_le_iff]; right; exact le_trans this (le_max_left _ _)

private theorem integral_abs_sym : ∫ z in (-1 : ℝ)..1, |z| = 1 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (by exact (continuous_abs.intervalIntegrable _ _))
    (by exact (continuous_abs.intervalIntegrable _ _))]
  have e1 : ∫ z in (-1 : ℝ)..0, |z| = ∫ z in (-1 : ℝ)..0, -z := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hz
    exact abs_of_nonpos hz.2
  have e2 : ∫ z in (0 : ℝ)..1, |z| = ∫ z in (0 : ℝ)..1, z := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hz
    exact abs_of_nonneg hz.1
  rw [e1, e2, intervalIntegral.integral_neg, integral_id, integral_id]
  norm_num

/-- Variance on unit cells from the translation estimate. -/
theorem cell_var_le (h : ℝ → ℂ) (hmeas : Measurable h)
    (hint : Integrable (fun t => ‖h t‖ ^ 2)) (B : ℝ)
    (hB : ∀ z : ℝ, |z| ≤ 1 → ∫ t, ‖h (t + z) - h t‖ ^ 2 ≤ B * |z|) (I : Finset ℤ) :
    ∑ i ∈ I, ∫ t in (i : ℝ)..((i : ℝ) + 1), ‖h t - ∫ s in (i : ℝ)..((i : ℝ) + 1), h s‖ ^ 2 ≤
      B / 2 := by
  -- local integrability
  have hloc : ∀ a b : ℝ, IntervalIntegrable h volume a b := by
    intro a b
    have hg : IntervalIntegrable (fun t => 1 + ‖h t‖ ^ 2) volume a b :=
      intervalIntegrable_const.add hint.intervalIntegrable
    have hb : ∀ t, ‖h t‖ ≤ 1 + ‖h t‖ ^ 2 := fun t => by nlinarith [sq_nonneg (‖h t‖ - 1)]
    exact ⟨hg.1.mono' hmeas.aestronglyMeasurable.restrict (Filter.Eventually.of_forall hb),
      hg.2.mono' hmeas.aestronglyMeasurable.restrict (Filter.Eventually.of_forall hb)⟩
  have hsq : ∀ (d : ℂ) (a b : ℝ), IntervalIntegrable (fun t => ‖h t - d‖ ^ 2) volume a b := by
    intro d a b
    have hg : IntervalIntegrable (fun t => 2 * ‖h t‖ ^ 2 + 2 * ‖d‖ ^ 2) volume a b :=
      (hint.intervalIntegrable.const_mul 2).add intervalIntegrable_const
    have hm : AEStronglyMeasurable (fun t => ‖h t - d‖ ^ 2) volume :=
      ((hmeas.sub_const d).norm.pow_const 2).aestronglyMeasurable
    have hb : ∀ t, ‖‖h t - d‖ ^ 2‖ ≤ 2 * ‖h t‖ ^ 2 + 2 * ‖d‖ ^ 2 := fun t => by
      rw [Real.norm_of_nonneg (by positivity)]; exact sq_norm_sub_le _ _
    exact ⟨hg.1.mono' hm.restrict (Filter.Eventually.of_forall hb),
      hg.2.mono' hm.restrict (Filter.Eventually.of_forall hb)⟩
  -- the translation function
  set F : ℝ → ℝ → ℝ := fun t z => ‖h (t + z) - h t‖ ^ 2 with hFdef
  have hF0 : ∀ t z, 0 ≤ F t z := fun t z => by positivity
  have hFb : ∀ t z, F t z ≤ 2 * ‖h (t + z)‖ ^ 2 + 2 * ‖h t‖ ^ 2 := fun t z => sq_norm_sub_le _ _
  have hFz : ∀ z, Integrable (fun t => F t z) := by
    intro z
    have hg : Integrable (fun t => 2 * ‖h (t + z)‖ ^ 2 + 2 * ‖h t‖ ^ 2) :=
      ((hint.comp_add_right z).const_mul 2).add (hint.const_mul 2)
    refine hg.mono' ((((hmeas.comp (measurable_add_const z)).sub hmeas).norm.pow_const 2)
      ).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (hF0 t z)]
    exact hFb t z
  have hFt : ∀ t a b, IntervalIntegrable (fun z => F t z) volume a b := by
    intro t a b
    have hg : IntervalIntegrable (fun z => 2 * ‖h (t + z)‖ ^ 2 + 2 * ‖h t‖ ^ 2) volume a b :=
      (((hint.comp_add_left t).const_mul 2).intervalIntegrable).add intervalIntegrable_const
    have hm : AEStronglyMeasurable (fun z => F t z) volume :=
      (((hmeas.comp (measurable_const_add t)).sub_const (h t)).norm.pow_const 2
        ).aestronglyMeasurable
    have hb : ∀ z, ‖F t z‖ ≤ 2 * ‖h (t + z)‖ ^ 2 + 2 * ‖h t‖ ^ 2 := fun z => by
      rw [Real.norm_of_nonneg (hF0 t z)]; exact hFb t z
    exact ⟨hg.1.mono' hm.restrict (Filter.Eventually.of_forall hb),
      hg.2.mono' hm.restrict (Filter.Eventually.of_forall hb)⟩
  -- integrability on the product
  set ν : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1) with hν
  have hFm : Measurable (Function.uncurry F) :=
    ((hmeas.comp (measurable_fst.add measurable_snd)).sub (hmeas.comp measurable_fst)).norm.pow_const 2
  set S : ℝ := ∫ t, ‖h t‖ ^ 2 with hSdef
  have hint_z : ∀ z, ∫ t, F t z ≤ 4 * S := by
    intro z
    calc ∫ t, F t z ≤ ∫ t, (2 * ‖h (t + z)‖ ^ 2 + 2 * ‖h t‖ ^ 2) := by
          refine integral_mono (hFz z)
            (((hint.comp_add_right z).const_mul 2).add (hint.const_mul 2)) ?_
          intro t
          exact hFb t z
      _ = 4 * S := by
          rw [integral_add ((hint.comp_add_right z).const_mul 2) (hint.const_mul 2),
            integral_const_mul, integral_const_mul,
            integral_add_right_eq_self (fun t => ‖h t‖ ^ 2) z]
          ring
  have hprod : Integrable (Function.uncurry F) (volume.prod ν) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun z => hFz z, ?_⟩
    have hsm : StronglyMeasurable fun z => ∫ t, ‖Function.uncurry F (t, z)‖ :=
      StronglyMeasurable.integral_prod_left (f := fun t z => ‖Function.uncurry F (t, z)‖)
        hFm.norm.stronglyMeasurable
    refine (integrable_const (4 * S)).mono' hsm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have e : ∫ t, ‖Function.uncurry F (t, z)‖ = ∫ t, F t z :=
      integral_congr_ae (Filter.Eventually.of_forall fun t => by
        simp only [Function.uncurry_apply_pair]; exact Real.norm_of_nonneg (hF0 t z))
    rw [e, Real.norm_of_nonneg (integral_nonneg fun t => hF0 t z)]
    exact hint_z z
  set Φ : ℝ → ℝ := fun t => ∫ z, F t z ∂ν with hΦdef
  have hΦint : Integrable Φ := hprod.integral_prod_left
  have hΦ0 : ∀ t, 0 ≤ Φ t := fun t => integral_nonneg fun z => hF0 t z
  have hΦeq : ∀ t, Φ t = ∫ z in (-1 : ℝ)..1, F t z := fun t =>
    (intervalIntegral.integral_of_le (by norm_num)).symm
  -- the total bound
  have htot : ∫ t, Φ t ≤ B := by
    have hswap : ∫ t, Φ t = ∫ z, (∫ t, F t z) ∂ν := integral_integral_swap hprod
    rw [hswap]
    have hBi : IntegrableOn (fun z : ℝ => B * |z|) (Set.Ioc (-1 : ℝ) 1) :=
      (continuous_const.mul continuous_abs).integrableOn_Ioc
    calc ∫ z, (∫ t, F t z) ∂ν ≤ ∫ z in Set.Ioc (-1 : ℝ) 1, B * |z| :=
          setIntegral_mono_on hprod.integral_prod_right hBi measurableSet_Ioc
            fun z hz => hB z (abs_le.mpr ⟨le_of_lt hz.1, hz.2⟩)
      _ = B := by
          rw [← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul,
            integral_abs_sym, mul_one]
  -- per cell
  have hcell : ∀ a : ℝ, 2 * ∫ t in a..(a + 1), ‖h t - ∫ s in a..(a + 1), h s‖ ^ 2 ≤
      ∫ t in a..(a + 1), Φ t := by
    intro a
    set c := ∫ s in a..(a + 1), h s with hc
    set Sa := ∫ t in a..(a + 1), ‖h t‖ ^ 2 with hSa
    have hpy := cell_pyth h a (hloc _ _) hint.intervalIntegrable
    have hinner : ∀ t, ∫ u in a..(a + 1), ‖h u - h t‖ ^ 2 = (Sa - ‖c‖ ^ 2) + ‖h t - c‖ ^ 2 := by
      intro t
      rw [expand h a (h t) (hloc _ _) hint.intervalIntegrable, re_mul_conj_comm,
        Complex.sq_norm (h t - c), Complex.normSq_sub, ← Complex.sq_norm, ← Complex.sq_norm]
      ring
    have hle : ∀ t ∈ Set.Icc a (a + 1), ∫ u in a..(a + 1), ‖h u - h t‖ ^ 2 ≤ Φ t := by
      intro t ht
      have hcv := intervalIntegral.integral_comp_add_left (fun u => ‖h u - h t‖ ^ 2) t
        (a := a - t) (b := a + 1 - t)
      rw [show t + (a - t) = a by ring, show t + (a + 1 - t) = a + 1 by ring] at hcv
      rw [← hcv, hΦeq]
      exact intervalIntegral.integral_mono_interval (by linarith [ht.2]) (by linarith)
        (by linarith [ht.1]) (Filter.Eventually.of_forall fun z => hF0 t z) (hFt t _ _)
    have hI : IntervalIntegrable (fun t => ∫ u in a..(a + 1), ‖h u - h t‖ ^ 2) volume a (a + 1) := by
      simp only [hinner]
      exact intervalIntegrable_const.add (hsq c _ _)
    have hmono := intervalIntegral.integral_mono_on (by linarith) hI hΦint.intervalIntegrable hle
    simp only [hinner] at hmono
    rw [intervalIntegral.integral_add intervalIntegrable_const (hsq c _ _),
      intervalIntegral.integral_const] at hmono
    simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hmono
    linarith
  -- sum over the cells
  have hsum := cells_le Φ hΦint hΦ0 I
  have h2 : ∑ i ∈ I, 2 * ∫ t in (i : ℝ)..((i : ℝ) + 1),
      ‖h t - ∫ s in (i : ℝ)..((i : ℝ) + 1), h s‖ ^ 2 ≤ B :=
    le_trans (Finset.sum_le_sum fun i _ => hcell i) (le_trans hsum htot)
  rw [← Finset.mul_sum] at h2
  linarith

end Step6

end

end QueueByStack.Analysis
