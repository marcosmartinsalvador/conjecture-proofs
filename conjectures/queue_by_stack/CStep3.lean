import conjectures.queue_by_stack.CStep2

/-!
# The analytic function of a step function, part 3: one bound for all heights

`cauchyStep_dominated`: there is a function `G` on the real line, with `G²` and `G⁴`
integrable, such that `‖cauchyStep e a (x + iε)‖ ≤ G x` for all `0 < ε ≤ 1` and all `x` that are not
edges (at an edge the left side grows like `|log ε|`).

(Near the edges: `‖log w‖ ≤ |log ‖w‖| + π` and `|x - e| ≤ ‖x - e + iε‖ ≤ |x - e| + 1`, so
the bound is a constant plus `∑ |log |x - e k||`, and `|log t|⁴ ≤ C t^{-1/2}` near `0`.
Far out: `cauchyStep_decay` gives `C / |x|`.)
-/

namespace QueueByStack.Analysis

open Complex MeasureTheory

noncomputable section

variable {ι : Type} [Fintype ι]

namespace CStep3

private theorem abs_log_le {d t : ℝ} (hd : 0 < d) (h1 : d ≤ t) (h2 : t ≤ d + 1) :
    |Real.log t| ≤ 8 * d ^ (-(1/8 : ℝ)) + d + 1 := by
  have ht : 0 < t := lt_of_lt_of_le hd h1
  have hpos : 0 ≤ 8 * d ^ (-(1/8 : ℝ)) := by positivity
  rcases le_or_gt 1 t with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have := Real.log_le_sub_one_of_pos ht
    linarith
  · rw [abs_of_neg (Real.log_neg ht h), ← Real.log_inv]
    have k1 := Real.log_le_rpow_div (inv_nonneg.2 ht.le) (show (0:ℝ) < 1/8 by norm_num)
    have k2 : t⁻¹ ^ (1/8 : ℝ) = t ^ (-(1/8 : ℝ)) := by
      rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
    have k3 : t ^ (-(1/8 : ℝ)) ≤ d ^ (-(1/8 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hd h1 (by norm_num)
    rw [k2] at k1
    have : t ^ (-(1/8 : ℝ)) / (1/8) = 8 * t ^ (-(1/8 : ℝ)) := by ring
    linarith

private theorem norm_log_le' {w : ℂ} :
    ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  linarith [Complex.abs_arg_le_pi w]

private theorem ii_abs_rpow {r : ℝ} (hr : -1 < r) {L : ℝ} (hL : 0 ≤ L) :
    IntervalIntegrable (fun y : ℝ => |y| ^ r) volume (-L) L := by
  have h0 : IntervalIntegrable (fun y : ℝ => |y| ^ r) volume 0 L := by
    refine (intervalIntegral.intervalIntegrable_rpow' hr).congr ?_
    intro y hy
    rw [Set.uIoc_of_le hL] at hy
    simp only
    rw [abs_of_pos hy.1]
  have h1 : IntervalIntegrable (fun y : ℝ => |y| ^ r) volume (-L) 0 := by
    rw [IntervalIntegrable.iff_comp_neg]
    simpa only [neg_neg, neg_zero, abs_neg] using h0.symm
  exact h1.trans h0

private theorem memLp_sing (e R : ℝ) :
    MemLp (fun x : ℝ => |x - e| ^ (-(1/8 : ℝ))) 4 (volume.restrict (Set.Ioo (-R) R)) := by
  have hm : AEStronglyMeasurable (fun x : ℝ => |x - e| ^ (-(1/8 : ℝ)))
      (volume.restrict (Set.Ioo (-R) R)) :=
    (((measurable_id.sub_const e).abs).pow_const _).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
  have hfun : (fun x : ℝ => ‖|x - e| ^ (-(1/8 : ℝ))‖ ^ (4 : ENNReal).toReal) =
      fun x => |x - e| ^ (-(1/2 : ℝ)) := by
    funext x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  rw [hfun]
  set L := |R| + |e| with hLdef
  have hL : 0 ≤ L := by positivity
  have h := (ii_abs_rpow (r := -(1/2 : ℝ)) (by norm_num) hL).comp_sub_right e
  have hsub : Set.Ioo (-R) R ⊆ Set.Ioc (-L + e) (L + e) := by
    intro x hx
    have := le_abs_self R
    have := neg_abs_le R
    have := le_abs_self e
    have := neg_abs_le e
    constructor <;> linarith [hx.1, hx.2]
  exact h.1.mono_set hsub

private theorem memLp_far (C : ℝ) {p : ENNReal} (hp1 : 1 < p) (hpt : p ≠ ⊤) :
    MemLp (fun x : ℝ => 2 * C * (1 + |x|) ^ (-1 : ℝ)) p volume := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  have hm : AEStronglyMeasurable (fun x : ℝ => 2 * C * (1 + |x|) ^ (-1 : ℝ)) volume := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  rw [← integrable_norm_rpow_iff hm hp0 hpt]
  have hr : (1 : ℝ) < p.toReal := by
    have := ENNReal.toReal_strict_mono hpt hp1
    simpa using this
  have hI := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := p.toReal)
    (by simpa using hr)).const_mul (‖2 * C‖ ^ p.toReal)
  refine hI.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs]
  have h1 : 0 < 1 + |x| := by positivity
  symm
  rw [abs_mul (2 * C), abs_of_pos (Real.rpow_pos_of_pos h1 _), Real.mul_rpow (abs_nonneg _)
    (Real.rpow_nonneg h1.le _), ← Real.rpow_mul h1.le]
  congr 2
  ring

theorem cauchyStep_dominated (e a : ι → ℝ) (ha : ∑ k, a k = 0) :
    ∃ G : ℝ → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧
      MeasureTheory.Integrable (fun x => G x ^ 2) ∧
      MeasureTheory.Integrable (fun x => G x ^ 4) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x : ℝ, (∀ k, x ≠ e k) →
        ‖cauchyStep e a ((x : ℂ) + (ε : ℂ) * I)‖ ≤ G x := by
  obtain ⟨C, R, hC, hR, H⟩ := CStep2.cauchyStep_decay e a ha
  set F : ℝ → ℝ := fun x => 2 * C * (1 + |x|) ^ (-1 : ℝ) with hF
  set P : ℝ → ℝ := fun x => ∑ k, (8 * |a k|) * |x - e k| ^ (-(1/8 : ℝ)) + 
    ∑ k, |a k| * (R + |e k| + 1 + Real.pi) with hP
  set G : ℝ → ℝ := fun x => F x + (Set.Ioo (-R) R).indicator P x with hG
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    simp only [hF]; positivity
  have hP0 : ∀ x, 0 ≤ P x := fun x => by
    simp only [hP]
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro k _
    · positivity
    · have := Real.pi_pos; positivity
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    add_nonneg (hF0 x) (Set.indicator_nonneg (fun y _ => hP0 y) x)
  have hFm : Measurable F := by simp only [hF]; fun_prop
  have hPm : Measurable P := by
    simp only [hP]
    apply Measurable.add_const
    apply Finset.measurable_sum
    intro k _
    exact (((measurable_id.sub_const _).abs).pow_const _).const_mul _
  have hGm : Measurable G := hFm.add (hPm.indicator measurableSet_Ioo)
  have hmem : ∀ p : ENNReal, 1 < p → p ≤ 4 → MemLp G p volume := by
    intro p hp1 hp4
    have hpt : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hp4
    refine (memLp_far C hp1 hpt).add ?_
    rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
    have : IsFiniteMeasure (volume.restrict (Set.Ioo (-R) R)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    refine MemLp.add ?_ (memLp_const _)
    refine memLp_finsetSum _ fun k _ => ?_
    exact ((memLp_sing (e k) R).const_mul (8 * |a k|)).mono_exponent hp4
  have hint : ∀ n : ℕ, n = 2 ∨ n = 4 → Integrable (fun x => G x ^ n) := by
    intro n hn
    have hM : MemLp G (n : ENNReal) volume := by
      rcases hn with rfl | rfl
      · exact hmem 2 (by norm_num) (by norm_num)
      · exact hmem 4 (by norm_num) le_rfl
    have := hM.integrable_norm_pow (by rcases hn with rfl | rfl <;> norm_num)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_of_nonneg (hG0 x)]
  refine ⟨G, hGm, hG0, hint 2 (Or.inl rfl), hint 4 (Or.inr rfl), ?_⟩
  intro ε hε hε1 x hx
  have hzim : 0 < ((x : ℂ) + (ε : ℂ) * I).im := by simpa using hε
  rcases le_or_gt R |x| with hxR | hxR
  · -- far region
    have hxz : |x| ≤ ‖(x : ℂ) + (ε : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm ((x : ℂ) + (ε : ℂ) * I)
      simpa using this
    have h1 := (H _ hzim (le_trans hxR hxz)).1
    have hx0 : 0 < |x| := by linarith
    have h2 : C / ‖(x : ℂ) + (ε : ℂ) * I‖ ≤ C / |x| := div_le_div_of_nonneg_left hC hx0 hxz
    have h3 : C / |x| ≤ F x := by
      simp only [hF]
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_div_iff₀ hx0 (by positivity)]
      nlinarith
    have h4 : 0 ≤ (Set.Ioo (-R) R).indicator P x := Set.indicator_nonneg (fun y _ => hP0 y) x
    simp only [hG]
    linarith
  · -- near region
    have hxI : x ∈ Set.Ioo (-R) R := abs_lt.1 hxR
    have hGx : G x = F x + P x := by simp only [hG, Set.indicator_of_mem hxI]
    rw [hGx]
    have hIπ : ‖I / (Real.pi : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    have hterm : ∀ k, ‖(a k : ℂ) * Complex.log ((x : ℂ) + (ε : ℂ) * I - (e k : ℂ))‖ ≤
        (8 * |a k|) * |x - e k| ^ (-(1/8 : ℝ)) + |a k| * (R + |e k| + 1 + Real.pi) := by
      intro k
      set w : ℂ := (x : ℂ) + (ε : ℂ) * I - (e k : ℂ) with hw
      have hd : 0 < |x - e k| := abs_pos.2 (sub_ne_zero.2 (hx k))
      have hwre : w.re = x - e k := by simp [hw]
      have hwim : w.im = ε := by simp [hw]
      have hlo : |x - e k| ≤ ‖w‖ := by
        have := Complex.abs_re_le_norm w; rwa [hwre] at this
      have hhi : ‖w‖ ≤ |x - e k| + 1 := by
        have := Complex.norm_le_abs_re_add_abs_im w
        rw [hwre, hwim, abs_of_pos hε] at this; linarith
      have hl := abs_log_le hd hlo hhi
      have hdR : |x - e k| ≤ R + |e k| := by
        have := abs_sub x (e k); linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hn := norm_log_le' (w := w)
      have := abs_nonneg (a k)
      nlinarith
    unfold cauchyStep
    rw [norm_mul]
    have hsum : ‖∑ k, (a k : ℂ) * Complex.log ((x : ℂ) + (ε : ℂ) * I - (e k : ℂ))‖ ≤ P x := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
      simp only [hP, Finset.sum_add_distrib, le_refl]
    have := norm_nonneg (∑ k, (a k : ℂ) * Complex.log ((x : ℂ) + (ε : ℂ) * I - (e k : ℂ)))
    have := hF0 x
    nlinarith

end CStep3

end

end QueueByStack.Analysis
