import conjectures.cone_fixed_point_growth.Statement
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Weighted averages over the balls of a subexponential group. -/

namespace ConeFixedPoint

open Filter Topology
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

/-- The sum of `a` over the powers of `T`, with weights `q ^ n`. -/
noncomputable def av (T : Finset G) (q : ℝ) (a : G → ℝ) : ℝ := ∑' n, q ^ n * ∑ g ∈ T ^ n, a g

variable {T : Finset G} {q : ℝ}

theorem summable_card (hG : Subexponential G) (h1 : 1 ∈ T) (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun n => q ^ n * ((T ^ n).card : ℝ) := by
  have h := hG T ⟨1, h1⟩
  have hr1 : (1 : ℝ) < (1 + q⁻¹) / 2 := by
    have := (one_lt_inv₀ hq0).2 hq1; linarith
  have hr2 : q * ((1 + q⁻¹) / 2) < 1 := by
    have : q * q⁻¹ = 1 := mul_inv_cancel₀ hq0.ne'
    nlinarith
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (r := q * ((1 + q⁻¹) / 2)) (by positivity) hr2) ?_
  filter_upwards [h.eventually (gt_mem_nhds hr1), eventually_ge_atTop 1] with n hn hn1
  rw [← Finset.coe_pow, Set.ncard_coe_finset] at hn
  rw [Real.norm_of_nonneg (by positivity), mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ((T ^ n).card : ℝ) = (((T ^ n).card : ℝ) ^ (1 / (n : ℝ))) ^ n := by
        rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hn.le n

theorem av_summable (hT : Summable fun n => q ^ n * ((T ^ n).card : ℝ)) (hq0 : 0 < q)
    {a : G → ℝ} (ha : ∃ M, ∀ g, |a g| ≤ M) : Summable fun n => q ^ n * ∑ g ∈ T ^ n, a g := by
  obtain ⟨M, hM⟩ := ha
  refine Summable.of_norm_bounded (hT.mul_left M) fun n => ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ q ^ n)]
  calc q ^ n * ‖∑ g ∈ T ^ n, a g‖ ≤ q ^ n * ((T ^ n).card • M) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact norm_sum_le_of_le _ (fun g _ => hM g) |>.trans_eq (by simp)
    _ = _ := by rw [nsmul_eq_mul]; ring

theorem av_mono (hT : Summable fun n => q ^ n * ((T ^ n).card : ℝ)) (hq0 : 0 < q)
    {a b : G → ℝ} (ha : ∃ M, ∀ g, |a g| ≤ M) (hb : ∃ M, ∀ g, |b g| ≤ M) (h : ∀ g, a g ≤ b g) :
    av T q a ≤ av T q b :=
  (av_summable hT hq0 ha).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => h g) (by positivity))
    (av_summable hT hq0 hb)

theorem av_neg (a : G → ℝ) : av T q (fun g => -a g) = -av T q a := by
  unfold av; rw [← tsum_neg]; simp

theorem av_sum (hT : Summable fun n => q ^ n * ((T ^ n).card : ℝ)) (hq0 : 0 < q) {ι : Type*}
    (s : Finset ι) {a : ι → G → ℝ} (ha : ∀ i, ∃ M, ∀ g, |a i g| ≤ M) :
    av T q (fun g => ∑ i ∈ s, a i g) = ∑ i ∈ s, av T q (a i) := by
  unfold av
  rw [← Summable.tsum_finsetSum fun i _ => av_summable hT hq0 (ha i)]
  refine tsum_congr fun n => ?_
  rw [Finset.sum_comm, Finset.mul_sum]

theorem av_shift (hT : Summable fun n => q ^ n * ((T ^ n).card : ℝ)) (hq0 : 0 < q)
    {a : G → ℝ} (ha : ∃ M, ∀ g, |a g| ≤ M) (h0 : ∀ g, 0 ≤ a g) {s : G} (hs : s ∈ T) :
    av T q (fun g => a (s * g)) ≤ q⁻¹ * av T q a := by
  have h1 := av_summable hT hq0 ha
  have h2 : ∀ n, q ^ n * ∑ g ∈ T ^ n, a (s * g) ≤ q⁻¹ * (q ^ (n + 1) * ∑ g ∈ T ^ (n + 1), a g) := by
    intro n
    have e : q⁻¹ * (q ^ (n + 1) * ∑ g ∈ T ^ (n + 1), a g) = q ^ n * ∑ g ∈ T ^ (n + 1), a g := by
      rw [pow_succ]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_image (f := a) (g := fun g => s * g) fun _ _ _ _ h => mul_left_cancel h]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun g _ _ => h0 g
    intro g hg
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hg
    rw [pow_succ']
    exact Finset.mul_mem_mul hs hk
  have h3 : Summable fun n => q ^ (n + 1) * ∑ g ∈ T ^ (n + 1), a g :=
    (summable_nat_add_iff 1).2 h1
  have hb : ∃ M, ∀ g, |a (s * g)| ≤ M := by
    obtain ⟨M, hM⟩ := ha; exact ⟨M, fun g => hM _⟩
  unfold av
  refine ((av_summable hT hq0 hb).tsum_le_tsum h2 (h3.mul_left _)).trans ?_
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [h1.tsum_eq_zero_add]
  have : 0 ≤ q ^ 0 * ∑ g ∈ T ^ 0, a g := mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => h0 g)
  linarith

theorem le_av (hT : Summable fun n => q ^ n * ((T ^ n).card : ℝ)) (hq0 : 0 < q)
    {a : G → ℝ} (ha : ∃ M, ∀ g, |a g| ≤ M) (h0 : ∀ g, 0 ≤ a g) : a 1 ≤ av T q a := by
  have h := (av_summable hT hq0 ha).le_tsum 0 fun n _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => h0 g)
  simp only [pow_zero, one_mul] at h
  rwa [← Finset.singleton_one, Finset.sum_singleton] at h

end ConeFixedPoint
