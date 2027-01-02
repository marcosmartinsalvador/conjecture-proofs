import conjectures.cone_fixed_point_growth.Statement
import conjectures.cone_fixed_point_growth.Tree

/-! Exponential growth gives infinitely many radii `n` at which the sphere, divided by `q ^ n`, is at
least as large as at every smaller radius. -/

namespace ConeFixedPoint

open Filter Topology
open scoped Pointwise

/-- An unbounded sequence has infinitely many records. -/
theorem frequently_record (g : ℕ → ℝ) (h : ∀ M, ∃ n, M < g n) :
    ∃ᶠ n in atTop, ∀ k ≤ n, g k ≤ g n := by
  classical
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨M, hM⟩ : ∃ M, ∀ k ≤ N, g k ≤ M := by
    obtain ⟨M, hM⟩ := ((Finset.range (N + 1)).image g).bddAbove
    exact ⟨M, fun k hk => hM (by
      simp only [Finset.coe_image, Set.mem_image, Finset.coe_range, Set.mem_Iio]
      exact ⟨k, by omega, rfl⟩)⟩
  have hs := Nat.find_spec (h M)
  refine ⟨Nat.find (h M), ?_, fun k hk => ?_⟩
  · by_contra hc
    exact absurd (hM _ (by omega)) (not_le.2 hs)
  · rcases hk.lt_or_eq with h1 | h1
    · exact (not_lt.1 (Nat.find_min (h M) h1)).trans hs.le
    · rw [h1]

variable {G : Type*} [Group G] [DecidableEq G]

theorem card_pow_le {T : Finset G} (n : ℕ) :
    (T ^ n).card ≤ ∑ k ∈ Finset.range (n + 1), (sph T k).card := by
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro x hx
  refine Finset.mem_biUnion.2 ⟨len T x, ?_, mem_sph_len hx⟩
  have := len_le hx
  simp only [Finset.mem_range]; omega

theorem exists_records (h : ¬ Subexponential G) :
    ∃ (T : Finset G) (q : ℝ), 1 ∈ T ∧ (∀ t ∈ T, t⁻¹ ∈ T) ∧ 1 < q ∧
      ∃ᶠ n in atTop, ∀ k ≤ n, ((sph T k).card : ℝ) / q ^ k ≤ (sph T n).card / q ^ n := by
  unfold Subexponential at h
  push Not at h
  obtain ⟨S, hS, h⟩ := h
  have h1 : ∀ n, 1 ≤ ((((S : Set G) ^ n).ncard : ℕ) : ℝ) := by
    intro n
    have : 0 < (S ^ n).card := (hS.pow).card_pos
    rw [← Finset.coe_pow, Set.ncard_coe_finset]
    exact_mod_cast this
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨S ∪ S⁻¹ ∪ {1}, 1 + ε / 2, by simp, ?_, by linarith, frequently_record _ ?_⟩
  · intro t ht
    simp only [Finset.mem_union, Finset.mem_inv', Finset.mem_singleton, inv_inv, inv_eq_one] at ht ⊢
    tauto
  by_contra hc
  push Not at hc
  obtain ⟨M, hM⟩ := hc
  set T := S ∪ S⁻¹ ∪ {1} with hT
  have hq : (0 : ℝ) < 1 + ε / 2 := by linarith
  have h2 : ∀ n, ((sph T n).card : ℝ) ≤ M * (1 + ε / 2) ^ n := fun n =>
    (div_le_iff₀ (pow_pos hq n)).1 (hM n)
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  have h3 : ∀ n : ℕ, ((T ^ n).card : ℝ) ≤ (n + 1) * (M * (1 + ε / 2) ^ n) := by
    intro n
    calc ((T ^ n).card : ℝ) ≤ ∑ k ∈ Finset.range (n + 1), ((sph T k).card : ℝ) := by
          exact_mod_cast card_pow_le n
      _ ≤ ∑ k ∈ Finset.range (n + 1), M * (1 + ε / 2) ^ n := by
          refine Finset.sum_le_sum fun k hk => (h2 k).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hM0
          exact pow_le_pow_right₀ (by linarith) (by simp only [Finset.mem_range] at hk; omega)
      _ = _ := by simp
  have h4 : ∀ N : ℕ, ∃ n : ℕ, n ≥ N ∧ (1 + ε) ^ n ≤ (n + 1) * (M * (1 + ε / 2) ^ n) := by
    intro N
    obtain ⟨n, hn, h5⟩ := h (max N 1)
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    refine ⟨n, le_trans (le_max_left _ _) hn, le_trans ?_ (h3 n)⟩
    have h6 : 1 ≤ ((((S : Set G) ^ n).ncard : ℕ) : ℝ) ^ (1 / (n : ℝ)) :=
      Real.one_le_rpow (h1 n) (by positivity)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at h5
    have h7 : (1 + ε) ^ n ≤ (((S : Set G) ^ n).ncard : ℝ) := by
      calc (1 + ε) ^ n ≤ ((((S : Set G) ^ n).ncard : ℝ) ^ (1 / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by linarith) (by linarith) n
        _ = _ := by
            rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    refine h7.trans ?_
    rw [← Finset.coe_pow, Set.ncard_coe_finset]
    exact_mod_cast Finset.card_le_card (Finset.pow_subset_pow_left (by rw [hT]; intro x hx; simp [hx]))
  have hr : (1 + ε / 2) / (1 + ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hr0 : 0 ≤ (1 + ε / 2) / (1 + ε) := by positivity
  have t1 := (tendsto_self_mul_const_pow_of_lt_one hr0 hr).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr)
  have t2 := t1.const_mul M
  simp only [add_zero, mul_zero] at t2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (t2.eventually (gt_mem_nhds one_pos))
  obtain ⟨n, hn, h8⟩ := h4 N
  have h9 := hN n hn
  have h10 : (0 : ℝ) < (1 + ε) ^ n := by positivity
  rw [div_pow] at h9
  have h11 : M * (n * ((1 + ε / 2) ^ n / (1 + ε) ^ n) + (1 + ε / 2) ^ n / (1 + ε) ^ n)
      = (n + 1) * (M * (1 + ε / 2) ^ n) / (1 + ε) ^ n := by field_simp
  rw [h11, div_lt_one h10] at h9
  linarith

end ConeFixedPoint
