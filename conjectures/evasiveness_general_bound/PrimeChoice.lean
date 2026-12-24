import Mathlib

/-!
Primes `p ≡ 11 (mod 12)` in `((1 - δ) x, x]` for all large `x`, from Mathlib's prime number
theorem in arithmetic progressions (`Chebyshev.tendsto_sum_log_prime_modEq_div_atTop`).
-/

namespace Evasive

open Filter Finset

/-- The sum of `log p` over the primes `p ≤ x` with `p ≡ 11 (mod 12)`. -/
noncomputable def S11 (x : ℝ) : ℝ :=
  ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ 11 [MOD 12], Real.log p

theorem S11_tendsto : Tendsto (fun x : ℝ => S11 x / x) atTop (nhds ((Nat.totient 12 : ℝ)⁻¹)) :=
  Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := 12) (a := 11) (by norm_num)

theorem exists_prime_of_S11_lt {y x : ℝ} (h : S11 y < S11 x) :
    ∃ p : ℕ, p.Prime ∧ p % 12 = 11 ∧ y < p ∧ (p : ℝ) ≤ x := by
  by_contra hno
  push_neg at hno
  apply absurd h
  apply not_lt.mpr
  unfold S11
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    obtain ⟨⟨hp0, hpx⟩, hpr, hmod⟩ := hp
    refine ⟨⟨hp0, ?_⟩, hpr, hmod⟩
    have hpx' : (p : ℝ) ≤ x := by
      exact le_trans (by exact_mod_cast hpx) (Nat.floor_le (by
        by_contra hneg
        push_neg at hneg
        have : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos hneg.le
        omega))
    by_contra hy
    push_neg at hy
    have hyp : y < p := Nat.lt_of_floor_lt hy
    exact absurd (hno p hpr hmod hyp) (not_lt.mpr hpx')
  · intro p _ _
    exact Real.log_natCast_nonneg p

theorem exists_prime_11_mod_12 {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∃ p : ℕ, p.Prime ∧ p % 12 = 11 ∧ (1 - δ) * x < p ∧ (p : ℝ) ≤ x := by
  set c : ℝ := (Nat.totient 12 : ℝ)⁻¹ with hc
  have hc0 : 0 < c := by
    rw [hc]; exact inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (by norm_num))
  set η : ℝ := c * δ / 4 with hη
  have hη0 : 0 < η := by positivity
  have h1 : ∀ᶠ x : ℝ in atTop, c - η < S11 x / x :=
    S11_tendsto.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ x : ℝ in atTop, S11 x / x < c + η :=
    S11_tendsto.eventually (gt_mem_nhds (by linarith))
  have h2' : ∀ᶠ x : ℝ in atTop, S11 ((1 - δ) * x) / ((1 - δ) * x) < c + η :=
    (tendsto_id.const_mul_atTop (by linarith : 0 < 1 - δ)).eventually h2
  have h3 : ∀ᶠ x : ℝ in atTop, 0 < x := eventually_gt_atTop 0
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (h1.and (h2'.and h3))
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨ha, hb, hx0⟩ := hx₀ x hx
  have hy0 : 0 < (1 - δ) * x := by nlinarith
  rw [lt_div_iff₀ hx0] at ha
  rw [div_lt_iff₀ hy0] at hb
  apply exists_prime_of_S11_lt
  have : (c + η) * ((1 - δ) * x) ≤ (c - η) * x := by
    rw [hη]
    nlinarith [mul_pos hc0 hδ, mul_pos (mul_pos hc0 hδ) hx0, mul_pos (mul_pos hc0 hδ) hδ]
  linarith

end Evasive
