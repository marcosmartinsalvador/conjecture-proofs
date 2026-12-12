import conjectures.queue_by_stack.Bridge4

/-!
# The third classical theorem, proved: `CalderonJump`

For complex step functions `v = v₁ + i v₂`, `u = u₁ + i u₂`, the double sum of `CalderonJump`
is `D(v₁,u₁) + D(v₂,u₂) + i (D(v₁,u₂) - D(v₂,u₁))`, where `D` is the real double sum of
`Bridge4.calderon_real`. Each of the four is at most
`60 · (stepPow 4 e v)^(1/4) · (stepPow 4 e u)^(1/4) · √(…)`, because `|Re z|⁴ ≤ ‖z‖⁴` and
`|Im z|⁴ ≤ ‖z‖⁴`. So the constant `240` works.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

private theorem bridge5_pow_le {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e) (p : Fin N → ℝ)
    (v : Fin N → ℂ) (hp : ∀ j, |p j| ≤ ‖v j‖) :
    (∑ j, cellWidth e j * p j ^ 4) ^ (1 / 4 : ℝ) ≤ stepPow 4 e v ^ (1 / 4 : ℝ) := by
  have hw := Bridge1.cellWidth_nonneg he
  apply Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity))
    _ (by norm_num)
  unfold stepPow
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
  have h4 : p j ^ 4 = |p j| ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [h4]
  exact pow_le_pow_left₀ (abs_nonneg _) (hp j) 4

private theorem bridge5_D_le {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e) (u v : Fin N → ℂ)
    (B : Fin (N + 1) → ℝ) (hB : ∀ j : Fin N, cellWidth e j = 0 → B j.succ = B j.castSucc)
    (p q : Fin N → ℝ) (hp : ∀ j, |p j| ≤ ‖v j‖) (hq : ∀ j, |q j| ≤ ‖u j‖) :
    |∑ k, ∑ l, jumpR p k * jumpR q l * ((B k - B l) * Real.log |e k - e l|)| ≤
      60 * stepPow 4 e v ^ (1 / 4 : ℝ) * stepPow 4 e u ^ (1 / 4 : ℝ) *
        Real.sqrt (∑ j : Fin N, (B j.succ - B j.castSucc) ^ 2 / cellWidth e j) := by
  refine (Bridge4.calderon_real e he q p B hB).trans ?_
  have h1 := bridge5_pow_le e he p v hp
  have h2 := bridge5_pow_le e he q u hq
  have hS := Real.sqrt_nonneg (∑ j : Fin N, (B j.succ - B j.castSucc) ^ 2 / cellWidth e j)
  have a0 : 0 ≤ (∑ j, cellWidth e j * p j ^ 4) ^ (1 / 4 : ℝ) := by
    apply Real.rpow_nonneg
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (Bridge1.cellWidth_nonneg he j) (by positivity)
  have b0 : 0 ≤ (∑ j, cellWidth e j * q j ^ 4) ^ (1 / 4 : ℝ) := by
    apply Real.rpow_nonneg
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (Bridge1.cellWidth_nonneg he j) (by positivity)
  apply mul_le_mul_of_nonneg_right _ hS
  have := mul_le_mul h1 h2 b0 (a0.trans h1)
  rw [mul_assoc 60, mul_assoc 60]
  exact mul_le_mul_of_nonneg_left this (by norm_num)

/-- **Calderón's first commutator estimate** in its jump form on step functions. -/
theorem calderonJump : CalderonJump := by
  refine ⟨240, fun N e u v B he hB => ?_⟩
  set v1 : Fin N → ℝ := fun j => (v j).re with hv1
  set v2 : Fin N → ℝ := fun j => (v j).im with hv2
  set u1 : Fin N → ℝ := fun j => (u j).re with hu1
  set u2 : Fin N → ℝ := fun j => (u j).im with hu2
  set G : Fin (N + 1) → Fin (N + 1) → ℝ := fun k l => (B k - B l) * Real.log |e k - e l|
    with hG
  set D : (Fin N → ℝ) → (Fin N → ℝ) → ℝ :=
    fun p q => ∑ k, ∑ l, jumpR p k * jumpR q l * G k l with hD
  set M := 60 * stepPow 4 e v ^ (1 / 4 : ℝ) * stepPow 4 e u ^ (1 / 4 : ℝ) *
    Real.sqrt (∑ j : Fin N, (B j.succ - B j.castSucc) ^ 2 / cellWidth e j) with hM
  set z := ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
    (((B k - B l) * Real.log |e k - e l| : ℝ) : ℂ) with hz
  have hre : z.re = D v1 u1 + D v2 u2 := by
    simp only [hz, hD, hG, Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Bridge1.jump_re, Bridge1.jump_im]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have him : z.im = D v1 u2 - D v2 u1 := by
    simp only [hz, hD, hG, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Bridge1.jump_re, Bridge1.jump_im]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hrv : ∀ j, |v1 j| ≤ ‖v j‖ := fun j => Complex.abs_re_le_norm (v j)
  have hiv : ∀ j, |v2 j| ≤ ‖v j‖ := fun j => Complex.abs_im_le_norm (v j)
  have hru : ∀ j, |u1 j| ≤ ‖u j‖ := fun j => Complex.abs_re_le_norm (u j)
  have hiu : ∀ j, |u2 j| ≤ ‖u j‖ := fun j => Complex.abs_im_le_norm (u j)
  have d11 : |D v1 u1| ≤ M := bridge5_D_le e he u v B hB v1 u1 hrv hru
  have d22 : |D v2 u2| ≤ M := bridge5_D_le e he u v B hB v2 u2 hiv hiu
  have d12 : |D v1 u2| ≤ M := bridge5_D_le e he u v B hB v1 u2 hrv hiu
  have d21 : |D v2 u1| ≤ M := bridge5_D_le e he u v B hB v2 u1 hiv hru
  have hn : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
  rw [hre, him] at hn
  have a1 := abs_add_le (D v1 u1) (D v2 u2)
  have a2 := abs_sub (D v1 u2) (D v2 u1)
  have h240 : 240 * stepPow 4 e v ^ (1 / 4 : ℝ) * stepPow 4 e u ^ (1 / 4 : ℝ) *
      Real.sqrt (∑ j : Fin N, (B j.succ - B j.castSucc) ^ 2 / cellWidth e j) = 4 * M := by
    rw [hM]; ring
  rw [h240]
  linarith

end

end QueueByStack.Analysis
