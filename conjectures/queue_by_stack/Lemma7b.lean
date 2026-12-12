import conjectures.queue_by_stack.Lemma7a

/-!
# Lemma 7, part b: the derivative of the interpolated pairing is bounded by `CalderonJump`

A step towards `lemma7_of_calderon` (see `Lemma7.lean`).
-/

namespace QueueByStack.Analysis

namespace Lemma7b

open Finset Lemma7a

noncomputable section

variable {N : ℕ}

theorem cellWidth_eT (p p' : Fin N → ℝ) (t : ℝ) (j : Fin N) :
    cellWidth (eT p p' t) j = (1 - t) * p j + t * p' j := by
  have h1 := edgesOf_succ_sub p j
  have h2 := edgesOf_succ_sub p' j
  unfold cellWidth eT
  linear_combination (1 - t) * h1 + t * h2

theorem vel_succ_sub (p p' : Fin N → ℝ) (j : Fin N) :
    vel p p' j.succ - vel p p' j.castSucc = p' j - p j := by
  have h1 := edgesOf_succ_sub p j
  have h2 := edgesOf_succ_sub p' j
  unfold vel
  linear_combination h2 - h1

theorem stepPow_le_one (p p' : Fin N → ℝ) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, 0 ≤ p' j)
    (hs : ∑ j, p j = 1) (hs' : ∑ j, p' j = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (v : Fin N → ℂ) (hv : ∀ j, ‖v j‖ ≤ 1) :
    0 ≤ stepPow 4 (eT p p' t) v ∧ stepPow 4 (eT p p' t) v ≤ 1 := by
  unfold stepPow
  simp only [cellWidth_eT]
  have hw : ∀ j, 0 ≤ (1 - t) * p j + t * p' j := fun j =>
    add_nonneg (mul_nonneg (by linarith) (hp j)) (mul_nonneg ht0 (hp' j))
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  · calc ∑ j, ((1 - t) * p j + t * p' j) * ‖v j‖ ^ 4
        ≤ ∑ j, ((1 - t) * p j + t * p' j) := by
          apply Finset.sum_le_sum; intro j _
          have h4 : ‖v j‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hv j)
          nlinarith [hw j]
      _ = 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, hs']; ring

theorem dissipation_le (p p' : Fin N → ℝ) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, 0 ≤ p' j)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∑ j, (vel p p' j.succ - vel p p' j.castSucc) ^ 2 / cellWidth (eT p p' t) j ≤
      (∑ j, |p j - p' j|) / min t (1 - t) := by
  have hm : 0 < min t (1 - t) := lt_min ht0 (by linarith)
  rw [Finset.sum_div]
  apply Finset.sum_le_sum; intro j _
  rw [vel_succ_sub, cellWidth_eT]
  set w := (1 - t) * p j + t * p' j with hwdef
  have hw : 0 ≤ w := add_nonneg (mul_nonneg (by linarith) (hp j)) (mul_nonneg ht0.le (hp' j))
  rcases hw.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; positivity
  · rw [div_le_div_iff₀ hpos hm]
    have hd : |p j - p' j| * min t (1 - t) ≤ w := by
      have m1 : min t (1 - t) ≤ t := min_le_left _ _
      have m2 : min t (1 - t) ≤ 1 - t := min_le_right _ _
      have hpj := hp j
      have hpj' := hp' j
      rcases abs_cases (p j - p' j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith
    have hsq : (p' j - p j) ^ 2 = |p j - p' j| * |p j - p' j| := by
      rw [← sq, sq_abs]; ring
    rw [hsq]
    calc |p j - p' j| * |p j - p' j| * min t (1 - t)
        = |p j - p' j| * (|p j - p' j| * min t (1 - t)) := by ring
      _ ≤ |p j - p' j| * w := mul_le_mul_of_nonneg_left hd (abs_nonneg _)

theorem norm_GD_le {C : ℝ} (hC : ∀ (N : ℕ) (e : Fin (N + 1) → ℝ) (u v : Fin N → ℂ)
      (B : Fin (N + 1) → ℝ),
      Monotone e → (∀ j : Fin N, cellWidth e j = 0 → B j.succ = B j.castSucc) →
        ‖∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
            (((B k - B l) * Real.log |e k - e l| : ℝ) : ℂ)‖ ≤
          C * stepPow 4 e v ^ (1 / 4 : ℝ) * stepPow 4 e u ^ (1 / 4 : ℝ) *
            Real.sqrt (∑ j : Fin N, (B j.succ - B j.castSucc) ^ 2 / cellWidth e j))
    (p p' : Fin N → ℝ) (u v : Fin N → ℂ) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, 0 ≤ p' j)
    (hs : ∑ j, p j = 1) (hs' : ∑ j, p' j = 1) (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖GD p p' u v t‖ ≤
      |C| / Real.pi * Real.sqrt ((∑ j, |p j - p' j|) / min t (1 - t)) := by
  have hw : ∀ j, 0 ≤ cellWidth (eT p p' t) j := fun j => by
    rw [cellWidth_eT]
    exact add_nonneg (mul_nonneg (by linarith) (hp j)) (mul_nonneg ht0.le (hp' j))
  have hmono : Monotone (eT p p' t) := by
    rw [Fin.monotone_iff_le_succ]; intro j
    have := hw j; unfold cellWidth at this; linarith
  have hzero : ∀ j : Fin N, cellWidth (eT p p' t) j = 0 →
      vel p p' j.succ = vel p p' j.castSucc := by
    intro j hj
    rw [cellWidth_eT] at hj
    have a1 : 0 ≤ (1 - t) * p j := mul_nonneg (by linarith) (hp j)
    have a2 : 0 ≤ t * p' j := mul_nonneg ht0.le (hp' j)
    have z1 : (1 - t) * p j = 0 := by linarith
    have z2 : t * p' j = 0 := by linarith
    have e1 : p j = 0 := (mul_eq_zero.mp z1).resolve_left (by linarith)
    have e2 : p' j = 0 := (mul_eq_zero.mp z2).resolve_left ht0.ne'
    have := vel_succ_sub p p' j
    rw [e1, e2] at this
    linarith
  have hcal := hC N (eT p p' t) u v (vel p p') hmono hzero
  obtain ⟨hv0, hv1⟩ := stepPow_le_one p p' hp hp' hs hs' ht0.le ht1.le v hv
  obtain ⟨hu0, hu1⟩ := stepPow_le_one p p' hp hp' hs hs' ht0.le ht1.le u hu
  set S := ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
    (((vel p p' k - vel p p' l) * Real.log |eT p p' t k - eT p p' t l| : ℝ) : ℂ) with hS
  set X := ∑ j : Fin N, (vel p p' j.succ - vel p p' j.castSucc) ^ 2 / cellWidth (eT p p' t) j
  set a := stepPow 4 (eT p p' t) v ^ (1 / 4 : ℝ)
  set b := stepPow 4 (eT p p' t) u ^ (1 / 4 : ℝ)
  have ha0 : 0 ≤ a := Real.rpow_nonneg hv0 _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hu0 _
  have ha1 : a ≤ 1 := Real.rpow_le_one hv0 hv1 (by norm_num)
  have hb1 : b ≤ 1 := Real.rpow_le_one hu0 hu1 (by norm_num)
  have hX : Real.sqrt X ≤ Real.sqrt ((∑ j, |p j - p' j|) / min t (1 - t)) :=
    Real.sqrt_le_sqrt (dissipation_le p p' hp hp' ht0 ht1)
  have hsX : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
  have hSle : ‖S‖ ≤ |C| * Real.sqrt ((∑ j, |p j - p' j|) / min t (1 - t)) := by
    calc ‖S‖ ≤ C * a * b * Real.sqrt X := hcal
      _ ≤ |C| * a * b * Real.sqrt X := by
          gcongr
          exact le_abs_self C
      _ = |C| * (a * b) * Real.sqrt X := by ring
      _ ≤ |C| * 1 * Real.sqrt X := by
          gcongr
          nlinarith
      _ ≤ |C| * Real.sqrt ((∑ j, |p j - p' j|) / min t (1 - t)) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hX (abs_nonneg C)
  have hGD : GD p p' u v t = -((1 / Real.pi : ℝ) : ℂ) * S := rfl
  rw [hGD, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  calc 1 / Real.pi * ‖S‖ ≤ 1 / Real.pi * (|C| * Real.sqrt ((∑ j, |p j - p' j|) / min t (1 - t))) :=
        mul_le_mul_of_nonneg_left hSle (by positivity)
    _ = _ := by ring

end

end Lemma7b

end QueueByStack.Analysis
