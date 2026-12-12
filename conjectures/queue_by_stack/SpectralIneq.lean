import conjectures.queue_by_stack.Basic

/-!
the last step of the written proof, last step: if every nontrivial character has mean of modulus at most
`1/2` over the residues, then for every complex function `Z` on the points whose mean has
real part zero, the average over the residues `s` of `‖Z ∘ R_s - conj Z‖²` is at least
`‖Z‖²`.

Proof. With `F k = ∑ x, e(-x k) Z x` (the discrete Fourier transform), one has
`∑ k, F k ^ 2 e(k s) = 2^m ∑ x, Z x Z (s - x)` and Parseval `∑ k, ‖F k‖² = 2^m ∑ x, ‖Z x‖²`.
Pointwise `‖Z (s - x) - conj (Z x)‖² = ‖Z (s - x)‖² + ‖Z x‖² - 2 Re (Z (s - x) Z x)`, and the
real part of `∑ i ∑ x Z (S i - x) Z x` is at most `(d/2) ∑ x ‖Z x‖²`: each Fourier mode
`k ≠ 0` is damped by the spectral hypothesis, and the mode `k = 0` contributes
`d (∑ Z)²`, whose real part is `≤ 0` because `∑ Z` is purely imaginary.
-/

namespace QueueByStack.Analysis

open Finset

namespace SpectralIneq

noncomputable section

variable {m : ℕ}

/-- The standard additive character of `ZMod (2^m)`: `k ↦ exp(2πi k / 2^m)`. -/
abbrev chr : AddChar (Pt m) ℂ := ZMod.stdAddChar

/-- Discrete Fourier transform (unnormalised). -/
def F (Z : Pt m → ℂ) (k : Pt m) : ℂ := ∑ x, chr (-(x * k)) * Z x

lemma orth (y : Pt m) : ∑ k : Pt m, chr (k * y) = if y = 0 then (2 ^ m : ℂ) else 0 := by
  rw [AddChar.sum_mulShift y (ZMod.isPrimitive_stdAddChar _)]
  simp [ZMod.card]

lemma F_sq_mul (Z : Pt m → ℂ) (k s : Pt m) :
    F Z k ^ 2 * chr (k * s) = ∑ x, ∑ y, Z x * Z y * chr (k * (s - x - y)) := by
  rw [sq, F, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : k * (s - x - y) = -(x * k) + -(y * k) + k * s := by ring
  rw [this, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

lemma conv (Z : Pt m → ℂ) (s : Pt m) :
    ∑ k, F Z k ^ 2 * chr (k * s) = 2 ^ m * ∑ x, Z (s - x) * Z x := by
  simp_rw [F_sq_mul]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orth]
  have : ∀ y : Pt m, (s - x - y = 0) ↔ (s - x = y) := fun y => sub_eq_zero
  simp_rw [this, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

lemma F_mul_conj (Z : Pt m → ℂ) (k : Pt m) :
    F Z k * (starRingEnd ℂ) (F Z k) =
      ∑ x, ∑ y, Z x * (starRingEnd ℂ) (Z y) * chr (k * (y - x)) := by
  rw [F, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, ← AddChar.map_neg_eq_conj, neg_neg]
  have : k * (y - x) = -(x * k) + y * k := by ring
  rw [this, AddChar.map_add_eq_mul]
  ring

lemma parseval_c (Z : Pt m → ℂ) :
    ∑ k, F Z k * (starRingEnd ℂ) (F Z k) =
      2 ^ m * ∑ x, Z x * (starRingEnd ℂ) (Z x) := by
  simp_rw [F_mul_conj]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orth]
  have : ∀ y : Pt m, (y - x = 0) ↔ (x = y) := fun y => by rw [sub_eq_zero, eq_comm]
  simp_rw [this, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  ring

lemma parseval (Z : Pt m → ℂ) :
    ∑ k, ‖F Z k‖ ^ 2 = 2 ^ m * ∑ x, ‖Z x‖ ^ 2 := by
  have h := parseval_c Z
  simp_rw [Complex.mul_conj'] at h
  exact_mod_cast h

/-- The character of `Spectral` is `chr (k * s)`. -/
lemma exp_eq_chr (k s : Pt m) :
    Complex.exp (2 * Real.pi * Complex.I * ((k.val * s.val : ℕ) : ℂ) / (2 ^ m : ℂ)) =
      chr (k * s) := by
  have h1 : k * s = ((k.val * s.val : ℕ) : Pt m) := by
    simp [Nat.cast_mul]
  rw [h1, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  rfl

lemma spectral_bound (S : Fin (64 * m) → Pt m) (hS : Spectral m S) (k : Pt m) (hk : k ≠ 0) :
    ‖∑ i, chr (k * S i)‖ ≤ (64 * m : ℝ) / 2 := by
  have h := hS k hk
  simp_rw [exp_eq_chr] at h
  rw [norm_div] at h
  have hd : ‖((64 * m : ℕ) : ℂ)‖ = (64 * m : ℝ) := by
    rw [Complex.norm_natCast]; push_cast; ring
  rw [hd] at h
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    simp
  · have hpos : (0 : ℝ) < 64 * m := by positivity
    rw [div_le_iff₀ hpos] at h
    linarith

lemma mode_bound (S : Fin (64 * m) → Pt m) (hS : Spectral m S) (Z : Pt m → ℂ)
    (hZ : (∑ x, Z x).re = 0) (k : Pt m) :
    (F Z k ^ 2 * ∑ i, chr (k * S i)).re ≤ (64 * m : ℝ) / 2 * ‖F Z k‖ ^ 2 := by
  by_cases hk : k = 0
  · subst hk
    have hF : F Z 0 = ∑ x, Z x := by simp [F]
    have hsum : (∑ i : Fin (64 * m), chr ((0 : Pt m) * S i)) = ((64 * m : ℕ) : ℂ) := by
      simp
    rw [hF, hsum]
    have h1 : ((∑ x, Z x) ^ 2 * ((64 * m : ℕ) : ℂ)).re
        = -((∑ x, Z x).im ^ 2 * (64 * m : ℝ)) := by
      rw [show ((64 * m : ℕ) : ℂ) = (((64 * m : ℕ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_mul_ofReal, sq, Complex.mul_re, hZ]
      push_cast; ring
    rw [h1]
    have : 0 ≤ (∑ x, Z x).im ^ 2 * (64 * m : ℝ) := by positivity
    have : 0 ≤ (64 * m : ℝ) / 2 * ‖∑ x, Z x‖ ^ 2 := by positivity
    linarith
  · calc (F Z k ^ 2 * ∑ i, chr (k * S i)).re ≤ ‖F Z k ^ 2 * ∑ i, chr (k * S i)‖ :=
          Complex.re_le_norm _
      _ = ‖F Z k‖ ^ 2 * ‖∑ i, chr (k * S i)‖ := by rw [norm_mul, norm_pow]
      _ ≤ ‖F Z k‖ ^ 2 * ((64 * m : ℝ) / 2) := by
          gcongr; exact spectral_bound S hS k hk
      _ = (64 * m : ℝ) / 2 * ‖F Z k‖ ^ 2 := by ring

lemma key (S : Fin (64 * m) → Pt m) (hS : Spectral m S) (Z : Pt m → ℂ)
    (hZ : (∑ x, Z x).re = 0) :
    (∑ i, ∑ x, Z (S i - x) * Z x).re ≤ (64 * m : ℝ) / 2 * ∑ x, ‖Z x‖ ^ 2 := by
  have h1 : (2 ^ m : ℂ) * ∑ i, ∑ x, Z (S i - x) * Z x =
      ∑ k, F Z k ^ 2 * ∑ i, chr (k * S i) := by
    rw [Finset.mul_sum]
    simp_rw [← conv, Finset.mul_sum]
    rw [Finset.sum_comm]
  have h2 : ((2 ^ m : ℂ) * ∑ i, ∑ x, Z (S i - x) * Z x).re =
      (2 ^ m : ℝ) * (∑ i, ∑ x, Z (S i - x) * Z x).re := by
    rw [show (2 ^ m : ℂ) = ((2 ^ m : ℝ) : ℂ) by push_cast; rfl, mul_comm,
      Complex.re_mul_ofReal, mul_comm]
  have h3 : (2 ^ m : ℝ) * (∑ i, ∑ x, Z (S i - x) * Z x).re ≤
      (2 ^ m : ℝ) * ((64 * m : ℝ) / 2 * ∑ x, ‖Z x‖ ^ 2) := by
    rw [← h2, h1, Complex.re_sum]
    calc ∑ k, (F Z k ^ 2 * ∑ i, chr (k * S i)).re
        ≤ ∑ k, (64 * m : ℝ) / 2 * ‖F Z k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => mode_bound S hS Z hZ k
      _ = (2 ^ m : ℝ) * ((64 * m : ℝ) / 2 * ∑ x, ‖Z x‖ ^ 2) := by
          rw [← Finset.mul_sum, parseval]; ring
  exact le_of_mul_le_mul_left h3 (by positivity)

lemma pointwise (a c : ℂ) :
    ‖a - (starRingEnd ℂ) c‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 - 2 * (a * c).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.mul_re]
  ring

lemma sum_refl_norm (Z : Pt m → ℂ) (s : Pt m) :
    ∑ x, ‖Z (s - x)‖ ^ 2 = ∑ x, ‖Z x‖ ^ 2 :=
  Fintype.sum_equiv (Equiv.subLeft s) _ _ (fun _ => rfl)

lemma sum_one (Z : Pt m → ℂ) (s : Pt m) :
    ∑ x, ‖Z (s - x) - (starRingEnd ℂ) (Z x)‖ ^ 2 =
      2 * ∑ x, ‖Z x‖ ^ 2 - 2 * (∑ x, Z (s - x) * Z x).re := by
  simp_rw [pointwise]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_refl_norm, Complex.re_sum,
    ← Finset.mul_sum]
  ring

end

end SpectralIneq

variable {m : ℕ}

theorem spectral_ineq (hm : 1 ≤ m) (S : Fin (64 * m) → Pt m) (hS : Spectral m S)
    (Z : Pt m → ℂ) (hZ : (mean Z).re = 0) :
    normSq Z ≤
      (∑ i, normSq (fun x => Z (refl (S i) x) - (starRingEnd ℂ) (Z x))) / (64 * m : ℝ) := by
  open SpectralIneq in
  have hZ' : (∑ x, Z x).re = 0 := by
    have : (∑ x, Z x) = mean Z * ((2 ^ m : ℝ) : ℂ) := by
      rw [mean]; push_cast; field_simp
    rw [this, Complex.re_mul_ofReal, hZ, zero_mul]
  have hk := key S hS Z hZ'
  set A := ∑ x, ‖Z x‖ ^ 2 with hA
  have hsum : ∑ i, normSq (fun x => Z (refl (S i) x) - (starRingEnd ℂ) (Z x)) =
      (2 * (64 * m : ℝ) * A - 2 * (∑ i, ∑ x, Z (S i - x) * Z x).re) / 2 ^ m := by
    simp only [normSq, refl]
    rw [← Finset.sum_div]
    congr 1
    simp_rw [sum_one, Complex.re_sum]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [← Finset.mul_sum, hA]
    push_cast
    ring
  rw [hsum, normSq, ← hA]
  have hpos : (0 : ℝ) < 64 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  rw [div_div, le_div_iff₀ (by positivity)]
  have hAd : A / 2 ^ m * (2 ^ m * (64 * m)) = A * (64 * m) := by
    field_simp
  rw [hAd]
  nlinarith

end QueueByStack.Analysis
