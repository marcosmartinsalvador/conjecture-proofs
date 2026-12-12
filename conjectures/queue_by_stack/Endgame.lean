import conjectures.queue_by_stack.JAlgebra
import conjectures.queue_by_stack.ReflLists
import conjectures.queue_by_stack.SpectralIneq

/-!
the last step of the written proof in one inequality. With `f = chi r`, `Z = conj f * J_A f` and
`Z_s = conj f * J_{A,D_s} f`: the mean of `Z` has real part zero, `Z_s ∘ R_s = conj Z_s`,
hence `‖Z ∘ R_s - conj Z‖² ≤ 4 ‖Z - Z_s‖²`, and the spectral inequality gives
`‖J_A f‖² ≤ 4 E_s ‖J_{A,D_s} f - J_A f‖²`. The other files show the opposite
strict inequality for some `a, r` when `m` is large; that part is not in this file.
-/

namespace QueueByStack.Analysis

open Finset

variable {m : ℕ}

namespace Endgame

theorem val_sub_add (s x : Pt m) :
    ∃ k : ℤ, (((s - x).val : ℕ) : ℤ) + ((x.val : ℕ) : ℤ) = ((s.val : ℕ) : ℤ) + k * (2 ^ m : ℕ) := by
  have h : (((((s - x).val : ℕ) : ℤ) + ((x.val : ℕ) : ℤ) : ℤ) : ZMod (2 ^ m)) =
      ((((s.val : ℕ) : ℤ)) : ZMod (2 ^ m)) := by
    push_cast
    simp
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by linarith⟩

end Endgame

theorem chi_refl (r : ℕ) (s x : Pt m) :
    chi r (refl s x) = chi r s * (starRingEnd ℂ) (chi r x) := by
  obtain ⟨k, hk⟩ := Endgame.val_sub_add s x
  have hk' : (((s - x).val : ℕ) : ℂ) = ((s.val : ℕ) : ℂ) - ((x.val : ℕ) : ℂ) + (k : ℂ) * (2 ^ m : ℂ) := by
    have := congrArg (fun z : ℤ => (z : ℂ)) hk
    push_cast at this
    linear_combination this
  unfold chi refl
  rw [← Complex.exp_conj, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k * 2 ^ r, ?_⟩
  have h2 : (2 ^ m : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [map_div₀, map_mul, map_natCast, map_pow, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  rw [hk']
  field_simp
  ring

theorem norm_chi (r : ℕ) (x : Pt m) : ‖chi r x‖ = 1 := by
  unfold chi
  have : 2 * Real.pi * Complex.I * ((2 ^ r * x.val : ℕ) : ℂ) / (2 ^ m : ℂ) =
      ((2 * Real.pi * ((2 ^ r * x.val : ℕ) : ℝ) / 2 ^ m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

namespace Endgame

theorem conj_chi_mul (r : ℕ) (s : Pt m) : (starRingEnd ℂ) (chi r s) * chi r s = 1 := by
  rw [Complex.conj_mul', norm_chi]; simp

theorem norm_conj_chi_mul (r : ℕ) (x : Pt m) (z : ℂ) :
    ‖(starRingEnd ℂ) (chi r x) * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_conj, norm_chi, one_mul]

theorem sq_add_le (u v : ℂ) : ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 := norm_add_le u v
  have h2 := norm_nonneg (u + v)
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- `J_{A,D_s}` of the reflected character. -/
theorem J_refl {K : ℕ} (S : Fin (64 * m) → ZMod (2 ^ m)) (Y : ZMod (2 ^ m) → ℕ)
    (C : Fin (64 * m) → ZMod (2 ^ m) → Fin K) (hC : Constraints m K S Y C) (a r : ℕ)
    (i : Fin (64 * m)) (x : Pt m) :
    J Y (labAD a (S i) (C i)) (chi r) (refl (S i) x) =
      chi r (S i) * (starRingEnd ℂ) (J Y (labAD a (S i) (C i)) (chi r) x) := by
  obtain ⟨hW, hY⟩ := refl_lists S Y C hC a i
  have h := J_comp_perm Y (labAD a (S i) (C i)) (reflPerm (S i)) hW hY (chi r) x
  have e : (fun y => chi r ((reflPerm (S i)) y)) =
      fun y => chi r (S i) * (fun y => (starRingEnd ℂ) (chi r y)) y := by
    funext y; exact chi_refl r (S i) y
  rw [e, J_smul, J_conj] at h
  exact h.symm

end Endgame

theorem endgame (hm : 1 ≤ m) {K : ℕ} (S : Fin (64 * m) → ZMod (2 ^ m)) (hS : Spectral m S)
    (Y : ZMod (2 ^ m) → ℕ) (C : Fin (64 * m) → ZMod (2 ^ m) → Fin K)
    (hC : Constraints m K S Y C) (a r : ℕ) :
    normSq (J Y (labA a) (chi r)) ≤
      4 * (∑ i, normSq (fun x => J Y (labAD a (S i) (C i)) (chi r) x - J Y (labA a) (chi r) x))
        / (64 * m : ℝ) := by
  set f : Pt m → ℂ := chi r with hf
  set JA := J Y (labA a) f with hJA
  set Z : Pt m → ℂ := fun x => (starRingEnd ℂ) (f x) * JA x with hZ
  have hmean : (mean Z).re = 0 := re_inner_J_self Y (labA a) f
  have hnorm : normSq Z = normSq JA := by
    unfold normSq; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hZ, hf, Endgame.norm_conj_chi_mul]
  have key : ∀ i, normSq (fun x => Z (refl (S i) x) - (starRingEnd ℂ) (Z x)) ≤
      4 * normSq (fun x => J Y (labAD a (S i) (C i)) f x - JA x) := by
    intro i
    set Ji := J Y (labAD a (S i) (C i)) f with hJi
    set R := refl (S i) with hR
    set g : Pt m → ℝ := fun x => ‖Ji x - JA x‖ ^ 2 with hg
    have hpt : ∀ x, ‖Z (R x) - (starRingEnd ℂ) (Z x)‖ ^ 2 ≤ 2 * g (R x) + 2 * g x := by
      intro x
      have hc : Ji (R x) = f (S i) * (starRingEnd ℂ) (Ji x) :=
        Endgame.J_refl S Y C hC a r i x
      have hfR : f (R x) = f (S i) * (starRingEnd ℂ) (f x) := chi_refl r (S i) x
      have hZi : (starRingEnd ℂ) (f (R x)) * Ji (R x) =
          (starRingEnd ℂ) ((starRingEnd ℂ) (f x) * Ji x) := by
        rw [hc, hfR, map_mul, map_mul, Complex.conj_conj]
        have := Endgame.conj_chi_mul (m := m) r (S i)
        rw [← hf] at this
        linear_combination (f x * (starRingEnd ℂ) (Ji x)) * this
      have split : Z (R x) - (starRingEnd ℂ) (Z x) =
          (starRingEnd ℂ) (f (R x)) * (JA (R x) - Ji (R x)) +
            (starRingEnd ℂ) ((starRingEnd ℂ) (f x) * (Ji x - JA x)) := by
        simp only [hZ]
        rw [map_mul (starRingEnd ℂ) _ (Ji x - JA x), map_sub, map_mul]
        rw [map_mul] at hZi
        linear_combination hZi
      rw [split]
      refine (Endgame.sq_add_le _ _).trans (le_of_eq ?_)
      rw [Complex.norm_conj, hf, Endgame.norm_conj_chi_mul, Endgame.norm_conj_chi_mul,
        norm_sub_rev]
    unfold normSq
    have hsum : ∑ x, g (R x) = ∑ x, g x := Equiv.sum_comp (reflPerm (S i)) g
    have : ∑ x, ‖Z (R x) - (starRingEnd ℂ) (Z x)‖ ^ 2 ≤ 4 * ∑ x, g x := by
      calc ∑ x, ‖Z (R x) - (starRingEnd ℂ) (Z x)‖ ^ 2 ≤ ∑ x, (2 * g (R x) + 2 * g x) :=
            Finset.sum_le_sum fun x _ => hpt x
        _ = 4 * ∑ x, g x := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]; ring
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right this (by positivity)
  rw [← hnorm]
  refine (spectral_ineq hm S hS Z hmean).trans ?_
  rw [Finset.mul_sum]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum fun i _ => key i

end QueueByStack.Analysis
