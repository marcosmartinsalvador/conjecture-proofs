-- Third-party file (see THIRD_PARTY.md in this folder).
-- Source: openai/math, https://github.com/openai/math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68,
--   file lean/OAI/RepresentationTheory/KazhdanLusztig/CanonicalKL.lean (namespaces kept).
-- Licence: Apache License 2.0 (the repository LICENSE file). Copyright holder: the source names none
--   (no per-file header, no NOTICE file); the repository is published by OpenAI.
-- Changed: import paths; fixes for Lean 4.36.0 / Mathlib fc4f59e5: `Polynomial.coeff_monomial` -> `Polynomial.coeff_monomial_apply`; case name `h` renamed `ind`;
--   declarations not needed for R-polynomials, R-tilde and Dyer's formula removed.
import conjectures.tilted_r_polynomial_comparison.OaiOrdinaryR

namespace OAI

/-!
Canonical low-part construction, strict halfdegree, reciprocity and uniqueness; certification of the selected polynomials and interval ranks.
-/

section
namespace KLInvariance

open Polynomial

universe u v u' v'

variable {B : Type u} {W : Type v} [klPreservedInstance1 : Group W] {M : CoxeterMatrix B}

noncomputable local instance : DecidableEq W := Classical.decEq W

namespace CanonicalP

/-- The strict lower half of a polynomial, used in the KL recursion. -/
noncomputable def lowPart (d : ℕ) (p : ℤ[X]) : ℤ[X] :=
  ∑ n ∈ Finset.range ((d + 1) / 2), Polynomial.monomial n (p.coeff n)

@[simp] theorem coeff_lowPart (d : ℕ) (p : ℤ[X]) (n : ℕ) :
    (lowPart d p).coeff n = if 2 * n < d then p.coeff n else 0 := by
  classical
  simp only [lowPart, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  have he : n < (d + 1) / 2 ↔ 2 * n < d := by omega
  simp only [Finset.mem_range, he]

theorem lowPart_degree (d : ℕ) (p : ℤ[X]) (hd : 0 < d) :
    2 * (lowPart d p).natDegree < d := by
  have h : (lowPart d p).natDegree ≤ (d - 1) / 2 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_lowPart, ite_eq_right (by omega)]
  omega

/-- Solve the anti-reciprocal defect with the required strict degree bound. -/
theorem lowPart_solution (d : ℕ) (p : ℤ[X]) (hanti : reflect d p = -p) :
    reflect d (-lowPart d p) = -lowPart d p + p := by
  apply Polynomial.ext
  intro n
  have hc := congrArg (fun f : ℤ[X] => f.coeff n) hanti
  simp only [Polynomial.coeff_reflect, Polynomial.coeff_neg] at hc
  simp only [Polynomial.coeff_reflect, Polynomial.coeff_neg, Polynomial.coeff_add,
    coeff_lowPart]
  by_cases hn : n ≤ d
  · rw [Polynomial.revAt_le hn] at hc ⊢
    by_cases hlow : 2 * n < d
    · rw [ite_eq_left hlow, ite_eq_right (by omega)]
      ring
    · rw [ite_eq_right hlow]
      by_cases hmid : 2 * n = d
      · have hm : d - n = n := by omega
        rw [hm, ite_eq_right hlow]
        rw [hm] at hc
        linarith
      · rw [ite_eq_left (by omega)]
        linarith
  · rw [Polynomial.revAt_eq_self_of_lt (by omega)] at hc ⊢
    rw [ite_eq_right (by omega)]
    linarith

/-- The standard lower-half KL recursion, on the actual Bruhat interval.
Its reciprocity will be proved from the genuine R-kernel, not stipulated. -/
noncomputable def polynomial (cs : CoxeterSystem M W) (x y : W) : ℤ[X] := by
  classical
  exact if BruhatLE cs x y then
    if x = y then 1 else
      -lowPart (rankDifference cs x y)
        (∑ z ∈ (properIntervalFinset cs x y).attach,
          OrdinaryR.polynomial cs x z.val * polynomial cs z.val y)
    else 0
termination_by rankDifference cs x y
decreasing_by
  have hz := (mem_properIntervalFinset cs x y z.val).mp z.property
  have hlt := length_lt_of_bruhat_ne cs hz.2.1 hz.2.2
  have hle := length_le_of_bruhat cs hz.1
  dsimp [rankDifference]
  omega

@[simp] theorem polynomial_diagonal (cs : CoxeterSystem M W) (x : W) :
    polynomial cs x x = 1 := by
  rw [polynomial]
  simp [bruhat_refl]

theorem polynomial_zero (cs : CoxeterSystem M W) (x y : W)
    (hxy : ¬BruhatLE cs x y) : polynomial cs x y = 0 := by
  rw [polynomial, ite_eq_right hxy]

noncomputable def defect (cs : CoxeterSystem M W) (x y : W) : ℤ[X] :=
  ∑ z ∈ properIntervalFinset cs x y, OrdinaryR.polynomial cs x z * polynomial cs z y

theorem polynomial_recursion (cs : CoxeterSystem M W) (x y : W)
    (hxy : BruhatLE cs x y) (hne : x ≠ y) :
    polynomial cs x y = -lowPart (rankDifference cs x y) (defect cs x y) := by
  rw [polynomial, ite_eq_left hxy, ite_eq_right hne]
  rw [Finset.sum_attach _ (fun z => OrdinaryR.polynomial cs x z * polynomial cs z y), defect]

theorem polynomial_strict_degree (cs : CoxeterSystem M W) (x y : W)
    (hxy : BruhatLE cs x y) (hne : x ≠ y) :
    2 * (polynomial cs x y).natDegree < rankDifference cs x y := by
  rw [polynomial_recursion cs x y hxy hne, Polynomial.natDegree_neg]
  apply lowPart_degree
  have := length_lt_of_bruhat_ne cs hxy hne
  dsimp [rankDifference]
  omega

theorem polynomial_degree (cs : CoxeterSystem M W) (x y : W) :
    (polynomial cs x y).natDegree ≤ rankDifference cs x y := by
  by_cases hxy : BruhatLE cs x y
  · by_cases hne : x = y
    · subst y
      simp
    · have := polynomial_strict_degree cs x y hxy hne
      omega
  · rw [polynomial_zero cs x y hxy]
    simp

theorem defect_full_sum (cs : CoxeterSystem M W) (x y : W)
    (hxy : BruhatLE cs x y) :
    defect cs x y = (∑ z ∈ lowerFinset cs y,
      OrdinaryR.polynomial cs x z * polynomial cs z y) - polynomial cs x y := by
  rw [defect, sum_proper_eq_sub cs x y hxy]
  · simp
  · intro z hz
    rw [OrdinaryR.polynomial_zero cs x z hz, zero_mul]

theorem reversed_kernel_on_lower (cs : CoxeterSystem M W) (x y t : W)
    (hty : BruhatLE cs t y) :
    ∑ z ∈ lowerFinset cs y,
      reflect (rankDifference cs x z) (OrdinaryR.polynomial cs x z) *
        OrdinaryR.polynomial cs z t = if x = t then 1 else 0 := by
  classical
  rw [← OrdinaryR.polynomial_kernel_reverse cs x t]
  symm
  apply Finset.sum_subset
  · intro z hz
    exact (mem_lowerFinset cs y z).mpr
      (bruhat_trans cs ((mem_lowerFinset cs t z).mp hz) hty)
  · intro z hz hnt
    have hzt : ¬BruhatLE cs z t := fun h => hnt ((mem_lowerFinset cs t z).mpr h)
    rw [OrdinaryR.polynomial_zero cs z t hzt, mul_zero]

theorem reversed_kernel_on_proper (cs : CoxeterSystem M W) (x y t : W)
    (hxy : BruhatLE cs x y) (hty : BruhatLE cs t y) :
    ∑ z ∈ properIntervalFinset cs x y,
      reflect (rankDifference cs x z) (OrdinaryR.polynomial cs x z) *
        OrdinaryR.polynomial cs z t =
      (if x = t then 1 else 0) - OrdinaryR.polynomial cs x t := by
  rw [sum_proper_eq_sub cs x y hxy]
  · rw [reversed_kernel_on_lower cs x y t hty]
    simp [rankDifference]
  · intro z hz
    rw [OrdinaryR.polynomial_zero cs x z hz, reflect_zero, zero_mul]

/-- The reciprocity equation is a theorem of the lower-half construction. -/
theorem polynomial_reciprocity (cs : CoxeterSystem M W) (x y : W)
    (hxy : BruhatLE cs x y) :
    reflect (rankDifference cs x y) (polynomial cs x y) =
      ∑ z ∈ lowerFinset cs y, OrdinaryR.polynomial cs x z * polynomial cs z y := by
  classical
  suffices ∀ n : ℕ, ∀ x y : W, rankDifference cs x y = n → BruhatLE cs x y →
      reflect (rankDifference cs x y) (polynomial cs x y) =
        ∑ z ∈ lowerFinset cs y, OrdinaryR.polynomial cs x z * polynomial cs z y by
    exact this _ x y rfl hxy
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hn hxy
    by_cases hne : x = y
    · subst y
      rw [polynomial_diagonal]
      simp only [rankDifference, Nat.sub_self, Polynomial.reflect_one, pow_zero]
      symm
      rw [Finset.sum_eq_single x]
      · simp
      · intro z hz hzx
        have hnxz : ¬BruhatLE cs x z := fun hxz =>
          hzx (bruhat_antisymm cs ((mem_lowerFinset cs x z).mp hz) hxz)
        rw [OrdinaryR.polynomial_zero cs x z hnxz, zero_mul]
      · intro hmiss
        exact (hmiss ((mem_lowerFinset cs x x).mpr (bruhat_refl cs x))).elim
    · have hanti : reflect (rankDifference cs x y) (defect cs x y) = -defect cs x y := by
        rw [defect, reflect_finset_sum]
        have heq : ∀ z ∈ properIntervalFinset cs x y,
            reflect (rankDifference cs x y)
              (OrdinaryR.polynomial cs x z * polynomial cs z y) =
            reflect (rankDifference cs x z) (OrdinaryR.polynomial cs x z) *
              (∑ t ∈ lowerFinset cs y, OrdinaryR.polynomial cs z t * polynomial cs t y) := by
          intro z hz
          have hz := (mem_properIntervalFinset cs x y z).mp hz
          have hlt : rankDifference cs z y < n := by
            have := length_lt_of_bruhat_ne cs hz.2.1 hz.2.2
            have := length_le_of_bruhat cs hz.1
            dsimp [rankDifference] at hn ⊢
            omega
          rw [rankDifference_add cs hz.2.1 hz.1,
            reflect_mul _ _ (OrdinaryR.polynomial_degree cs x z) (polynomial_degree cs z y),
            ih _ hlt z y rfl hz.1]
        rw [Finset.sum_congr rfl heq]
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul]
        have hkernel : ∀ t ∈ lowerFinset cs y,
            (∑ z ∈ properIntervalFinset cs x y,
              reflect (rankDifference cs x z) (OrdinaryR.polynomial cs x z) *
                OrdinaryR.polynomial cs z t) * polynomial cs t y =
            ((if x = t then 1 else 0) - OrdinaryR.polynomial cs x t) * polynomial cs t y := by
          intro t ht
          rw [reversed_kernel_on_proper cs x y t hxy ((mem_lowerFinset cs y t).mp ht)]
        rw [Finset.sum_congr rfl hkernel]
        simp_rw [sub_mul, Finset.sum_sub_distrib]
        have hdelta : (∑ t ∈ lowerFinset cs y,
            (if x = t then (1 : ℤ[X]) else 0) * polynomial cs t y) = polynomial cs x y := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro t ht htx
            simp [Ne.symm htx]
          · intro hmiss
            exact (hmiss ((mem_lowerFinset cs y x).mpr hxy)).elim
        rw [hdelta]
        change polynomial cs x y - (∑ z ∈ lowerFinset cs y,
          OrdinaryR.polynomial cs x z * polynomial cs z y) = -defect cs x y
        rw [defect_full_sum cs x y hxy]
        ring
      rw [polynomial_recursion cs x y hxy hne, lowPart_solution _ _ hanti]
      rw [← polynomial_recursion cs x y hxy hne, defect_full_sum cs x y hxy]
      ring

end CanonicalP

/-- Finitely supported interval sums agree with the lower-ideal sums used in
our construction; all incomparable summands are literally zero. -/
theorem normalized_interval_sum (cs : CoxeterSystem M W) (x y : W) :
    (∑ᶠ z : Interval cs x y,
      OrdinaryR.polynomial cs x z.val * CanonicalP.polynomial cs z.val y) =
    ∑ z ∈ lowerFinset cs y,
      OrdinaryR.polynomial cs x z * CanonicalP.polynomial cs z y := by
  classical
  let := interval_finite cs x y
  let : Fintype (Interval cs x y) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have hsum := Finset.sum_subtype (F := (inferInstance : Fintype (Interval cs x y)))
    ((lowerFinset cs y).filter (fun z => BruhatLE cs x z))
    (fun z => by simp only [Finset.mem_filter, mem_lowerFinset]; exact and_comm)
    (fun z => OrdinaryR.polynomial cs x z * CanonicalP.polynomial cs z y)
  refine hsum.symm.trans ?_
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz hnot
  have hnxz : ¬BruhatLE cs x z := fun hxz => hnot (Finset.mem_filter.mpr ⟨hz, hxz⟩)
  rw [OrdinaryR.polynomial_zero cs x z hnxz, zero_mul]

/-- The selected polynomials really exist with the classical equal-parameter
normalization. This is a construction, not an extra hypothesis. -/
theorem constructed_normalizedKL (cs : CoxeterSystem M W) :
    NormalizedKL cs (OrdinaryR.polynomial cs, CanonicalP.polynomial cs) where
  R_diagonal := OrdinaryR.polynomial_diagonal cs
  R_zero := OrdinaryR.polynomial_zero cs
  R_recursion := OrdinaryR.polynomial_recursion cs
  P_diagonal := CanonicalP.polynomial_diagonal cs
  P_zero := CanonicalP.polynomial_zero cs
  P_degree := CanonicalP.polynomial_strict_degree cs
  reciprocity := by
    intro x y hxy
    rw [normalized_interval_sum]
    exact CanonicalP.polynomial_reciprocity cs x y hxy

theorem normalizedKL_existsUnique (cs : CoxeterSystem M W) :
    ∃! RP : PolynomialFamilies W, NormalizedKL cs RP := by
  refine ⟨(OrdinaryR.polynomial cs, CanonicalP.polynomial cs), constructed_normalizedKL cs, ?_⟩
  intro RP hRP
  exact normalizedKL_unique cs hRP (constructed_normalizedKL cs)

theorem klFamilies_spec (cs : CoxeterSystem M W) : NormalizedKL cs (klFamilies cs) := by
  exact Classical.epsilon_spec (normalizedKL_existsUnique cs).exists

theorem klFamilies_eq_constructed (cs : CoxeterSystem M W) :
    klFamilies cs = (OrdinaryR.polynomial cs, CanonicalP.polynomial cs) :=
  normalizedKL_unique cs (klFamilies_spec cs) (constructed_normalizedKL cs)

theorem klPolynomial_eq_constructed (cs : CoxeterSystem M W) (x y : W) :
    klPolynomial cs x y = CanonicalP.polynomial cs x y := by
  simp only [klPolynomial, klFamilies_eq_constructed]

theorem rPolynomial_eq_constructed (cs : CoxeterSystem M W) (x y : W) :
    rPolynomial cs x y = OrdinaryR.polynomial cs x y := by
  simp only [rPolynomial, klFamilies_eq_constructed]











end KLInvariance

end

end OAI
