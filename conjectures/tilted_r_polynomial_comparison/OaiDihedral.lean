-- Third-party file (see THIRD_PARTY.md in this folder).
-- Source: openai/math, https://github.com/openai/math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68,
--   file lean/OAI/RepresentationTheory/KazhdanLusztig/Dihedral.lean (namespaces kept).
-- Licence: Apache License 2.0 (the repository LICENSE file). Copyright holder: the source names none
--   (no per-file header, no NOTICE file); the repository is published by OpenAI.
-- Changed: import paths; fixes for Lean 4.36.0 / Mathlib fc4f59e5: `Nat.strong_induction_on` case name `h` renamed `ind`;
--   declarations not needed for R-polynomials, R-tilde and Dyer's formula removed.
import conjectures.tilted_r_polynomial_comparison.OaiCanonicalKL

namespace OAI

/-!
Interval restrictions, dihedral Coxeter and Hecke calculations, and the genuine square-parameter R normalization.
-/

section

namespace KLInvariance

universe u₁ v₁ u₂ v₂
variable {B : Type u₁} {W : Type v₁} [Group W] {M : CoxeterMatrix B}
variable {B' : Type u₂} {W' : Type v₂} [Group W'] {M' : CoxeterMatrix B'}

/-- Restriction of the actual interval isomorphism to any subinterval. This
is the same unlabeled map, not a new isomorphism with extra structure. -/
def intervalIso_restrict (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')
    {u b : W} {u' b' : W'} (ι : Interval cs u b ≃o Interval cs' u' b')
    (x y : Interval cs u b) :
    Interval cs x.val y.val ≃o Interval cs' (ι x).val (ι y).val where
  toFun z :=
    let zI : Interval cs u b := ⟨z.val, bruhat_trans cs x.property.1 z.property.1,
      bruhat_trans cs z.property.2 y.property.2⟩
    ⟨(ι zI).val, ι.monotone (show x ≤ zI from z.property.1),
      ι.monotone (show zI ≤ y from z.property.2)⟩
  invFun z :=
    let zI : Interval cs' u' b' := ⟨z.val,
      bruhat_trans cs' (ι x).property.1 z.property.1,
      bruhat_trans cs' z.property.2 (ι y).property.2⟩
    ⟨(ι.symm zI).val,
      by
        change x ≤ ι.symm zI
        simpa only [OrderIso.symm_apply_apply] using
          ι.symm.monotone (show ι x ≤ zI from z.property.1),
      by
        change ι.symm zI ≤ y
        simpa only [OrderIso.symm_apply_apply] using
          ι.symm.monotone (show zI ≤ ι y from z.property.2)⟩
  left_inv z := by
    apply Subtype.ext
    let zI : Interval cs u b := ⟨z.val, bruhat_trans cs x.property.1 z.property.1,
      bruhat_trans cs z.property.2 y.property.2⟩
    change (ι.symm (ι zI)).val = zI.val
    rw [ι.symm_apply_apply]
  right_inv z := by
    apply Subtype.ext
    let zI : Interval cs' u' b' := ⟨z.val,
      bruhat_trans cs' (ι x).property.1 z.property.1,
      bruhat_trans cs' z.property.2 (ι y).property.2⟩
    change (ι (ι.symm zI)).val = zI.val
    rw [ι.apply_symm_apply]
  map_rel_iff' := by
    intro z w
    exact ι.map_rel_iff

@[simp] theorem intervalIso_restrict_val (cs : CoxeterSystem M W)
    (cs' : CoxeterSystem M' W') {u b : W} {u' b' : W'}
    (ι : Interval cs u b ≃o Interval cs' u' b') (x y : Interval cs u b)
    (z : Interval cs x.val y.val) :
    (intervalIso_restrict cs cs' ι x y z).val =
      (ι ⟨z.val, bruhat_trans cs x.property.1 z.property.1,
        bruhat_trans cs z.property.2 y.property.2⟩).val := rfl

end KLInvariance

namespace KLInvariance.Dihedral

variable {W : Type*} [Group W] {M : CoxeterMatrix Bool}

/-- The alternating expression starting with `i`, unlike Mathlib's
`alternatingWord`, which specifies the final letter. -/
def alt (i : Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => i :: alt (!i) n

@[simp] theorem alt_zero (i : Bool) : alt i 0 = [] := rfl
@[simp] theorem alt_succ (i : Bool) (n : ℕ) : alt i (n+1) = i :: alt (!i) n := rfl
@[simp] theorem length_alt (i : Bool) (n : ℕ) : (alt i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp] theorem take_alt (i : Bool) (k n : ℕ) : (alt i n).take k = alt i (min k n) := by
  induction n generalizing i k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k => simp [ih]

theorem reduced_cons_cons_ne (cs : CoxeterSystem M W) {i j : Bool} {ω : List Bool}
    (h : cs.IsReduced (i :: j :: ω)) : i ≠ j := by
  rintro rfl
  have hlen := cs.length_wordProd_le ω
  have heq := h.eq
  simp only [cs.wordProd_cons, cs.simple_mul_simple_cancel_left, List.length_cons] at heq
  omega

theorem reduced_cons_eq_alt (cs : CoxeterSystem M W) (i : Bool) (ω : List Bool)
    (h : cs.IsReduced (i :: ω)) : i :: ω = alt i (ω.length + 1) := by
  induction ω generalizing i with
  | nil => simp
  | cons j ω ih =>
    have hj : j = !i := by
      have := reduced_cons_cons_ne cs h
      cases i <;> cases j <;> simp_all
    have hω : cs.IsReduced (j :: ω) := by simpa using h.drop 1
    rw [show (j :: ω).length + 1 = (ω.length + 1) + 1 by rfl, alt_succ]
    congr 1
    rw [ih j hω, hj]

theorem reduced_eq_alt (cs : CoxeterSystem M W) (ω : List Bool)
    (h : cs.IsReduced ω) : ∃ i, ω = alt i ω.length := by
  cases ω with
  | nil => exact ⟨false, rfl⟩
  | cons i ω => exact ⟨i, reduced_cons_eq_alt cs i ω h⟩

theorem exists_alt (cs : CoxeterSystem M W) (w : W) :
    ∃ i, w = cs.wordProd (alt i (cs.length w)) := by
  obtain ⟨ω, hω, hw⟩ := cs.exists_isReduced w
  obtain ⟨i, hi⟩ := reduced_eq_alt cs ω hω
  refine ⟨i, ?_⟩
  rw [hw, hω.eq, ← hi]

theorem reduced_alt_take (cs : CoxeterSystem M W) {i : Bool} {k n : ℕ}
    (h : cs.IsReduced (alt i n)) (hk : k ≤ n) : cs.IsReduced (alt i k) := by
  simpa only [take_alt, Nat.min_eq_left hk] using h.take k

theorem alt_sublist (i : Bool) {k n : ℕ} (h : k ≤ n) : (alt i k).Sublist (alt i n) := by
  simpa only [take_alt, Nat.min_eq_left h] using List.take_sublist k (alt i n)

end KLInvariance.Dihedral

namespace KLInvariance.Dihedral

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {W : Type*} [Group W] {M : CoxeterMatrix Bool}

/-- In a rank-two Coxeter system, every strictly shorter element lies below
every longer element. This uses the actual Bruhat subword theorem. -/
theorem shorter_bruhat (cs : CoxeterSystem M W) {x w : W}
    (h : cs.length x < cs.length w) : BruhatLE cs x w := by
  obtain ⟨i, hi⟩ := exists_alt cs w
  obtain ⟨j, hj⟩ := exists_alt cs x
  have hr : cs.IsReduced (alt i (cs.length w)) := by
    change cs.length (cs.wordProd (alt i (cs.length w))) = (alt i (cs.length w)).length
    rw [← hi, length_alt]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show cs.length w ≠ 0 by omega)
  rw [hn] at hi hr h
  rw [hi, hj]
  apply bruhat_of_subword cs _ hr
  by_cases hji : j = i
  · subst j
    exact alt_sublist i (by omega)
  · have hj' : j = !i := by cases i <;> cases j <;> first | rfl | exact (hji rfl).elim
    rw [hj', alt_succ]
    exact (alt_sublist (!i) (by omega)).cons i

theorem bruhat_iff_length_lt_or_eq (cs : CoxeterSystem M W) (x w : W) :
    BruhatLE cs x w ↔ cs.length x < cs.length w ∨ x = w := by
  constructor
  · intro h
    by_cases he : x = w
    · exact Or.inr he
    · exact Or.inl (length_lt_of_bruhat_ne cs h he)
  · rintro (h | rfl)
    · exact shorter_bruhat cs h
    · exact bruhat_refl cs _

theorem eq_alt_of_descent (cs : CoxeterSystem M W) (i : Bool) {w : W}
    (h : cs.length (cs.simple i * w) < cs.length w) :
    w = cs.wordProd (alt i (cs.length w)) := by
  obtain ⟨ω, hω, hw⟩ := cs.exists_isReduced (cs.simple i * w)
  have hlen : cs.length w = ω.length + 1 := by
    have := cs.length_simple_mul w i
    rw [hw, hω.eq] at this h
    omega
  have hp : cs.wordProd (i :: ω) = w := by
    simp only [cs.wordProd_cons, ← hw, cs.simple_mul_simple_cancel_left]
  have hr : cs.IsReduced (i :: ω) := by
    simpa only [CoxeterSystem.IsReduced, hp, List.length_cons] using hlen
  rw [hlen, ← reduced_cons_eq_alt cs i ω hr, hp]

end KLInvariance.Dihedral

namespace KLInvariance.Dihedral

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

open Hecke (Space basis)
variable {W : Type*} [Group W] {M : CoxeterMatrix Bool}
variable {C : Type*} [CommRing C]

noncomputable def lowerSum (cs : CoxeterSystem M W) (w : W) : Space W C :=
  ∑ z ∈ lowerFinset cs w, basis z

@[simp] theorem lowerSum_coeff (cs : CoxeterSystem M W) (w x : W) :
    (lowerSum cs w : Space W C) x = if BruhatLE cs x w then 1 else 0 := by
  classical
  simp [lowerSum, basis, Finsupp.single_apply, eq_comm]

@[simp] theorem lowerSum_one (cs : CoxeterSystem M W) :
    (lowerSum cs 1 : Space W C) = basis 1 := by
  classical
  ext x
  simp only [lowerSum_coeff, basis, Finsupp.single_apply]
  have h : BruhatLE cs x 1 ↔ 1 = x := by
    rw [bruhat_iff_length_lt_or_eq]
    simp [eq_comm]
  rw [h]


end KLInvariance.Dihedral

namespace KLInvariance.Dihedral

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

open Hecke (Space basis)
variable {W : Type*} [Group W] {M : CoxeterMatrix Bool}
variable {C : Type*} [CommRing C]



noncomputable def correction (cs : CoxeterSystem M W) (i : Bool) (n : ℕ) : Space W C :=
  if n = 0 then 0 else lowerSum cs (cs.wordProd (alt i n))

@[simp] theorem correction_coeff (cs : CoxeterSystem M W) (i : Bool) (n : ℕ) (x : W) :
    (correction cs i n : Space W C) x =
      if 0 < n ∧ BruhatLE cs x (cs.wordProd (alt i n)) then 1 else 0 := by
  classical
  by_cases h : n = 0
  · simp [correction, h]
  · have hn : 0 < n := Nat.pos_of_ne_zero h
    simp [correction, h, hn]


end KLInvariance.Dihedral

namespace KLInvariance.HeckeQ

universe uR vR
variable {B : Type uR} {W : Type vR} [Group W] {M : CoxeterMatrix B}
variable {C : Type*} [CommRing C]

noncomputable def dualR (cs : CoxeterSystem M W) (q : Cˣ) (x y : W) : C :=
  (-(q : C)) ^ cs.length y * (-(↑q⁻¹ : C)) ^ cs.length x * rValue cs q⁻¹ x y

@[simp] theorem dualR_diagonal (cs : CoxeterSystem M W) (q : Cˣ) (x : W) :
    dualR cs q x x = 1 := by
  rw [dualR, rValue_diagonal, mul_one, ← mul_pow]
  simp





end KLInvariance.HeckeQ

namespace KLInvariance.Dihedral

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

open Hecke (Space basis)
variable {W : Type*} [Group W] {M : CoxeterMatrix Bool}
variable {C : Type*} [CommRing C]

@[simp] theorem lowerSum_simple (cs : CoxeterSystem M W) (i : Bool) :
    (lowerSum cs (cs.simple i) : Space W C) = basis 1 + basis (cs.simple i) := by
  classical
  ext x
  rw [lowerSum_coeff, bruhat_iff_length_lt_or_eq, cs.length_simple]
  simp only [Nat.lt_one_iff, cs.length_eq_zero_iff, Finsupp.add_apply, basis,
    Finsupp.single_apply]
  have hi : cs.simple i ≠ 1 := by
    intro h
    have := cs.length_simple i
    simp [h] at this
  by_cases hx : x = 1
  · subst x
    simp [hi]
  · by_cases hs : x = cs.simple i
    · subst x
      simp [hi, Ne.symm hi]
    · simp [hx, hs, Ne.symm hx, Ne.symm hs]




end KLInvariance.Dihedral

namespace KLInvariance.Dihedral

noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

open Hecke (Space basis)
open Polynomial
variable {W : Type*} [Group W] {M : CoxeterMatrix Bool}
variable {C : Type*} [CommRing C]






end KLInvariance.Dihedral

end

section

namespace KLInvariance
open Polynomial
universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}

/-- The exact square-parameter normalization, proved from the two genuine
Hecke recurrences. Integer exponents let the formula include incomparable
pairs without silently changing the R-polynomial definition. -/
theorem rPolynomial_normalization {C : Type*} [Field C]
    (cs : CoxeterSystem M W) (v : C) (hv : v ≠ 0) (x y : W) :
    eval₂ (Int.castRingHom C) (v^2) (rPolynomial cs x y) =
      v ^ ((cs.length y : ℤ) - cs.length x) *
        eval₂ (Int.castRingHom C) (v-v⁻¹) (Hecke.rTilde cs x y) := by
  rw [rPolynomial_eq_constructed]
  suffices ∀ n : ℕ, ∀ y : W, cs.length y = n → ∀ x,
    eval₂ (Int.castRingHom C) (v^2) (OrdinaryR.polynomial cs x y) =
      v ^ ((cs.length y : ℤ) - cs.length x) *
        eval₂ (Int.castRingHom C) (v-v⁻¹) (Hecke.rTilde cs x y) from
    this _ y rfl x
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hy x
    by_cases h1 : y=1
    · subst y
      by_cases hx : x=1
      · subst x; simp
      · have hn : ¬BruhatLE cs x 1 := by
          intro h
          have hl := length_le_of_bruhat cs h
          have hx0 : cs.length x=0 := by simpa using hl
          exact hx (cs.length_eq_zero_iff.mp hx0)
        rw [OrdinaryR.polynomial_zero cs _ _ hn,Hecke.rTilde_zero cs _ _ hn]
        simp
    · obtain ⟨i,hi⟩ := cs.exists_leftDescent_of_ne_one h1
      have hlt : cs.length (cs.simple i*y)<n := hy ▸ hi
      have hylen : cs.length (cs.simple i*y)+1=cs.length y := by
        have := cs.length_simple_mul y i; omega
      rw [OrdinaryR.polynomial_recursion cs x y i hi,Hecke.rTilde_recursion cs x y i hi]
      by_cases hx : cs.length (cs.simple i*x)<cs.length x
      · rw [ite_eq_left hx,ite_eq_left hx,ih _ hlt _ rfl (cs.simple i*x)]
        congr 2
        have := cs.length_simple_mul x i
        omega
      · rw [ite_eq_right hx,ite_eq_right hx]
        simp only [eval₂_add,eval₂_mul,eval₂_sub,eval₂_X,eval₂_one]
        rw [ih _ hlt _ rfl x,ih _ hlt _ rfl (cs.simple i*x)]
        have hxlen : cs.length (cs.simple i*x)=cs.length x+1 := by
          have := cs.length_simple_mul x i; omega
        have h1 : (cs.length (cs.simple i*y) : ℤ)-cs.length x =
            ((cs.length y : ℤ)-cs.length x)-1 := by omega
        have h2 : (cs.length (cs.simple i*y) : ℤ)-cs.length (cs.simple i*x) =
            ((cs.length y : ℤ)-cs.length x)-2 := by omega
        rw [h1,h2,zpow_sub₀ hv ((cs.length y : ℤ)-cs.length x) 1,
          zpow_sub₀ hv ((cs.length y : ℤ)-cs.length x) 2]
        simp only [zpow_ofNat]
        field_simp [hv]
        ; ring





end KLInvariance


end

end OAI
