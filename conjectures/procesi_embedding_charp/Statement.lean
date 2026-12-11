import Mathlib

/-!
# Procesi's embedding problem in characteristic 2, degree 3: a counterexample

Source: C. Procesi, "The embedding problem", Serdica Math. J. 51 (2025) 253-282, Definition 2.1
and question (2); MathOverflow question 501219 (5 October 2025). The definitions are recalled
in `source.md` and `PROOF.md` of this folder.

Procesi's definition. An algebra `R` over a commutative ring `A` with an `n`-norm `N : R → A`
(a multiplicative polynomial law, homogeneous of degree `n`) is an `n`-Cayley-Hamilton algebra
if, for every commutative `A`-algebra `B`, each `a` in `B ⊗_A R` satisfies its characteristic
polynomial `χ_a(t) := N(t - a)`. The embedding problem asks whether every such `R` has an
injective homomorphism into `n × n` matrices over a commutative ring that carries `N` to the
determinant.

The example of this file (notation of `PROOF.md`, Theorem A):

* `A = F_2[θ]/(θ²)`, written `DualNumber (ZMod 2)`, with `θ = ε`;
* `R' = A/(θ) × A`, an `A`-algebra through `a ↦ (a mod θ, a)`;
* the norm `N'(x mod θ, b) = x² b`, of degree 3.

Base change. For a commutative `A`-algebra `B`, the algebra `B ⊗_A R'` is `B/θB × B` (the
tensor product commutes with finite products and with quotients). This file writes the base
change in that form, as `RB B`. The norm over `B` is then the map `(x mod θ, b) ↦ x² b`.

`Claim` says: there is a family of maps `N B : RB B → B`, one for every commutative
`A`-algebra `B`, which
1. is given by the formula above;
2. is multiplicative and unital;
3. is homogeneous of degree 3;
4. commutes with homomorphisms of `A`-algebras (so it is a polynomial law);
5. satisfies the Cayley-Hamilton condition: every element of `RB B` is a root of its
   characteristic polynomial `N(t - a)`, computed over `B[t]`;
and such that
6. the structure map `A → R'` is injective (the scalars sit inside `R'`), and `(0, θ)` is
   not zero;
7. for every commutative ring `B` and every ring homomorphism `ρ` from `R'` to `3 × 3`
   matrices over `B` that carries the norm to the determinant, in the weak sense
   `det (ρ r) · 1 = ρ (N' r)` for the elements `r` of `R'` itself, `ρ` kills `(0, θ)`.
   So no such `ρ` is injective.
-/

namespace ProcesiEmbedding

open Polynomial

/-- The base ring `A = F_2[θ]/(θ²)`. -/
abbrev A : Type := DualNumber (ZMod 2)

/-- The element `θ` of `A`. -/
def θ : A := DualNumber.eps

/-- `B ⊗_A R'`, written out: `B/θB × B`, for a commutative `A`-algebra `B`. -/
abbrev RB (B : Type) [CommRing B] [Algebra A B] : Type :=
  (B ⧸ Ideal.span {algebraMap A B θ}) × B

/-- The structure map `B → B ⊗_A R'`, `b ↦ (b mod θ, b)`. -/
def scalars (B : Type) [CommRing B] [Algebra A B] : B →+* RB B :=
  (Ideal.Quotient.mk (Ideal.span {algebraMap A B θ})).prod (RingHom.id B)

/-- The element `(x mod θ, b)` of `B ⊗_A R'`. -/
def pt (B : Type) [CommRing B] [Algebra A B] (x b : B) : RB B :=
  (Ideal.Quotient.mk (Ideal.span {algebraMap A B θ}) x, b)

/-- The type of a family of maps `B ⊗_A R' → B`, one for each commutative `A`-algebra `B`. -/
abbrev NormFamily : Type 1 :=
  (B : Type) → [CommRing B] → [Algebra A B] → RB B → B

/-- 1. The family is the norm of the example: `N(x mod θ, b) = x² b`. -/
def IsTheNorm (N : NormFamily) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra A B] (x b : B), N B (pt B x b) = x ^ 2 * b

/-- 2. Multiplicative and unital. -/
def IsMultiplicative (N : NormFamily) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra A B],
    N B 1 = 1 ∧ ∀ r s : RB B, N B (r * s) = N B r * N B s

/-- 3. Homogeneous of degree 3. -/
def IsHomogeneousOfDegreeThree (N : NormFamily) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra A B] (c : B) (r : RB B),
    N B (scalars B c * r) = c ^ 3 * N B r

/-- 4. Compatible with every homomorphism of commutative `A`-algebras. -/
def IsNatural (N : NormFamily) : Prop :=
  ∀ (B B' : Type) [CommRing B] [Algebra A B] [CommRing B'] [Algebra A B']
    (f : B →ₐ[A] B') (x b : B), N B' (pt B' (f x) (f b)) = f (N B (pt B x b))

/-- 5. The Cayley-Hamilton condition. For `a = (x mod θ, b)` in `B ⊗_A R'`, the characteristic
polynomial is `χ_a(t) = N(t - a)`, the norm over `B[t]` of `(t - x mod θ, t - b)`; the
condition is `χ_a(a) = 0`. -/
def IsCayleyHamilton (N : NormFamily) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra A B] (x b : B),
    Polynomial.aeval (pt B x b) (N B[X] (pt B[X] (X - C x) (X - C b))) = 0

/-- 7. Every norm-compatible homomorphism of `R' = RB A` to `3 × 3` matrices over a commutative
ring kills `(0, θ) = scalars A θ`. Compatibility is asked only for the elements of `R'`:
`det (ρ r) · 1 = ρ (N' r)`, where `N' r` in `A` is read in `R'` through the structure map. -/
def NoEmbedding (N : NormFamily) : Prop :=
  ∀ (B : Type) [CommRing B] (ρ : RB A →+* Matrix (Fin 3) (Fin 3) B),
    (∀ r : RB A, Matrix.scalar (Fin 3) (ρ r).det = ρ (scalars A (N A r))) →
      ρ (scalars A θ) = 0 ∧ ¬ Function.Injective ρ

/-- The claim: `R' = A/(θ) × A` with the norm `x² b` is a 3-Cayley-Hamilton algebra over
`A = F_2[θ]/(θ²)` that contains `A` and has no norm-compatible embedding into `3 × 3`
matrices over any commutative ring. -/
def Claim : Prop :=
  ∃ N : NormFamily,
    IsTheNorm N ∧ IsMultiplicative N ∧ IsHomogeneousOfDegreeThree N ∧ IsNatural N ∧
    IsCayleyHamilton N ∧
    Function.Injective (scalars A) ∧ scalars A θ ≠ 0 ∧
    NoEmbedding N

end ProcesiEmbedding

/-!
# Second part: the same example for every prime `p`, in every degree `p*k + 1`

The first part above is the case `p = 2`, `k = 1` of this one; it is kept because it is the
easiest to read against the source (`PROOF.md`, Theorem A and the examples after it).

For a prime `p` and `k ≥ 1` put `A = F_p[θ]/(θ²)` and `R = A/(θ) × A`, an `A`-algebra of
dimension 3 over `F_p`, with the norm `N(x mod θ, b) = x^(p*k) * b`, of degree `p*k + 1`.
For a commutative `A`-algebra `B` the base change `B ⊗_A R` is `B/(θB) × B`; the file writes
it in that form (`RB p B`), so that no tensor products are needed.

`Claim` says: for every prime `p` and every `k ≥ 1` this is a Cayley–Hamilton algebra of
degree `p*k + 1` over `A` in the sense of Definition 2.1, `A` is contained in `R`, and no ring
homomorphism from `R` to `(p*k+1) × (p*k+1)` matrices over any commutative ring that is
compatible with the norm is injective: each one kills the scalar `θ`.
-/

namespace ProcesiEmbeddingFamily

open Polynomial

/-- The base ring `A = F_p[θ]/(θ²)`. -/
abbrev A (p : ℕ) : Type := DualNumber (ZMod p)

/-- The element `θ` of `A`; its square is zero. -/
def θ (p : ℕ) : A p := DualNumber.eps

/-- The base change `B ⊗_A R` of `R = A/(θ) × A` to a commutative `A`-algebra `B`,
written as `B/(θB) × B`. For `B = A` this is `R` itself. -/
abbrev RB (p : ℕ) (B : Type) [CommRing B] [Algebra (A p) B] : Type :=
  (B ⧸ Ideal.span {algebraMap (A p) B (θ p)}) × B

/-- The structure map `B → B ⊗_A R`, `c ↦ (c mod θ, c)`. -/
def scalars (p : ℕ) (B : Type) [CommRing B] [Algebra (A p) B] : B →+* RB p B :=
  (Ideal.Quotient.mk (Ideal.span {algebraMap (A p) B (θ p)})).prod (RingHom.id B)

/-- The element `(x mod θ, b)` of `B ⊗_A R`. Every element has this form. -/
def pt (p : ℕ) (B : Type) [CommRing B] [Algebra (A p) B] (x b : B) : RB p B :=
  (Ideal.Quotient.mk (Ideal.span {algebraMap (A p) B (θ p)}) x, b)

/-- A family of maps `B ⊗_A R → B`, one for each commutative `A`-algebra `B`. -/
abbrev NormFamily (p : ℕ) : Type 1 :=
  (B : Type) → [CommRing B] → [Algebra (A p) B] → RB p B → B

/-- The family is the norm `N(x mod θ, b) = x^n * b`. -/
def IsTheNorm (p n : ℕ) (N : NormFamily p) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra (A p) B] (x b : B), N B (pt p B x b) = x ^ n * b

/-- Multiplicative, over every `B`. -/
def IsMultiplicative (p : ℕ) (N : NormFamily p) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra (A p) B],
    N B 1 = 1 ∧ ∀ r s : RB p B, N B (r * s) = N B r * N B s

/-- Homogeneous of degree `d`, over every `B`. -/
def IsHomogeneousOfDegree (p d : ℕ) (N : NormFamily p) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra (A p) B] (c : B) (r : RB p B),
    N B (scalars p B c * r) = c ^ d * N B r

/-- Natural in `B` (a polynomial law): it commutes with every map `B → B'` of `A`-algebras. -/
def IsNatural (p : ℕ) (N : NormFamily p) : Prop :=
  ∀ (B B' : Type) [CommRing B] [Algebra (A p) B] [CommRing B'] [Algebra (A p) B']
    (f : B →ₐ[A p] B') (x b : B), N B' (pt p B' (f x) (f b)) = f (N B (pt p B x b))

/-- Definition 2.1: over every `B`, every element `a` of `B ⊗_A R` is a root of its
characteristic polynomial `χ_a(t) = N(t - a)`. -/
def IsCayleyHamilton (p : ℕ) (N : NormFamily p) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra (A p) B] (x b : B),
    Polynomial.aeval (pt p B x b) (N B[X] (pt p B[X] (X - C x) (X - C b))) = 0

/-- No embedding into `d × d` matrices: every ring homomorphism `ρ` from `R` to `d × d`
matrices over a commutative ring `B` with `det (ρ r) = N r` for all `r` (the right-hand side
read in `M_d(B)` through `ρ`) sends the scalar `θ` to zero, so it is not injective. -/
def NoEmbedding (p d : ℕ) (N : NormFamily p) : Prop :=
  ∀ (B : Type) [CommRing B] (ρ : RB p (A p) →+* Matrix (Fin d) (Fin d) B),
    (∀ r : RB p (A p),
        Matrix.scalar (Fin d) (ρ r).det = ρ (scalars p (A p) (N (A p) r))) →
      ρ (scalars p (A p) (θ p)) = 0 ∧ ¬ Function.Injective ρ

/-- For every prime `p` and every `k ≥ 1`: `R = A/(θ) × A` with the norm `x^(p*k) * b` is a
Cayley–Hamilton algebra of degree `p*k + 1` over `A = F_p[θ]/(θ²)` that contains `A` and has
no norm-compatible embedding into `(p*k+1) × (p*k+1)` matrices over a commutative ring. -/
def Claim : Prop :=
  ∀ p k : ℕ, p.Prime → 0 < k →
    ∃ N : NormFamily p,
      IsTheNorm p (p * k) N ∧ IsMultiplicative p N ∧
      IsHomogeneousOfDegree p (p * k + 1) N ∧ IsNatural p N ∧ IsCayleyHamilton p N ∧
      Function.Injective (scalars p (A p)) ∧ scalars p (A p) (θ p) ≠ 0 ∧
      NoEmbedding p (p * k + 1) N

end ProcesiEmbeddingFamily

/-! ## Part 3: the trace of the central element of the group `2_+^{1+4}`

Used for the form of the problem over `ℤ` (PROOF.md, section 6): in every 2-dimensional
representation of the extraspecial group of order 32 over every commutative ring, the central
involution has trace `2`. In J. Luo, arXiv:2310.16953, this is a Gröbner basis computation. -/

namespace LuoGroupTrace

/-- Matrices `a b c d` over a commutative ring `B` satisfy the defining relations of the
extraspecial group `2_+^{1+4}` of order 32 (the presentation in J. Luo, arXiv:2310.16953):
`a^4 = b^2 = d^2 = 1`, `c^2 = a^2`, `b a b = a⁻¹` (written `b a b a = 1`), `a c = c a`,
`a d = d a`, `b c = c b`, `b d = d b`, `d c d = a^2 c`. -/
def Relations {B : Type} [CommRing B] (a b c d : Matrix (Fin 2) (Fin 2) B) : Prop :=
  a ^ 4 = 1 ∧ b ^ 2 = 1 ∧ d ^ 2 = 1 ∧ c ^ 2 = a ^ 2 ∧ b * a * b * a = 1 ∧
  a * c = c * a ∧ a * d = d * a ∧ b * c = c * b ∧ b * d = d * b ∧ d * c * d = a ^ 2 * c

/-- In every 2-dimensional representation of that group over every commutative ring, the
central element `z = a^2` satisfies `2 (z - 1) = 0` and has trace `2`. -/
def Claim : Prop :=
  ∀ (B : Type) [CommRing B] (a b c d : Matrix (Fin 2) (Fin 2) B), Relations a b c d →
    (2 : B) • (a ^ 2 - 1) = 0 ∧ (a ^ 2).trace = 2

end LuoGroupTrace

/-- The claim checked by `tools/check_lean.sh` (it looks for `Claim` at the top level):
the example for `p = 2` in `3 × 3` matrices, the family for every prime `p` and `k ≥ 1`, and
the trace statement for the group `2_+^{1+4}`. -/
def Claim : Prop :=
  ProcesiEmbedding.Claim ∧ ProcesiEmbeddingFamily.Claim ∧ LuoGroupTrace.Claim
