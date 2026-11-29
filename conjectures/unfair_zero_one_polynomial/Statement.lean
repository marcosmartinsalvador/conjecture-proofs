import Mathlib

/-!
# The unfair 0-1 polynomial conjecture, for factors with at most four non-binary coefficients

The conjecture (G. Letac, about 1969; MathOverflow question 339137; Ben Green,
"100 open problems", Problem 28, in its probabilistic form):

  Let `P(x), Q(x)` be two monic real polynomials with non-negative coefficients.
  If `R(x) = P(x) Q(x)` is a 0,1 polynomial (all coefficients are 0 or 1),
  then `P(x)` and `Q(x)` are also 0,1 polynomials.

The conjecture is open. `Claim` below is a partial theorem, not the conjecture: it is
the conjecture with one extra hypothesis, namely that `P` and `Q` together have at most
four coefficients that are neither 0 nor 1.

The first six hypotheses and the conclusion are written exactly as in the statement
`mathoverflow_339137` of `google-deepmind/formal-conjectures`
(`FormalConjectures/Mathoverflow/339137.lean`, where `IsZeroOne P` is `P.coeffs ⊆ {1}`).
`P.coeffs` is the finite set of the nonzero coefficients of `P`, so `P.coeffs ⊆ {1}`
says that every coefficient of `P` is 0 or 1.

The extra hypothesis counts positions: `P.support` is the set of indices `i` with
`P.coeff i ≠ 0`, so `P.support.filter (fun i => P.coeff i ≠ 1)` is the set of indices
whose coefficient is neither 0 nor 1.
-/

/-- The unfair 0-1 polynomial conjecture under the extra hypothesis that the two factors
have, together, at most four coefficients different from 0 and 1. -/
def Claim : Prop :=
  ∀ P Q R : Polynomial ℝ, P.Monic → Q.Monic →
    (∀ c ∈ P.coeffs, 0 ≤ c) → (∀ c ∈ Q.coeffs, 0 ≤ c) →
    R = P * Q → R.coeffs ⊆ {1} →
    (P.support.filter (fun i => P.coeff i ≠ 1)).card +
        (Q.support.filter (fun i => Q.coeff i ≠ 1)).card ≤ 4 →
    P.coeffs ⊆ {1} ∧ Q.coeffs ⊆ {1}
