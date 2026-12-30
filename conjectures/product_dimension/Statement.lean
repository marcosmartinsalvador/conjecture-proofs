import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice.Nat

/-!
# The dimension of a product of two orders can be almost as small as possible

**Background.** The dimension `dim P` of a finite partial order is the least positive number of
linear orders whose intersection is `P` (Dushnik and Miller 1941). Always
`max (dim P) (dim Q) ≤ dim (P × Q) ≤ dim P + dim Q`. D. Kelly and W. T. Trotter conjectured in 1982
that `dim (P × Q) ≥ dim P + dim Q - 2`. This was disproved by Z. Dong and K. Wang
(arXiv:2609.31441, 25 September 2026), who found `P` with `dim (P × P)` about `1.774 * dim P`, and
who ask how large the gap between `dim P + dim Q` and `dim (P × Q)` can be.

**What is stated here** is that the trivial lower bound cannot be improved by any constant factor:
there are orders `P`, `Q` of arbitrarily large dimension whose product has dimension at most
`(1 + ε) * min (dim P) (dim Q)`.
-/

namespace ProductDimension

/-- `Realizes d P`: the order `P` is the intersection of `d` linear orders. -/
def Realizes (d : ℕ) (P : Type) [PartialOrder P] : Prop :=
  ∃ L : Fin d → LinearOrder P, ∀ x y : P, x ≤ y ↔ ∀ i, (L i).le x y

/-- The (Dushnik-Miller) dimension of a finite partial order: the least positive number of
linear orders whose intersection it is. -/
noncomputable def dimension (P : Type) [PartialOrder P] : ℕ :=
  sInf {d | 0 < d ∧ Realizes d P}

end ProductDimension

open ProductDimension in
/-- For every `ε > 0` there are finite orders `P` and `Q`, both of dimension as large as wanted,
with `dim (P × Q) ≤ (1 + ε) * min (dim P) (dim Q)`. The order on `P × Q` is the product order. -/
def Claim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℕ,
    ∃ (P Q : Type) (_ : Fintype P) (_ : Fintype Q) (_ : PartialOrder P) (_ : PartialOrder Q),
      K ≤ dimension P ∧ K ≤ dimension Q ∧
        (dimension (P × Q) : ℝ) ≤ (1 + ε) * (min (dimension P) (dimension Q) : ℕ)
