import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Field

/-! A finite set `A` of sequences of yes/no answers `X x 0, X x 1, ...`, revealed one after the other. -/

namespace UCL
open Finset Real

variable {ι : Type} [DecidableEq ι]

/-- members of `A` whose first `i` answers are those of `x` -/
def cell (A : Finset ι) (X : ι → ℕ → Bool) (i : ℕ) (x : ι) : Finset ι :=
  A.filter fun y => ∀ j < i, X y j = X x j

/-- share of the answer `true` to question `i` in the cell of `x` -/
noncomputable def u (A : Finset ι) (X : ι → ℕ → Bool) (i : ℕ) (x : ι) : ℝ :=
  (((cell A X i x).filter fun y => X y i = true).card : ℝ) / (cell A X i x).card

/-- average over `A` of the root of the share of the rarer answer to question `i` -/
noncomputable def c (A : Finset ι) (X : ι → ℕ → Bool) (i : ℕ) : ℝ :=
  (∑ x ∈ A, √(min (u A X i x) (1 - u A X i x))) / A.card

end UCL
