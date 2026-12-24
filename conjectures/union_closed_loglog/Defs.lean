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

/-- that share when it is at most one half, else 0 -/
noncomputable def w (A : Finset ι) (X : ι → ℕ → Bool) (i : ℕ) (x : ι) : ℝ :=
  if u A X i x ≤ 1 / 2 then u A X i x else 0

/-- average over `A` of the root of `w` -/
noncomputable def cw (A : Finset ι) (X : ι → ℕ → Bool) (i : ℕ) : ℝ :=
  (∑ x ∈ A, √(w A X i x)) / A.card

end UCL
