import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The smallest normality measure of a binary sequence of length `N`

Mauduit and Sárközy (1997) measure how far a binary sequence `E = (e₁, …, e_N)` is from looking
normal by comparing, for every word `X` of length `k ≤ log₂ N` and every `M` with
`1 ≤ M ≤ N + 1 - k`, the number `T(E, M, X)` of the places `0 ≤ n < M` with
`(e_{n+1}, …, e_{n+k}) = X` with the expected number `M / 2^k`. The largest difference is the
normality measure of `E`.

Alon, Kohayakawa, Mauduit, Moreira and Rödl (2006) asked how small it can be. They proved
`(1/2 + o(1)) log₂ N` from below; Aistleitner (arXiv:1302.1919) proved `c (log N)²` from above.
The claim: the smallest value has order `log N`.
-/

namespace NormalityMeasure

/-- `T(E, M, X)`: the number of places `0 ≤ n < M` where the word `X` starts in `E`. -/
def T (E : List Bool) (M : ℕ) (X : List Bool) : ℕ :=
  ((Finset.range M).filter fun n => X <+: E.drop n).card

/-- The differences whose largest value is the normality measure (`2 ^ k ≤ N` says `k ≤ log₂ N`). -/
def differences (E : List Bool) : Set ℝ :=
  {d | ∃ (k M : ℕ) (X : List Bool), 1 ≤ k ∧ 2 ^ k ≤ E.length ∧ X.length = k ∧ 1 ≤ M ∧
    M + k ≤ E.length + 1 ∧ d = |(T E M X : ℝ) - M / 2 ^ k|}

/-- The normality measure of a finite binary sequence. -/
noncomputable def normalityMeasure (E : List Bool) : ℝ := sSup (differences E)

end NormalityMeasure

open NormalityMeasure in
/-- The smallest normality measure of the binary sequences of length `N` has order `log N`. -/
def Claim : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (∀ E : List Bool, E.length = N → c * Real.log N ≤ normalityMeasure E) ∧
    ∃ E : List Bool, E.length = N ∧ normalityMeasure E ≤ C * Real.log N
