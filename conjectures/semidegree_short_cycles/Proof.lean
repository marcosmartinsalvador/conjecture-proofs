import conjectures.semidegree_short_cycles.Cycle
import conjectures.semidegree_short_cycles.Checks

/-! The two parts of the claim. `Checks.lean` shows that the bound `4 r` is best possible. -/

theorem result : Claim := ⟨KN.semidegreeQuarter, KN.neighbourhoods⟩
