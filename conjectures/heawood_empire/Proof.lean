import conjectures.heawood_empire.TwoSidedAll
import conjectures.heawood_empire.OneSidedAll

/-- Heawood's empire problem (1890) on every closed surface, for empires of two countries or more. -/
theorem result : Claim := ⟨HeawoodEmpire.twoSidedClaim, HeawoodEmpire.oneSidedClaim⟩
