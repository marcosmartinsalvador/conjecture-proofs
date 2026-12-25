import conjectures.heawood_empire.OneSided
import conjectures.heawood_empire.Sphere

/-! # Heawood's number is reached on every one-sided surface -/

namespace HeawoodEmpire

theorem oneSidedClaim : OneSidedClaim := oneSided fun m h => ⟨true, sphere m h⟩

end HeawoodEmpire
