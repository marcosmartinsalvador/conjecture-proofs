import conjectures.heawood_empire.Bound
import conjectures.heawood_empire.R01
import conjectures.heawood_empire.R02
import conjectures.heawood_empire.R03
import conjectures.heawood_empire.R04
import conjectures.heawood_empire.R05
import conjectures.heawood_empire.R06
import conjectures.heawood_empire.R07
import conjectures.heawood_empire.R08
import conjectures.heawood_empire.R09
import conjectures.heawood_empire.R10
import conjectures.heawood_empire.R11
import conjectures.heawood_empire.R12

/-! # The one-sided surfaces -/

namespace HeawoodEmpire

/-- For `6 m < n` there is a one-sided map as small as the bound allows. -/
theorem best (m n : ℕ) (h2 : 2 ≤ m) (h : 6 * m < n) : Best m n := by
  obtain ⟨t, r, ⟨h3, h4⟩, rfl⟩ : ∃ t r, (1 ≤ r ∧ r ≤ 12) ∧ n = 12 * t + r :=
    ⟨(n - 1) / 12, (n - 1) % 12 + 1, by omega, by omega⟩
  interval_cases r
  · exact class1 t m h2 (by omega)
  · exact class2 t m h2 (by omega)
  · exact class3 t m h2 (by omega)
  · exact class4 t m h2 (by omega)
  · exact class5 t m h2 (by omega)
  · exact class6 t m h2 (by omega)
  · exact class7 t m h2 (by omega)
  · exact class8 t m h2 (by omega)
  · exact class9 t m h2 (by omega)
  · exact class10 t m h2 (by omega)
  · exact class11 t m h2 (by omega)
  · exact class12 t m h2 (by omega)

/-- Heawood's number is reached on every one-sided surface, given the maps with `n = 6 m` on the
sphere or on the projective plane. -/
theorem oneSided (h0 : ∀ m : ℕ, 2 ≤ m → ∃ two, Possible two 2 m (6 * m)) : OneSidedClaim :=
  oneSided_of_best h0 best

end HeawoodEmpire
