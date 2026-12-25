import conjectures.heawood_empire.S1
import conjectures.heawood_empire.S2
import conjectures.heawood_empire.S3
import conjectures.heawood_empire.S4
import conjectures.heawood_empire.S5
import conjectures.heawood_empire.S6

/-! # Every number of pieces on the sphere (first done by Jackson and Ringel) -/

namespace HeawoodEmpire

/-- On the sphere `6 m` empires of `m` countries can all border one another, for every `m` from 2 on. -/
theorem sphere (m : ℕ) (h : 2 ≤ m) : Possible true 2 m (6 * m) := by
  by_cases h1 : m ≤ 20
  · interval_cases m
    · exact sphere_2
    · exact sphere_3
    · exact sphere_4
    · exact sphere_5
    · exact sphere_6
    · exact sphere_7
    · exact sphere_8
    · exact sphere_9
    · exact sphere_10
    · exact sphere_11
    · exact sphere_12
    · exact sphere_13
    · exact sphere_14
    · exact sphere_15
    · exact sphere_16
    · exact sphere_17
    · exact sphere_18
    · exact sphere_19
    · exact sphere_20
  · rcases Nat.mod_two_eq_zero_or_one m with e | e
    · exact sphere_even (by omega) e
    · exact sphere_odd (by omega) e

end HeawoodEmpire
