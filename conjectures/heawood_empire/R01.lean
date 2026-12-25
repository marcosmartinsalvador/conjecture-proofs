import conjectures.heawood_empire.R01_1
import conjectures.heawood_empire.R01_2

/-! # All sizes `n = 12 t + 1` -/

namespace HeawoodEmpire

theorem small1 (t m : ℕ) (ht : t < 2) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 1) := by
  interval_cases t
  · omega
  · interval_cases m
    · exact gn13_2

theorem class1 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 1) := by
  by_cases ht : t < 2
  · exact small1 t m ht h2 h
  by_cases c0 : Cov 4 (-3) t m
  · exact gt1_1 c0
  by_cases c1 : Cov 2 (-3) t m
  · exact gt1_2 c1
  by_cases c2 : Cov 3 (-3) t m
  · exact gt1_3 c2
  unfold Cov at *
  omega

end HeawoodEmpire
