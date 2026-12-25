import conjectures.heawood_empire.R09_1
import conjectures.heawood_empire.R09_2
import conjectures.heawood_empire.R09_3

/-! # All sizes `n = 12 t + 9` -/

namespace HeawoodEmpire

theorem small9 (t m : ℕ) (ht : t < 5) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 9) := by
  interval_cases t
  · omega
  · interval_cases m
    · exact gn21_2
    · exact gn21_3
  · interval_cases m
    · exact gn33_2
    · exact gn33_3
    · exact gn33_4
    · exact gn33_5
  · interval_cases m
    · exact gt9_2 (by decide)
    · exact gt9_4 (by decide)
    · exact gt9_6 (by decide)
    · exact gt9_5 (by decide)
    · exact gt9_1 (by decide)
    · exact gn45_7
  · interval_cases m
    · exact gt9_2 (by decide)
    · exact gt9_4 (by decide)
    · exact gt9_2 (by decide)
    · exact gt9_4 (by decide)
    · exact gt9_1 (by decide)
    · exact gt9_5 (by decide)
    · exact gt9_1 (by decide)
    · exact gt9_3 (by decide)

theorem class9 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 9) := by
  by_cases ht : t < 5
  · exact small9 t m ht h2 h
  by_cases c0 : Cov 6 (-5) t m
  · exact gt9_1 c0
  by_cases c1 : Cov 2 (-5) t m
  · exact gt9_2 c1
  by_cases c2 : Cov 9 (-7) t m
  · exact gt9_3 c2
  by_cases c3 : Cov 3 (-5) t m
  · exact gt9_4 c3
  unfold Cov at *
  omega

end HeawoodEmpire
