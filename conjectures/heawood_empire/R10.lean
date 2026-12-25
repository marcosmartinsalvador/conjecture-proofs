import conjectures.heawood_empire.R10_1
import conjectures.heawood_empire.R10_2
import conjectures.heawood_empire.R10_3

/-! # All sizes `n = 12 t + 10` -/

namespace HeawoodEmpire

theorem small10 (t m : ℕ) (ht : t < 4) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 10) := by
  interval_cases t
  · omega
  · interval_cases m
    · exact gn22_2
    · exact gn22_3
  · interval_cases m
    · exact gn34_2
    · exact gn34_3
    · exact gn34_4
    · exact gn34_5
  · interval_cases m
    · exact gt10_2 (by decide)
    · exact gt10_4 (by decide)
    · exact gt10_5 (by decide)
    · exact gt10_6 (by decide)
    · exact gt10_1 (by decide)
    · exact gt10_3 (by decide)

theorem class10 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 10) := by
  by_cases ht : t < 4
  · exact small10 t m ht h2 h
  by_cases c0 : Cov 6 (-5) t m
  · exact gt10_1 c0
  by_cases c1 : Cov 2 (-5) t m
  · exact gt10_2 c1
  by_cases c2 : Cov 7 (-5) t m
  · exact gt10_3 c2
  by_cases c3 : Cov 3 (-5) t m
  · exact gt10_4 c3
  unfold Cov at *
  omega

end HeawoodEmpire
