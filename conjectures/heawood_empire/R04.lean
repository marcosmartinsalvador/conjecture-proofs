import conjectures.heawood_empire.R04_1
import conjectures.heawood_empire.R04_2
import conjectures.heawood_empire.R04_3
import conjectures.heawood_empire.R04_4

/-! # All sizes `n = 12 t + 4` -/

namespace HeawoodEmpire

theorem small4 (t m : ℕ) (ht : t < 9) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 4) := by
  interval_cases t
  · omega
  · interval_cases m
    · exact gn16_2
  · interval_cases m
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gn28_4
  · interval_cases m
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gn40_6
  · interval_cases m
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gn52_8
  · interval_cases m
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gn64_10
  · interval_cases m
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gn76_12
  · interval_cases m
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gn88_14
  · interval_cases m
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gt4_2 (by decide)
    · exact gt4_3 (by decide)
    · exact gn100_16

theorem class4 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 4) := by
  by_cases ht : t < 9
  · exact small4 t m ht h2 h
  by_cases c0 : Cov 18 (-17) t m
  · exact gt4_1 c0
  by_cases c1 : Cov 2 (-3) t m
  · exact gt4_2 c1
  by_cases c2 : Cov 1 (-1) t m
  · exact gt4_3 c2
  unfold Cov at *
  omega

end HeawoodEmpire
