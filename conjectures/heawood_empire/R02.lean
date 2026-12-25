import conjectures.heawood_empire.R02_1
import conjectures.heawood_empire.R02_2
import conjectures.heawood_empire.R02_3
import conjectures.heawood_empire.R02_4
import conjectures.heawood_empire.R02_5
import conjectures.heawood_empire.R02_6
import conjectures.heawood_empire.R02_7
import conjectures.heawood_empire.R02_8
import conjectures.heawood_empire.R02_9

/-! # All sizes `n = 12 t + 2` -/

namespace HeawoodEmpire

theorem small2 (t m : ℕ) (ht : t < 12) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 2) := by
  interval_cases t
  · omega
  · interval_cases m
    · exact gn14_2
  · interval_cases m
    · exact gn26_2
    · exact gn26_3
    · exact gn26_4
  · interval_cases m
    · exact gn38_2
    · exact gn38_3
    · exact gn38_4
    · exact gn38_5
    · exact gn38_6
  · interval_cases m
    · exact gn50_2
    · exact gn50_3
    · exact gt2_5 (by decide)
    · exact gn50_5
    · exact gn50_6
    · exact gn50_7
    · exact gt2_1 (by decide)
  · interval_cases m
    · exact gn62_2
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gn62_5
    · exact gt2_5 (by decide)
    · exact gt2_6 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
  · interval_cases m
    · exact gn74_2
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gt2_6 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
  · interval_cases m
    · exact gn86_2
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
  · interval_cases m
    · exact gn98_2
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
  · interval_cases m
    · exact gn110_2
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
  · interval_cases m
    · exact gt2_2 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
  · interval_cases m
    · exact gt2_2 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_2 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_5 (by decide)
    · exact gt2_4 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)
    · exact gt2_3 (by decide)
    · exact gt2_1 (by decide)

theorem class2 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 2) := by
  by_cases ht : t < 12
  · exact small2 t m ht h2 h
  by_cases c0 : Cov 8 (-7) t m
  · exact gt2_1 c0
  by_cases c1 : Cov 2 (-19) t m
  · exact gt2_2 c1
  by_cases c2 : Cov 9 (-9) t m
  · exact gt2_3 c2
  by_cases c3 : Cov 3 (-9) t m
  · exact gt2_4 c3
  unfold Cov at *
  omega

end HeawoodEmpire
