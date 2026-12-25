import conjectures.heawood_empire.R05_1
import conjectures.heawood_empire.R05_2
import conjectures.heawood_empire.R05_3
import conjectures.heawood_empire.R05_4
import conjectures.heawood_empire.R05_5
import conjectures.heawood_empire.R05_6
import conjectures.heawood_empire.R05_7
import conjectures.heawood_empire.R05_8
import conjectures.heawood_empire.R05_9
import conjectures.heawood_empire.R05_10
import conjectures.heawood_empire.R05_11
import conjectures.heawood_empire.R05_12

/-! # All sizes `n = 12 t + 5` -/

namespace HeawoodEmpire

theorem small5 (t m : ℕ) (ht : t < 10) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 5) := by
  interval_cases t
  · omega
  · interval_cases m
    · exact gn17_2
  · interval_cases m
    · exact gn29_2
    · exact gn29_3
    · exact gn29_4
  · interval_cases m
    · exact gn41_2
    · exact gn41_3
    · exact gn41_4
    · exact gn41_5
    · exact gn41_6
  · interval_cases m
    · exact gn53_2
    · exact gn53_3
    · exact gn53_4
    · exact gn53_5
    · exact gn53_6
    · exact gn53_7
    · exact gn53_8
  · interval_cases m
    · exact gn65_2
    · exact gn65_3
    · exact gn65_4
    · exact gn65_5
    · exact gn65_6
    · exact gn65_7
    · exact gn65_8
    · exact gn65_9
    · exact gn65_10
  · interval_cases m
    · exact gt5_2 (by decide)
    · exact gt5_4 (by decide)
    · exact gt5_7 (by decide)
    · exact gt5_9 (by decide)
    · exact gt5_10 (by decide)
    · exact gt5_6 (by decide)
    · exact gt5_5 (by decide)
    · exact gt5_8 (by decide)
    · exact gt5_11 (by decide)
    · exact gt5_3 (by decide)
    · exact gt5_1 (by decide)
  · interval_cases m
    · exact gt5_2 (by decide)
    · exact gt5_4 (by decide)
    · exact gt5_2 (by decide)
    · exact gt5_4 (by decide)
    · exact gt5_7 (by decide)
    · exact gt5_6 (by decide)
    · exact gt5_5 (by decide)
    · exact gt5_6 (by decide)
    · exact gt5_5 (by decide)
    · exact gt5_3 (by decide)
    · exact gt5_1 (by decide)
    · exact gt5_3 (by decide)
    · exact gt5_1 (by decide)
  · interval_cases m
    · exact gt5_2 (by decide)
    · exact gt5_4 (by decide)
    · exact gt5_2 (by decide)
    · exact gt5_4 (by decide)
    · exact gt5_2 (by decide)
    · exact gt5_4 (by decide)
    · exact gt5_5 (by decide)
    · exact gt5_6 (by decide)
    · exact gt5_5 (by decide)
    · exact gt5_3 (by decide)
    · exact gt5_1 (by decide)
    · exact gt5_3 (by decide)
    · exact gt5_1 (by decide)
    · exact gt5_3 (by decide)
    · exact gt5_1 (by decide)
  · interval_cases m
    · exact gt5_2 (by decide)
    · exact gt5_4 (by decide)
    · exact gt5_2 (by decide)
    · exact gt5_4 (by decide)
    · exact gt5_2 (by decide)
    · exact gt5_4 (by decide)
    · exact gt5_2 (by decide)
    · exact gt5_4 (by decide)
    · exact gt5_5 (by decide)
    · exact gt5_3 (by decide)
    · exact gt5_1 (by decide)
    · exact gt5_3 (by decide)
    · exact gt5_1 (by decide)
    · exact gt5_3 (by decide)
    · exact gt5_1 (by decide)
    · exact gt5_3 (by decide)
    · exact gt5_1 (by decide)

theorem class5 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 5) := by
  by_cases ht : t < 10
  · exact small5 t m ht h2 h
  by_cases c0 : Cov 11 (-10) t m
  · exact gt5_1 c0
  by_cases c1 : Cov 2 (-11) t m
  · exact gt5_2 c1
  by_cases c2 : Cov 11 (-11) t m
  · exact gt5_3 c2
  by_cases c3 : Cov 3 (-11) t m
  · exact gt5_4 c3
  unfold Cov at *
  omega

end HeawoodEmpire
