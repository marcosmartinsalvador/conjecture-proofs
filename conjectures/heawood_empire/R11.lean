import conjectures.heawood_empire.R11_1
import conjectures.heawood_empire.R11_2
import conjectures.heawood_empire.R11_3
import conjectures.heawood_empire.R11_4
import conjectures.heawood_empire.R11_5
import conjectures.heawood_empire.R11_6
import conjectures.heawood_empire.R11_7
import conjectures.heawood_empire.R11_8
import conjectures.heawood_empire.R11_9
import conjectures.heawood_empire.R11_10
import conjectures.heawood_empire.R11_11

/-! # All sizes `n = 12 t + 11` -/

namespace HeawoodEmpire

theorem small11 (t m : ℕ) (ht : t < 9) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 11) := by
  interval_cases t
  · omega
  · interval_cases m
    · exact gn23_2
    · exact gn23_3
  · interval_cases m
    · exact gn35_2
    · exact gn35_3
    · exact gn35_4
    · exact gn35_5
  · interval_cases m
    · exact gn47_2
    · exact gn47_3
    · exact gn47_4
    · exact gn47_5
    · exact gn47_6
    · exact gn47_7
  · interval_cases m
    · exact gn59_2
    · exact gn59_3
    · exact gn59_4
    · exact gn59_5
    · exact gn59_6
    · exact gn59_7
    · exact gn59_8
    · exact gn59_9
  · interval_cases m
    · exact gn71_2
    · exact gt11_4 (by decide)
    · exact gn71_4
    · exact gn71_5
    · exact gt11_5 (by decide)
    · exact gt11_6 (by decide)
    · exact gn71_8
    · exact gt11_7 (by decide)
    · exact gt11_1 (by decide)
    · exact gt11_3 (by decide)
  · interval_cases m
    · exact gt11_2 (by decide)
    · exact gt11_4 (by decide)
    · exact gt11_8 (by decide)
    · exact gt11_4 (by decide)
    · exact gt11_5 (by decide)
    · exact gt11_6 (by decide)
    · exact gt11_5 (by decide)
    · exact gt11_6 (by decide)
    · exact gt11_1 (by decide)
    · exact gt11_3 (by decide)
    · exact gt11_1 (by decide)
    · exact gt11_3 (by decide)
  · interval_cases m
    · exact gt11_2 (by decide)
    · exact gt11_4 (by decide)
    · exact gt11_2 (by decide)
    · exact gt11_4 (by decide)
    · exact gt11_5 (by decide)
    · exact gt11_4 (by decide)
    · exact gt11_5 (by decide)
    · exact gt11_6 (by decide)
    · exact gt11_1 (by decide)
    · exact gt11_3 (by decide)
    · exact gt11_1 (by decide)
    · exact gt11_3 (by decide)
    · exact gt11_1 (by decide)
    · exact gt11_3 (by decide)
  · interval_cases m
    · exact gt11_2 (by decide)
    · exact gt11_4 (by decide)
    · exact gt11_2 (by decide)
    · exact gt11_4 (by decide)
    · exact gt11_2 (by decide)
    · exact gt11_4 (by decide)
    · exact gt11_5 (by decide)
    · exact gt11_4 (by decide)
    · exact gt11_1 (by decide)
    · exact gt11_3 (by decide)
    · exact gt11_1 (by decide)
    · exact gt11_3 (by decide)
    · exact gt11_1 (by decide)
    · exact gt11_3 (by decide)
    · exact gt11_1 (by decide)
    · exact gt11_3 (by decide)

theorem class11 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 11) := by
  by_cases ht : t < 9
  · exact small11 t m ht h2 h
  by_cases c0 : Cov 10 (-9) t m
  · exact gt11_1 c0
  by_cases c1 : Cov 1 (-10) t m
  · exact gt11_2 c1
  by_cases c2 : Cov 11 (-9) t m
  · exact gt11_3 c2
  by_cases c3 : Cov 3 (-9) t m
  · exact gt11_4 c3
  unfold Cov at *
  omega

end HeawoodEmpire
