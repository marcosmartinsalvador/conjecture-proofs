import conjectures.heawood_empire.R06_1
import conjectures.heawood_empire.R06_2
import conjectures.heawood_empire.R06_3
import conjectures.heawood_empire.R06_4
import conjectures.heawood_empire.R06_5
import conjectures.heawood_empire.R06_6
import conjectures.heawood_empire.R06_7
import conjectures.heawood_empire.R06_8
import conjectures.heawood_empire.R06_9
import conjectures.heawood_empire.R06_10
import conjectures.heawood_empire.R06_11

/-! # All sizes `n = 12 t + 6` -/

namespace HeawoodEmpire

theorem small6 (t m : ℕ) (ht : t < 9) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 6) := by
  interval_cases t
  · omega
  · interval_cases m
    · exact gn18_2
  · interval_cases m
    · exact gn30_2
    · exact gn30_3
    · exact gn30_4
  · interval_cases m
    · exact gn42_2
    · exact gn42_3
    · exact gn42_4
    · exact gn42_5
    · exact gn42_6
  · interval_cases m
    · exact gn54_2
    · exact gn54_3
    · exact gn54_4
    · exact gn54_5
    · exact gn54_6
    · exact gn54_7
    · exact gn54_8
  · interval_cases m
    · exact gt6_2 (by decide)
    · exact gt6_4 (by decide)
    · exact gt6_9 (by decide)
    · exact gt6_6 (by decide)
    · exact gt6_5 (by decide)
    · exact gt6_8 (by decide)
    · exact gt6_7 (by decide)
    · exact gt6_3 (by decide)
    · exact gn66_10
  · interval_cases m
    · exact gt6_2 (by decide)
    · exact gt6_4 (by decide)
    · exact gt6_2 (by decide)
    · exact gt6_4 (by decide)
    · exact gt6_5 (by decide)
    · exact gt6_6 (by decide)
    · exact gt6_5 (by decide)
    · exact gt6_3 (by decide)
    · exact gt6_7 (by decide)
    · exact gt6_3 (by decide)
    · exact gt6_1 (by decide)
  · interval_cases m
    · exact gt6_2 (by decide)
    · exact gt6_4 (by decide)
    · exact gt6_2 (by decide)
    · exact gt6_4 (by decide)
    · exact gt6_2 (by decide)
    · exact gt6_4 (by decide)
    · exact gt6_5 (by decide)
    · exact gt6_3 (by decide)
    · exact gt6_5 (by decide)
    · exact gt6_3 (by decide)
    · exact gt6_1 (by decide)
    · exact gt6_3 (by decide)
    · exact gt6_1 (by decide)
  · interval_cases m
    · exact gt6_2 (by decide)
    · exact gt6_4 (by decide)
    · exact gt6_2 (by decide)
    · exact gt6_4 (by decide)
    · exact gt6_2 (by decide)
    · exact gt6_4 (by decide)
    · exact gt6_2 (by decide)
    · exact gt6_3 (by decide)
    · exact gt6_5 (by decide)
    · exact gt6_3 (by decide)
    · exact gt6_1 (by decide)
    · exact gt6_3 (by decide)
    · exact gt6_1 (by decide)
    · exact gt6_3 (by decide)
    · exact gt6_1 (by decide)

theorem class6 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 6) := by
  by_cases ht : t < 9
  · exact small6 t m ht h2 h
  by_cases c0 : Cov 12 (-11) t m
  · exact gt6_1 c0
  by_cases c1 : Cov 2 (-9) t m
  · exact gt6_2 c1
  by_cases c2 : Cov 9 (-9) t m
  · exact gt6_3 c2
  by_cases c3 : Cov 3 (-9) t m
  · exact gt6_4 c3
  unfold Cov at *
  omega

end HeawoodEmpire
