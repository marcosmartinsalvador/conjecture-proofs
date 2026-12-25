import conjectures.heawood_empire.R12_1
import conjectures.heawood_empire.R12_2
import conjectures.heawood_empire.R12_3
import conjectures.heawood_empire.R12_4

/-! # All sizes `n = 12 t + 12` -/

namespace HeawoodEmpire

theorem small12 (t m : ℕ) (ht : t < 6) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 12) := by
  interval_cases t
  · omega
  · interval_cases m
    · exact gn24_2
    · exact gn24_3
  · interval_cases m
    · exact gn36_2
    · exact gn36_3
    · exact gn36_4
    · exact gn36_5
  · interval_cases m
    · exact gt12_2 (by decide)
    · exact gt12_4 (by decide)
    · exact gt12_6 (by decide)
    · exact gt12_5 (by decide)
    · exact gt12_1 (by decide)
    · exact gn48_7
  · interval_cases m
    · exact gt12_2 (by decide)
    · exact gt12_4 (by decide)
    · exact gt12_2 (by decide)
    · exact gt12_4 (by decide)
    · exact gt12_1 (by decide)
    · exact gt12_5 (by decide)
    · exact gt12_1 (by decide)
    · exact gn60_9
  · interval_cases m
    · exact gt12_2 (by decide)
    · exact gt12_4 (by decide)
    · exact gt12_2 (by decide)
    · exact gt12_4 (by decide)
    · exact gt12_1 (by decide)
    · exact gt12_4 (by decide)
    · exact gt12_1 (by decide)
    · exact gt12_5 (by decide)
    · exact gt12_1 (by decide)
    · exact gt12_3 (by decide)

theorem class12 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 12) := by
  by_cases ht : t < 6
  · exact small12 t m ht h2 h
  by_cases c0 : Cov 6 (-5) t m
  · exact gt12_1 c0
  by_cases c1 : Cov 2 (-5) t m
  · exact gt12_2 c1
  by_cases c2 : Cov 11 (-9) t m
  · exact gt12_3 c2
  by_cases c3 : Cov 3 (-5) t m
  · exact gt12_4 c3
  unfold Cov at *
  omega

end HeawoodEmpire
