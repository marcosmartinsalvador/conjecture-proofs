import conjectures.heawood_empire.R03_1
import conjectures.heawood_empire.R03_2
import conjectures.heawood_empire.R03_3

/-! # All sizes `n = 12 t + 3` -/

namespace HeawoodEmpire

theorem small3 (t m : ℕ) (ht : t < 6) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 3) := by
  interval_cases t
  · omega
  · interval_cases m
    · exact gn15_2
  · interval_cases m
    · exact gn27_2
    · exact gn27_3
    · exact gn27_4
  · interval_cases m
    · exact gt3_2 (by decide)
    · exact gt3_4 (by decide)
    · exact gt3_5 (by decide)
    · exact gn39_5
    · exact gn39_6
  · interval_cases m
    · exact gt3_2 (by decide)
    · exact gt3_4 (by decide)
    · exact gt3_2 (by decide)
    · exact gt3_4 (by decide)
    · exact gt3_5 (by decide)
    · exact gt3_3 (by decide)
    · exact gn51_8
  · interval_cases m
    · exact gt3_2 (by decide)
    · exact gt3_4 (by decide)
    · exact gt3_2 (by decide)
    · exact gt3_4 (by decide)
    · exact gt3_2 (by decide)
    · exact gt3_3 (by decide)
    · exact gt3_5 (by decide)
    · exact gt3_3 (by decide)
    · exact gt3_1 (by decide)

theorem class3 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 0) : Best m (12 * t + 3) := by
  by_cases ht : t < 6
  · exact small3 t m ht h2 h
  by_cases c0 : Cov 10 (-9) t m
  · exact gt3_1 c0
  by_cases c1 : Cov 2 (-5) t m
  · exact gt3_2 c1
  by_cases c2 : Cov 7 (-7) t m
  · exact gt3_3 c2
  by_cases c3 : Cov 3 (-5) t m
  · exact gt3_4 c3
  unfold Cov at *
  omega

end HeawoodEmpire
