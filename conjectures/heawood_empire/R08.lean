import conjectures.heawood_empire.R08_1
import conjectures.heawood_empire.R08_2
import conjectures.heawood_empire.R08_3
import conjectures.heawood_empire.R08_4
import conjectures.heawood_empire.R08_5
import conjectures.heawood_empire.R08_6
import conjectures.heawood_empire.R08_7
import conjectures.heawood_empire.R08_8
import conjectures.heawood_empire.R08_9
import conjectures.heawood_empire.R08_10
import conjectures.heawood_empire.R08_11
import conjectures.heawood_empire.R08_12
import conjectures.heawood_empire.R08_13
import conjectures.heawood_empire.R08_14
import conjectures.heawood_empire.R08_15
import conjectures.heawood_empire.R08_16
import conjectures.heawood_empire.R08_17
import conjectures.heawood_empire.R08_18

/-! # All sizes `n = 12 t + 8` -/

namespace HeawoodEmpire

theorem small8 (t m : ℕ) (ht : t < 15) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 8) := by
  interval_cases t
  · omega
  · interval_cases m
    · exact gn20_2
    · exact gn20_3
  · interval_cases m
    · exact gn32_2
    · exact gn32_3
    · exact gn32_4
    · exact gn32_5
  · interval_cases m
    · exact gn44_2
    · exact gn44_3
    · exact gn44_4
    · exact gn44_5
    · exact gn44_6
    · exact gn44_7
  · interval_cases m
    · exact gn56_2
    · exact gt8_4 (by decide)
    · exact gn56_4
    · exact gn56_5
    · exact gn56_6
    · exact gt8_8 (by decide)
    · exact gn56_8
    · exact gt8_3 (by decide)
  · interval_cases m
    · exact gn68_2
    · exact gt8_4 (by decide)
    · exact gn68_4
    · exact gt8_4 (by decide)
    · exact gn68_6
    · exact gt8_8 (by decide)
    · exact gn68_8
    · exact gt8_3 (by decide)
    · exact gn68_10
    · exact gt8_3 (by decide)
  · interval_cases m
    · exact gn80_2
    · exact gt8_4 (by decide)
    · exact gn80_4
    · exact gt8_4 (by decide)
    · exact gn80_6
    · exact gt8_4 (by decide)
    · exact gn80_8
    · exact gt8_3 (by decide)
    · exact gn80_10
    · exact gt8_3 (by decide)
    · exact gn80_12
    · exact gt8_3 (by decide)
  · interval_cases m
    · exact gn92_2
    · exact gt8_4 (by decide)
    · exact gn92_4
    · exact gt8_4 (by decide)
    · exact gn92_6
    · exact gt8_4 (by decide)
    · exact gn92_8
    · exact gt8_3 (by decide)
    · exact gn92_10
    · exact gt8_3 (by decide)
    · exact gn92_12
    · exact gt8_3 (by decide)
    · exact gn92_14
    · exact gt8_3 (by decide)
  · interval_cases m
    · exact gn104_2
    · exact gt8_4 (by decide)
    · exact gt8_7 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_11 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_10 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_6 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_9 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
  · interval_cases m
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_7 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_7 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_6 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_6 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
  · interval_cases m
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_7 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_6 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
  · interval_cases m
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
  · interval_cases m
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
  · interval_cases m
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
  · interval_cases m
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_4 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_2 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_5 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)
    · exact gt8_1 (by decide)
    · exact gt8_3 (by decide)

theorem class8 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 8) := by
  by_cases ht : t < 15
  · exact small8 t m ht h2 h
  by_cases c0 : Cov 16 (-15) t m
  · exact gt8_1 c0
  by_cases c1 : Cov 2 (-17) t m
  · exact gt8_2 c1
  by_cases c2 : Cov 8 (-6) t m
  · exact gt8_3 c2
  by_cases c3 : Cov 2 (-6) t m
  · exact gt8_4 c3
  unfold Cov at *
  omega

end HeawoodEmpire
