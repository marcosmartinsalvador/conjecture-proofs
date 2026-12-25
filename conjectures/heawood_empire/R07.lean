import conjectures.heawood_empire.R07_1

/-! # All sizes `n = 12 t + 7` -/

namespace HeawoodEmpire

theorem small7 (t m : ℕ) (ht : t < 0) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 7) := by
  omega

theorem class7 (t m : ℕ) (h2 : 2 ≤ m) (h : m ≤ 2 * t + 1) : Best m (12 * t + 7) := by
  by_cases ht : t < 0
  · exact small7 t m ht h2 h
  by_cases c0 : Cov 2 (-1) t m
  · exact gt7_1 c0
  by_cases c1 : Cov 3 (-1) t m
  · exact gt7_2 c1
  unfold Cov at *
  omega

end HeawoodEmpire
