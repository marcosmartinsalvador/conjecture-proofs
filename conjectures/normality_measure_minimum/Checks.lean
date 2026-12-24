import conjectures.normality_measure_minimum.Statement
import Mathlib.Tactic

/-! Small facts that would fail if a definition were wrong. They are not used in the proof. -/

namespace NormalityMeasure

/-- `011` starts at the places 0, 3 and 6 of `011011011`; `101` at 2 and 5. -/
example : T [false, true, true, false, true, true, false, true, true] 7 [false, true, true] = 3 := by decide
example : T [false, true, true, false, true, true, false, true, true] 6 [false, true, true] = 2 := by decide
example : T [false, true, true, false, true, true, false, true, true] 7 [true, false, true] = 2 := by decide

/-- For two digits only the words of length one count. The sequence `00` is off by one … -/
example : (1 : ℝ) ∈ differences [false, false] :=
  ⟨1, 2, [false], by decide, by decide, rfl, by decide, by decide, by
    rw [show T [false, false] 2 [false] = 2 by decide]; norm_num⟩

/-- … and the word `00` of length two is not looked at, since `2 ^ 2 > 2`. -/
example (d : ℝ) (h : d ∈ differences [false, false]) : ∃ M X, d = |(T [false, false] M X : ℝ) - M / 2| := by
  obtain ⟨k, M, X, h1, h2, -, -, -, h⟩ := h
  have : k < 2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (h2.trans_lt (by simp))
  obtain rfl : k = 1 := by omega
  exact ⟨M, X, by simpa using h⟩

end NormalityMeasure
