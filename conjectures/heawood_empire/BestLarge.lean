import conjectures.heawood_empire.Ty_1_0
import conjectures.heawood_empire.Ty_1_6
import conjectures.heawood_empire.Ty_2_1
import conjectures.heawood_empire.Ty_2_7
import conjectures.heawood_empire.Ty_3_2
import conjectures.heawood_empire.Ty_3_8
import conjectures.heawood_empire.Ty_4_3
import conjectures.heawood_empire.Ty_4_9
import conjectures.heawood_empire.Ty_5_4
import conjectures.heawood_empire.Ty_5_10
import conjectures.heawood_empire.Ty_6_5
import conjectures.heawood_empire.Ty_6_11
import conjectures.heawood_empire.Ty_7_0
import conjectures.heawood_empire.Ty_7_6
import conjectures.heawood_empire.Ty_8_1
import conjectures.heawood_empire.Ty_8_7
import conjectures.heawood_empire.Ty_9_2
import conjectures.heawood_empire.Ty_9_8
import conjectures.heawood_empire.Ty_10_3
import conjectures.heawood_empire.Ty_10_9
import conjectures.heawood_empire.Ty_11_4
import conjectures.heawood_empire.Ty_11_10
import conjectures.heawood_empire.Ty_12_5
import conjectures.heawood_empire.Ty_12_11
import conjectures.heawood_empire.X258
import conjectures.heawood_empire.X270

/-! # Ordinary surfaces: the tables put together

Every `m ≥ 2` and every `n > 6 m` from 169 on (from 235 on when 6 divides `n`). -/

namespace HeawoodEmpire
open Head

theorem best_large {m n : ℕ} (hm : 2 ≤ m) (h : 6 * m < n) (hn : 169 ≤ n) (h6 : n % 6 = 0 → 235 ≤ n) :
    Best2 m n := by
  obtain ⟨s, r, h1, h2, rfl⟩ : ∃ s r, 1 ≤ r ∧ r ≤ 12 ∧ n = 12 * s + r :=
    ⟨(n - 1) / 12, (n - 1) % 12 + 1, by omega, by omega, by omega⟩
  interval_cases r
  · rcases Nat.mod_two_eq_zero_or_one (2 * s - m) with h3 | h3
    · exact ty_1_0 (by omega) hm ⟨(2 * s - m) / 2, by omega⟩
    · exact ty_1_6 (by omega) hm ⟨(2 * s - m - 1) / 2, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (2 * s - m) with h3 | h3
    · exact ty_2_1 (by omega) hm ⟨(2 * s - m) / 2, by omega⟩
    · exact ty_2_7 (by omega) hm ⟨(2 * s - m - 1) / 2, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (2 * s - m) with h3 | h3
    · exact ty_3_2 (by omega) hm ⟨(2 * s - m) / 2, by omega⟩
    · exact ty_3_8 (by omega) hm ⟨(2 * s - m - 1) / 2, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (2 * s - m) with h3 | h3
    · exact ty_4_3 (by omega) hm ⟨(2 * s - m) / 2, by omega⟩
    · exact ty_4_9 (by omega) hm ⟨(2 * s - m - 1) / 2, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (2 * s - m) with h3 | h3
    · exact ty_5_4 (by omega) hm ⟨(2 * s - m) / 2, by omega⟩
    · exact ty_5_10 (by omega) hm ⟨(2 * s - m - 1) / 2, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (2 * s - m) with h3 | h3
    · exact ty_6_5 (by omega) hm ⟨(2 * s - m) / 2, by omega⟩
    · by_cases x0 : s = 21 ∧ m = 19
      · obtain ⟨rfl, rfl⟩ := x0; exact b258_19
      by_cases x1 : s = 22 ∧ m = 21
      · obtain ⟨rfl, rfl⟩ := x1; exact b270_21
      exact ty_6_11 (by omega) hm ⟨(2 * s - m - 1) / 2, by omega⟩ x0 x1
  · rcases Nat.mod_two_eq_zero_or_one (2 * s + 1 - m) with h3 | h3
    · exact ty_7_0 (by omega) hm ⟨(2 * s + 1 - m) / 2, by omega⟩
    · exact ty_7_6 (by omega) hm ⟨(2 * s + 1 - m - 1) / 2, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (2 * s + 1 - m) with h3 | h3
    · exact ty_8_1 (by omega) hm ⟨(2 * s + 1 - m) / 2, by omega⟩
    · exact ty_8_7 (by omega) hm ⟨(2 * s + 1 - m - 1) / 2, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (2 * s + 1 - m) with h3 | h3
    · exact ty_9_2 (by omega) hm ⟨(2 * s + 1 - m) / 2, by omega⟩
    · exact ty_9_8 (by omega) hm ⟨(2 * s + 1 - m - 1) / 2, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (2 * s + 1 - m) with h3 | h3
    · exact ty_10_3 (by omega) hm ⟨(2 * s + 1 - m) / 2, by omega⟩
    · exact ty_10_9 (by omega) hm ⟨(2 * s + 1 - m - 1) / 2, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (2 * s + 1 - m) with h3 | h3
    · exact ty_11_4 (by omega) hm ⟨(2 * s + 1 - m) / 2, by omega⟩
    · exact ty_11_10 (by omega) hm ⟨(2 * s + 1 - m - 1) / 2, by omega⟩
  · rcases Nat.mod_two_eq_zero_or_one (2 * s + 1 - m) with h3 | h3
    · exact ty_12_5 (by omega) hm ⟨(2 * s + 1 - m) / 2, by omega⟩
    · exact ty_12_11 (by omega) hm ⟨(2 * s + 1 - m - 1) / 2, by omega⟩

end HeawoodEmpire
