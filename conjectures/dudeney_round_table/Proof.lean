import conjectures.dudeney_round_table.Odd01
import conjectures.dudeney_round_table.Odd02
import conjectures.dudeney_round_table.Odd03
import conjectures.dudeney_round_table.Odd04
import conjectures.dudeney_round_table.Odd05
import conjectures.dudeney_round_table.Odd06
import conjectures.dudeney_round_table.Odd07
import conjectures.dudeney_round_table.Odd08
import conjectures.dudeney_round_table.Odd09
import conjectures.dudeney_round_table.Odd10
import conjectures.dudeney_round_table.Odd11
import conjectures.dudeney_round_table.Odd12
import conjectures.dudeney_round_table.Odd13
import conjectures.dudeney_round_table.OddSmall
import conjectures.dudeney_round_table.Two01
import conjectures.dudeney_round_table.Two02
import conjectures.dudeney_round_table.Two03
import conjectures.dudeney_round_table.FourDone
import conjectures.dudeney_round_table.EightDone
import conjectures.dudeney_round_table.Small
import conjectures.dudeney_round_table.Checks
import conjectures.dudeney_round_table.Statement

/-! Dudeney's round table problem for every number of people: the families and the small sizes together. -/

namespace DudeneyRoundTable

theorem Covers.cast {a b : ℕ} (h : Covers a) (e : a = b) : Covers b := e ▸ h

/-- `n = 4h + 5` with `h = 3` or `h ≥ 7`: the thirteen recipes and fourteen single orders. -/
theorem odd_one (h : ℕ) (h1 : h = 3 ∨ 7 ≤ h) : Covers (4 * h + 5) := by
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 48 ∧ h = 48 * a + b := ⟨h / 48, h % 48, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases b
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      omega
    · exact (Odd07.covers (6 * (a - 1) + 4) (by omega)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      omega
    · exact (Odd03.covers (3 * (a - 1) + 1)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      omega
    · exact (Odd06.covers (6 * (a - 1) + 4)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small3).cast (by norm_num)
    · exact (Odd01.covers (12 * (a - 1) + 11)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      omega
    · exact (Odd09.covers (3 * (a - 1) + 1)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      omega
    · exact (Odd04.covers (6 * (a - 1) + 3) (by omega)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      omega
    · exact (Odd10.covers (3 * (a - 1) + 1)).cast (by omega)
  · exact (Odd01.covers (12 * (a - 0) + 0)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small8).cast (by norm_num)
    · exact (Odd07.covers (6 * (a - 1) + 5) (by omega)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small9).cast (by norm_num)
    · exact (Odd02.covers (3 * (a - 1) + 1)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small10).cast (by norm_num)
    · exact (Odd06.covers (6 * (a - 1) + 5)).cast (by omega)
  · exact (Odd01.covers (12 * (a - 0) + 1)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small12).cast (by norm_num)
    · exact (Odd08.covers (3 * (a - 1) + 1)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small13).cast (by norm_num)
    · exact (Odd04.covers (6 * (a - 1) + 4) (by omega)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small14).cast (by norm_num)
    · exact (Odd13.covers (2 * (a - 1) + 1)).cast (by omega)
  · exact (Odd01.covers (12 * (a - 0) + 2)).cast (by omega)
  · exact (Odd11.covers (2 * (a - 0) + 0)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small17).cast (by norm_num)
    · exact (Odd03.covers (3 * (a - 1) + 2)).cast (by omega)
  · exact (Odd06.covers (6 * (a - 0) + 0)).cast (by omega)
  · exact (Odd01.covers (12 * (a - 0) + 3)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small20).cast (by norm_num)
    · exact (Odd09.covers (3 * (a - 1) + 2)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small21).cast (by norm_num)
    · exact (Odd05.covers (2 * (a - 1) + 1)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small22).cast (by norm_num)
    · exact (Odd10.covers (3 * (a - 1) + 2)).cast (by omega)
  · exact (Odd01.covers (12 * (a - 0) + 4)).cast (by omega)
  · exact (Odd07.covers (6 * (a - 0) + 1) (by omega)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small25).cast (by norm_num)
    · exact (Odd02.covers (3 * (a - 1) + 2)).cast (by omega)
  · exact (Odd06.covers (6 * (a - 0) + 1)).cast (by omega)
  · exact (Odd01.covers (12 * (a - 0) + 5)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small28).cast (by norm_num)
    · exact (Odd08.covers (3 * (a - 1) + 2)).cast (by omega)
  · exact (Odd04.covers (6 * (a - 0) + 0) (by omega)).cast (by omega)
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      exact (Ord.small30).cast (by norm_num)
    · exact (Odd12.covers (3 * (a - 1) + 2) (by omega)).cast (by omega)
  · exact (Odd01.covers (12 * (a - 0) + 6)).cast (by omega)
  · exact (Odd07.covers (6 * (a - 0) + 2) (by omega)).cast (by omega)
  · exact (Odd03.covers (3 * (a - 0) + 0)).cast (by omega)
  · exact (Odd06.covers (6 * (a - 0) + 2)).cast (by omega)
  · exact (Odd01.covers (12 * (a - 0) + 7)).cast (by omega)
  · exact (Odd09.covers (3 * (a - 0) + 0)).cast (by omega)
  · exact (Odd04.covers (6 * (a - 0) + 1) (by omega)).cast (by omega)
  · exact (Odd10.covers (3 * (a - 0) + 0)).cast (by omega)
  · exact (Odd01.covers (12 * (a - 0) + 8)).cast (by omega)
  · exact (Odd11.covers (2 * (a - 0) + 1)).cast (by omega)
  · exact (Odd02.covers (3 * (a - 0) + 0)).cast (by omega)
  · exact (Odd06.covers (6 * (a - 0) + 3)).cast (by omega)
  · exact (Odd01.covers (12 * (a - 0) + 9)).cast (by omega)
  · exact (Odd08.covers (3 * (a - 0) + 0)).cast (by omega)
  · exact (Odd05.covers (2 * (a - 0) + 0)).cast (by omega)
  · exact (Odd12.covers (3 * (a - 0) + 0) (by omega)).cast (by omega)
  · exact (Odd01.covers (12 * (a - 0) + 10)).cast (by omega)

/-- `n = 4h + 3` with `h` odd, `h ≥ 5`: three recipes. -/
theorem odd_three (h : ℕ) (h1 : h % 2 = 1) (h5 : 5 ≤ h) : Covers (4 * h + 3) := by
  by_cases a : h % 6 = 3
  · by_cases b : h % 12 = 3
    · obtain ⟨t, rfl⟩ : ∃ t, h = 12 * t + 15 := ⟨(h - 15) / 12, by omega⟩
      exact Two01.covers t
    · obtain ⟨t, rfl⟩ : ∃ t, h = 12 * t + 9 := ⟨(h - 9) / 12, by omega⟩
      exact Two02.covers t
  · obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t + 3 := ⟨(h - 3) / 2, by omega⟩
    exact Two03.covers t (by omega)

/-- `n = 4h + 4`: the numbers `1, ..., 2h + 1` in their usual order. -/
theorem even_four (h : ℕ) : Covers (4 * h + 4) := by
  let O : Ord h := ⟨fun j => j, fun j => j, fun _ a b => ⟨a, b⟩, fun _ a b => ⟨a, b⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  have := O.scheme.split.even (ZMod.card _)
  rwa [show 2 * (2 * h + 1) + 2 = 4 * h + 4 by ring] at this

/-- `n = 4h + 2` with `h` odd: the numbers `1, ..., 2h` in their usual order. -/
theorem even_two (h : ℕ) (h1 : h % 2 = 1) (h3 : 3 ≤ h) : Covers (4 * h + 2) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  let O : Ord2 h := ⟨fun j => j - 1, fun b => b + 1, fun _ a b => by omega, fun _ a => by omega, fun _ a b => by omega,
    fun _ a => by omega, rfl, h1, h3⟩
  have := O.scheme.split.even (ZMod.card _)
  rwa [show 2 * (2 * h) + 2 = 4 * h + 2 by ring] at this

theorem all (n : ℕ) (hn : 3 ≤ n) : Covers n := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 4 := ⟨(n - 4) / 4, by omega⟩
    exact even_four k
  · by_cases a : n = 5 ∨ n = 9 ∨ n = 13 ∨ n = 21 ∨ n = 25 ∨ n = 29
    · rcases a with rfl | rfl | rfl | rfl | rfl | rfl
      · exact good1.1
      · exact raw9
      · exact good5.1
      · exact good9.1
      · exact good11.1
      · exact good13.1
    · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 5 := ⟨(n - 5) / 4, by omega⟩
      exact odd_one k (by omega)
  · by_cases a : n = 6 ∨ n = 10 ∨ n = 18
    · rcases a with rfl | rfl | rfl
      · exact raw6
      · exact good4.2
      · exact good8.2
    · have h8 : n % 8 = 6 ∨ n % 16 = 10 ∨ n % 16 = 2 := by omega
      rcases h8 with h8 | h8 | h8
      · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 2 := ⟨(n - 2) / 4, by omega⟩
        exact even_two k (by omega) (by omega)
      · obtain ⟨m, rfl⟩ : ∃ m, n = 16 * m + 10 := ⟨(n - 10) / 16, by omega⟩
        exact Four.covers_even m (by omega)
      · obtain ⟨q, rfl⟩ : ∃ q, n = 16 * q + 2 := ⟨(n - 2) / 16, by omega⟩
        exact Eight.covers_even q (by omega)
  · by_cases a : n = 3 ∨ n = 7 ∨ n = 11 ∨ n = 15 ∨ n = 19
    · rcases a with rfl | rfl | rfl | rfl | rfl
      · exact good0.1
      · exact raw7
      · exact good4.1
      · exact good6.1
      · exact good8.1
    · have h8 : n % 8 = 7 ∨ n % 16 = 11 ∨ n % 16 = 3 := by omega
      rcases h8 with h8 | h8 | h8
      · obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 3 := ⟨(n - 3) / 4, by omega⟩
        exact odd_three k (by omega) (by omega)
      · obtain ⟨m, rfl⟩ : ∃ m, n = 16 * m + 11 := ⟨(n - 11) / 16, by omega⟩
        exact Four.covers m (by omega)
      · obtain ⟨q, rfl⟩ : ∃ q, n = 16 * q + 3 := ⟨(n - 3) / 16, by omega⟩
        exact Eight.covers q (by omega)

end DudeneyRoundTable

theorem result : Claim := fun n hn => (DudeneyRoundTable.all n hn).exact hn
