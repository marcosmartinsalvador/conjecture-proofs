import conjectures.dudeney_round_table.OddDone

/-! The blocks for `h = 16*t + 36` stand in this order: [8*t + 19 .. 8*t + 18] [8*t + 20 .. 10*t + 23] [6*t + 13 .. 1, step 2] [12*t + 27 .. 16*t + 36] [8*t + 17 .. 6*t + 15, step 2] [10*t + 24 .. 12*t + 26] [4*t + 8 .. 2, step 2] [8*t + 16 .. 4*t + 10, step 2].
Written by `scripts/lean/lean.py`. -/

namespace DudeneyRoundTable.Odd09

def U (t j : ℕ) : ℕ :=
  if j ≤ 2 then 8*t + 19 - (j - (1))
  else if j ≤ 2*t + 6 then 8*t + 20 + (j - (3))
  else if j ≤ 5*t + 13 then 6*t + 13 - 2 * (j - (2*t + 7))
  else if j ≤ 9*t + 23 then 12*t + 27 + (j - (5*t + 14))
  else if j ≤ 10*t + 25 then 8*t + 17 - 2 * (j - (9*t + 24))
  else if j ≤ 12*t + 28 then 10*t + 24 + (j - (10*t + 26))
  else if j ≤ 14*t + 32 then 4*t + 8 - 2 * (j - (12*t + 29))
  else if j ≤ 16*t + 36 then 8*t + 16 - 2 * (j - (14*t + 33))
  else 16*t + 36 + 1

def V (t b : ℕ) : ℕ :=
  if b % 2 = 0 then
    if b ≤ 4*t + 8 then 12*t + 29 + (4*t + 8 - b) / 2
    else if b ≤ 8*t + 16 then 14*t + 33 + (8*t + 16 - b) / 2
    else if b ≤ 8*t + 18 then 1 + (8*t + 19 - b)
    else if b ≤ 10*t + 22 then 3 + (b - (8*t + 20))
    else if b ≤ 12*t + 26 then 10*t + 26 + (b - (10*t + 24))
    else 5*t + 14 + (b - (12*t + 27))
  else
    if b ≤ 6*t + 13 then 2*t + 7 + (6*t + 13 - b) / 2
    else if b ≤ 8*t + 17 then 9*t + 24 + (8*t + 17 - b) / 2
    else if b ≤ 8*t + 19 then 1 + (8*t + 19 - b)
    else if b ≤ 10*t + 23 then 3 + (b - (8*t + 20))
    else if b ≤ 12*t + 25 then 10*t + 26 + (b - (10*t + 24))
    else if b ≤ 16*t + 35 then 5*t + 14 + (b - (12*t + 27))
    else 16*t + 37

def H (t b : ℕ) : ℤ :=
  if b % 2 = 0 then
    if b ≤ 6*t + 14 then 0
    else if b ≤ 8*t + 16 then -2
    else if b ≤ 8*t + 18 then -4
    else if b ≤ 10*t + 22 then -3
    else -1
  else
    if b ≤ 1 then 0
    else if b ≤ 8*t + 17 then -2
    else if b ≤ 8*t + 19 then -4
    else if b ≤ 10*t + 23 then -3
    else if b ≤ 16*t + 35 then -1
    else 1

def S (t i : ℕ) : ℕ :=
  if i ≤ 1 then 0
  else if i ≤ 6*t + 13 then (i - (1)) % 2
  else if i ≤ 8*t + 15 then 0
  else (i - (8*t + 15)) % 2

section
variable {t : ℕ}

theorem u0 {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2) : U t j = 8*t + 19 - (j - (1)) := by
  unfold U; rw [ite_eq_left h2]
theorem u1 {j : ℕ} (h1 : 3 ≤ j) (h2 : j ≤ 2*t + 6) : U t j = 8*t + 20 + (j - (3)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem u2 {j : ℕ} (h1 : 2*t + 7 ≤ j) (h2 : j ≤ 5*t + 13) : U t j = 6*t + 13 - 2 * (j - (2*t + 7)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u3 {j : ℕ} (h1 : 5*t + 14 ≤ j) (h2 : j ≤ 9*t + 23) : U t j = 12*t + 27 + (j - (5*t + 14)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u4 {j : ℕ} (h1 : 9*t + 24 ≤ j) (h2 : j ≤ 10*t + 25) : U t j = 8*t + 17 - 2 * (j - (9*t + 24)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u5 {j : ℕ} (h1 : 10*t + 26 ≤ j) (h2 : j ≤ 12*t + 28) : U t j = 10*t + 24 + (j - (10*t + 26)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u6 {j : ℕ} (h1 : 12*t + 29 ≤ j) (h2 : j ≤ 14*t + 32) : U t j = 4*t + 8 - 2 * (j - (12*t + 29)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u7 {j : ℕ} (h1 : 14*t + 33 ≤ j) (h2 : j ≤ 16*t + 36) : U t j = 8*t + 16 - 2 * (j - (14*t + 33)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u8 {j : ℕ} (h1 : 16*t + 37 ≤ j) (h2 : j ≤ 16*t + 37) : U t j = 16*t + 37 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem ve0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 4*t + 8) : V t b = 12*t + 29 + (4*t + 8 - b) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_left h2]
theorem ve1 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 9 ≤ b) (h2 : b ≤ 8*t + 16) : V t b = 14*t + 33 + (8*t + 16 - b) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem ve2 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 17 ≤ b) (h2 : b ≤ 8*t + 18) : V t b = 1 + (8*t + 19 - b) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve3 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 19 ≤ b) (h2 : b ≤ 10*t + 22) : V t b = 3 + (b - (8*t + 20)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve4 {b : ℕ} (p : b % 2 = 0) (h1 : 10*t + 23 ≤ b) (h2 : b ≤ 12*t + 26) : V t b = 10*t + 26 + (b - (10*t + 24)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve5 {b : ℕ} (p : b % 2 = 0) (h1 : 12*t + 27 ≤ b) (h2 : b ≤ 16*t + 36) : V t b = 5*t + 14 + (b - (12*t + 27)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem vo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 6*t + 13) : V t b = 2*t + 7 + (6*t + 13 - b) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem vo1 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 14 ≤ b) (h2 : b ≤ 8*t + 17) : V t b = 9*t + 24 + (8*t + 17 - b) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo2 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 18 ≤ b) (h2 : b ≤ 8*t + 19) : V t b = 1 + (8*t + 19 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo3 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 20 ≤ b) (h2 : b ≤ 10*t + 23) : V t b = 3 + (b - (8*t + 20)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo4 {b : ℕ} (p : b % 2 = 1) (h1 : 10*t + 24 ≤ b) (h2 : b ≤ 12*t + 25) : V t b = 10*t + 26 + (b - (10*t + 24)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo5 {b : ℕ} (p : b % 2 = 1) (h1 : 12*t + 26 ≤ b) (h2 : b ≤ 16*t + 35) : V t b = 5*t + 14 + (b - (12*t + 27)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo6 {b : ℕ} (p : b % 2 = 1) (h1 : 16*t + 36 ≤ b) (h2 : b ≤ 16*t + 37) : V t b = 16*t + 37 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xe0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 6*t + 14) : H t b = 0 := by
  unfold H; rw [ite_eq_left p, ite_eq_left h2]
theorem xe1 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 15 ≤ b) (h2 : b ≤ 8*t + 16) : H t b = -2 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem xe2 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 17 ≤ b) (h2 : b ≤ 8*t + 18) : H t b = -4 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe3 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 19 ≤ b) (h2 : b ≤ 10*t + 22) : H t b = -3 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe4 {b : ℕ} (p : b % 2 = 0) (h1 : 10*t + 23 ≤ b) (h2 : b ≤ 16*t + 36) : H t b = -1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 1) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem xo1 {b : ℕ} (p : b % 2 = 1) (h1 : 2 ≤ b) (h2 : b ≤ 8*t + 17) : H t b = -2 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo2 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 18 ≤ b) (h2 : b ≤ 8*t + 19) : H t b = -4 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo3 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 20 ≤ b) (h2 : b ≤ 10*t + 23) : H t b = -3 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo4 {b : ℕ} (p : b % 2 = 1) (h1 : 10*t + 24 ≤ b) (h2 : b ≤ 16*t + 35) : H t b = -1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo5 {b : ℕ} (p : b % 2 = 1) (h1 : 16*t + 36 ≤ b) (h2 : b ≤ 16*t + 37) : H t b = 1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem s0 {i : ℕ} (_ : 0 ≤ i) (h2 : i ≤ 1) : S t i = 0 := by
  unfold S; rw [ite_eq_left h2]
theorem s1 {i : ℕ} (h1 : 2 ≤ i) (h2 : i ≤ 6*t + 13) : S t i = (i - (1)) % 2 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem s2 {i : ℕ} (h1 : 6*t + 14 ≤ i) (h2 : i ≤ 8*t + 15) : S t i = 0 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem s3 {i : ℕ} (h1 : 8*t + 16 ≤ i) (h2 : i ≤ 8*t + 16) : S t i = (i - (8*t + 15)) % 2 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem vu {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 16*t + 36 + 1) : (1 ≤ U t j ∧ (j ≤ 16*t + 36 → U t j ≤ 16*t + 36)) ∧ V t (U t j) = j := by
  have hj : j ≤ 2 ∨ (2 < j ∧ j ≤ 2*t + 6) ∨ (2*t + 6 < j ∧ j ≤ 5*t + 13) ∨ (5*t + 13 < j ∧ j ≤ 9*t + 23) ∨ (9*t + 23 < j ∧ j ≤ 10*t + 25) ∨ (10*t + 25 < j ∧ j ≤ 12*t + 28) ∨ (12*t + 28 < j ∧ j ≤ 14*t + 32) ∨ (14*t + 32 < j ∧ j ≤ 16*t + 36) ∨ (16*t + 36 < j ∧ j ≤ 16*t + 37) := by omega
  rcases hj with hj | hj | hj | hj | hj | hj | hj | hj | hj
  · rw [u0 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (8*t + 19 - (j - (1))) with p | p
    · rw [ve2 p (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; omega
  · rw [u1 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (8*t + 20 + (j - (3))) with p | p
    · rw [ve3 p (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; omega
  · rw [u2 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo0 (by omega) (by omega) (by omega)]; omega
  · rw [u3 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (12*t + 27 + (j - (5*t + 14))) with p | p
    · rw [ve5 p (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega)]; omega
  · rw [u4 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo1 (by omega) (by omega) (by omega)]; omega
  · rw [u5 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (10*t + 24 + (j - (10*t + 26))) with p | p
    · rw [ve4 p (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega)]; omega
  · rw [u6 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve0 (by omega) (by omega) (by omega)]; omega
  · rw [u7 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve1 (by omega) (by omega) (by omega)]; omega
  · rw [u8 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo6 (by omega) (by omega) (by omega)]; omega

theorem uv {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 16*t + 36 + 1) : (1 ≤ V t b ∧ (b ≤ 16*t + 36 → V t b ≤ 16*t + 36)) ∧ U t (V t b) = b := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 4*t + 8 ∨ (4*t + 8 < b ∧ b ≤ 8*t + 16) ∨ (8*t + 16 < b ∧ b ≤ 8*t + 18) ∨ (8*t + 18 < b ∧ b ≤ 10*t + 22) ∨ (10*t + 22 < b ∧ b ≤ 12*t + 26) ∨ (12*t + 26 < b ∧ b ≤ 16*t + 37) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u6 (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u7 (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega
  · have hb : b ≤ 6*t + 13 ∨ (6*t + 13 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 8*t + 19) ∨ (8*t + 19 < b ∧ b ≤ 10*t + 23) ∨ (10*t + 23 < b ∧ b ≤ 12*t + 25) ∨ (12*t + 25 < b ∧ b ≤ 16*t + 35) ∨ (16*t + 35 < b ∧ b ≤ 16*t + 37) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u4 (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u8 (by omega) (by omega)]; omega

theorem stepA {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 16*t + 36 + 1) (hv : V t b < V t (16*t + 38 - b)) :
    (H t (16*t + 38 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 4*t + 8 ∨ (4*t + 8 < b ∧ b ≤ 4*t + 11) ∨ (4*t + 11 < b ∧ b ≤ 6*t + 14) ∨ (6*t + 14 < b ∧ b ≤ 8*t + 16) ∨ (8*t + 16 < b ∧ b ≤ 8*t + 18) ∨ (8*t + 18 < b ∧ b ≤ 8*t + 21) ∨ (8*t + 21 < b ∧ b ≤ 10*t + 22) ∨ (10*t + 22 < b ∧ b ≤ 12*t + 26) ∨ (12*t + 26 < b ∧ b ≤ 12*t + 29) ∨ (12*t + 29 < b ∧ b ≤ 16*t + 37) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 1 ∨ (1 < b ∧ b ≤ 4*t + 12) ∨ (4*t + 12 < b ∧ b ≤ 6*t + 13) ∨ (6*t + 13 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 8*t + 19) ∨ (8*t + 19 < b ∧ b ≤ 10*t + 23) ∨ (10*t + 23 < b ∧ b ≤ 12*t + 25) ∨ (12*t + 25 < b ∧ b ≤ 16*t + 35) ∨ (16*t + 35 < b ∧ b ≤ 16*t + 37) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo5 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo5 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega

theorem stepB {b : ℕ} (h1 : 2 ≤ b) (h2 : b ≤ 16*t + 36 + 1) (hv : V t b < V t (16*t + 39 - b)) :
    (H t (16*t + 39 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 3 ∨ (3 < b ∧ b ≤ 4*t + 8) ∨ (4*t + 8 < b ∧ b ≤ 4*t + 13) ∨ (4*t + 13 < b ∧ b ≤ 6*t + 14) ∨ (6*t + 14 < b ∧ b ≤ 8*t + 16) ∨ (8*t + 16 < b ∧ b ≤ 8*t + 18) ∨ (8*t + 18 < b ∧ b ≤ 8*t + 21) ∨ (8*t + 21 < b ∧ b ≤ 10*t + 22) ∨ (10*t + 22 < b ∧ b ≤ 10*t + 25) ∨ (10*t + 25 < b ∧ b ≤ 12*t + 26) ∨ (12*t + 26 < b ∧ b ≤ 16*t + 37) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo5 (by omega) (by omega) (by omega)]; omega
    · rw [ve0 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 4*t + 12 ∨ (4*t + 12 < b ∧ b ≤ 6*t + 13) ∨ (6*t + 13 < b ∧ b ≤ 6*t + 16) ∨ (6*t + 16 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 8*t + 19) ∨ (8*t + 19 < b ∧ b ≤ 8*t + 22) ∨ (8*t + 22 < b ∧ b ≤ 10*t + 23) ∨ (10*t + 23 < b ∧ b ≤ 12*t + 25) ∨ (12*t + 25 < b ∧ b ≤ 12*t + 30) ∨ (12*t + 30 < b ∧ b ≤ 16*t + 35) ∨ (16*t + 35 < b ∧ b ≤ 16*t + 37) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo5 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega

theorem states {i : ℕ} (h1 : 1 ≤ i) (h2 : 2 * i + 3 ≤ 16*t + 36) :
    ((H t (16*t + 37 - i) % 3 = 1 ∨ H t (2 + i) % 3 = 1) ∧ S t (i - 1) ≠ 2 ∧ S t i = 0) ∨
    (H t (16*t + 37 - i) % 3 ≠ 1 ∧ H t (2 + i) % 3 ≠ 1 ∧ S t i = (S t (i - 1) + 1) % 3) := by
  rcases Nat.mod_two_eq_zero_or_one i with p | p
  · have hi : i ≤ 1 ∨ (1 < i ∧ i ≤ 2) ∨ (2 < i ∧ i ≤ 6*t + 12) ∨ (6*t + 12 < i ∧ i ≤ 6*t + 14) ∨ (6*t + 14 < i ∧ i ≤ 8*t + 14) ∨ (8*t + 14 < i ∧ i ≤ 8*t + 16) := by omega
    rcases hi with hi | hi | hi | hi | hi | hi
    · omega
    · rw [xo4 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo4 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xe2 (by omega) (by omega) (by omega), s3 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega
  · have hi : i ≤ 1 ∨ (1 < i ∧ i ≤ 6*t + 13) ∨ (6*t + 13 < i ∧ i ≤ 8*t + 16) := by omega
    rcases hi with hi | hi | hi
    · rw [xe4 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe4 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe3 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega

theorem sums {s : ℕ} (h1 : 3 ≤ s) (h2 : s < 2 * (16*t + 36) + (16*t + 36) % 2)
    (h3 : s ≤ 16*t + 36 ∧ s % 2 = (16*t + 36) % 2 ∨ 16*t + 36 < s ∧ s % 2 ≠ (16*t + 36) % 2) :
    ∃ j, 1 ≤ j ∧ j ≤ 16*t + 36 ∧ U t j + U t (j + 1) = s := by
  have h4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · have hs : s ≤ 12*t + 24 ∨ (12*t + 24 < s ∧ s ≤ 12*t + 28) ∨ (12*t + 28 < s ∧ s ≤ 16*t + 32) ∨ (16*t + 32 < s ∧ s ≤ 16*t + 36) := by omega
    rcases hs with hs | hs | hs | hs
    · refine ⟨2*t + 7 + (12*t + 24 - s) / 4, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨5*t + 13, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨9*t + 24 + (16*t + 32 - s) / 4, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨2*t + 6, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u2 (by omega) (by omega)]; omega
  · have hs : s ≤ 16*t + 37 ∨ (16*t + 37 < s ∧ s ≤ 20*t + 45) ∨ (20*t + 45 < s ∧ s ≤ 24*t + 49) ∨ (24*t + 49 < s ∧ s ≤ 24*t + 53) ∨ (24*t + 53 < s ∧ s ≤ 32*t + 69) := by omega
    rcases hs with hs | hs | hs | hs | hs
    · refine ⟨1 + (16*t + 37 - s) / 2, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u0 (by omega) (by omega)]; omega
    · refine ⟨3 + (s - (16*t + 41)) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨10*t + 26 + (s - (20*t + 49)) / 2, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨9*t + 23, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨5*t + 14 + (s - (24*t + 55)) / 2, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u3 (by omega) (by omega)]; omega
  · have hs : s ≤ 8*t + 14 ∨ (8*t + 14 < s ∧ s ≤ 8*t + 18) ∨ (8*t + 18 < s ∧ s ≤ 16*t + 30) ∨ (16*t + 30 < s ∧ s ≤ 16*t + 34) := by omega
    rcases hs with hs | hs | hs | hs
    · refine ⟨12*t + 29 + (8*t + 14 - s) / 4, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨14*t + 32, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨14*t + 33 + (16*t + 30 - s) / 4, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨12*t + 28, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u6 (by omega) (by omega)]; omega
  · have hs : s ≤ 16*t + 39 ∨ (16*t + 39 < s ∧ s ≤ 20*t + 43) ∨ (20*t + 43 < s ∧ s ≤ 20*t + 47) ∨ (20*t + 47 < s ∧ s ≤ 24*t + 51) ∨ (24*t + 51 < s ∧ s ≤ 32*t + 71) := by omega
    rcases hs with hs | hs | hs | hs | hs
    · refine ⟨10*t + 25, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨3 + (s - (16*t + 41)) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨16*t + 36, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u8 (by omega) (by omega)]; omega
    · refine ⟨10*t + 26 + (s - (20*t + 49)) / 2, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨5*t + 14 + (s - (24*t + 55)) / 2, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u3 (by omega) (by omega)]; omega

end

def order (t : ℕ) : Ord (16*t + 36) where
  u := U t
  v := V t
  u_mem j h1 h2 := ⟨(vu h1 (by omega)).1.1, (vu h1 (by omega)).1.2 h2⟩
  v_mem b h1 h2 := ⟨(uv h1 (by omega)).1.1, (uv h1 (by omega)).1.2 h2⟩
  vu j h1 h2 := (vu h1 (by omega)).2
  uv b h1 h2 := (uv h1 (by omega)).2
  u_top := by rw [u8 (by omega) (by omega)]
  v_top := by rw [vo6 (by omega) (by omega) (by omega)]

def good (t : ℕ) : (order t).Good where
  H := H t
  st := S t
  step b b' h1 h2 h1' h2' hs hv := by
    rcases hs with hs | hs
    · obtain rfl : b' = 16*t + 38 - b := by omega
      exact stepA (by omega) h2 hv
    · obtain rfl : b' = 16*t + 39 - b := by omega
      exact stepB (by omega) h2 hv
  H1 := by rw [xo0 (by omega) (by omega) (by omega)]; rfl
  Hz := by
    have e : (16*t + 36 + 3) / 2 = 8*t + 19 := by omega
    rw [e, xo2 (by omega) (by omega) (by omega)]; rfl
  vz := by
    have e : (16*t + 36 + 3) / 2 = 8*t + 19 := by omega
    rw [e]; refine (vo2 (by omega) (by omega) (by omega)).trans ?_; omega
  h3 := by omega
  st0 := by rw [s0 (by omega) (by omega)]
  st_step i h1 h2 := states h1 h2
  st_last := by
    have e : (16*t + 36 - 3) / 2 = 8*t + 16 := by omega
    right; refine ⟨by omega, ?_⟩; rw [e, s3 (by omega) (by omega)]; omega
  sums s h1 h2 h3 := sums h1 h2 h3

theorem covers (t : ℕ) : Covers (4 * (16*t + 36) + 5) := (order t).covers (good t)

end DudeneyRoundTable.Odd09
