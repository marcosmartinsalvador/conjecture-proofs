import conjectures.dudeney_round_table.OddDone

/-! The blocks for `h = 24*t + 45` stand in this order: [12*t + 24 .. 16*t + 30, step 2] [8*t + 16 .. 6*t + 14] [10*t + 21 .. 12*t + 23] [12*t + 25 .. 24*t + 45, step 2] 8*t + 17 [4*t + 10 .. 6*t + 13] [10*t + 20 .. 8*t + 18] [1 .. 4*t + 9] [16*t + 32 .. 24*t + 44, step 2].
Written by `scripts/lean/lean.py`. -/

namespace DudeneyRoundTable.Odd05

def U (t j : ℕ) : ℕ :=
  if j ≤ 2*t + 4 then 12*t + 24 + 2 * (j - (1))
  else if j ≤ 4*t + 7 then 8*t + 16 - (j - (2*t + 5))
  else if j ≤ 6*t + 10 then 10*t + 21 + (j - (4*t + 8))
  else if j ≤ 12*t + 21 then 12*t + 25 + 2 * (j - (6*t + 11))
  else if j ≤ 12*t + 22 then 8*t + 17
  else if j ≤ 14*t + 26 then 4*t + 10 + (j - (12*t + 23))
  else if j ≤ 16*t + 29 then 10*t + 20 - (j - (14*t + 27))
  else if j ≤ 20*t + 38 then 1 + (j - (16*t + 30))
  else if j ≤ 24*t + 45 then 16*t + 32 + 2 * (j - (20*t + 39))
  else 24*t + 45 + 1

def V (t b : ℕ) : ℕ :=
  if b % 2 = 0 then
    if b ≤ 4*t + 8 then 16*t + 30 + (b - (1))
    else if b ≤ 6*t + 12 then 12*t + 23 + (b - (4*t + 10))
    else if b ≤ 8*t + 16 then 2*t + 5 + (8*t + 16 - b)
    else if b ≤ 10*t + 20 then 14*t + 27 + (10*t + 20 - b)
    else if b ≤ 12*t + 22 then 4*t + 8 + (b - (10*t + 21))
    else if b ≤ 16*t + 30 then 1 + (b - (12*t + 24)) / 2
    else if b ≤ 24*t + 44 then 20*t + 39 + (b - (16*t + 32)) / 2
    else 24*t + 46
  else
    if b ≤ 4*t + 9 then 16*t + 30 + (b - (1))
    else if b ≤ 6*t + 13 then 12*t + 23 + (b - (4*t + 10))
    else if b ≤ 8*t + 15 then 2*t + 5 + (8*t + 16 - b)
    else if b ≤ 8*t + 17 then 12*t + 22
    else if b ≤ 10*t + 19 then 14*t + 27 + (10*t + 20 - b)
    else if b ≤ 12*t + 23 then 4*t + 8 + (b - (10*t + 21))
    else 6*t + 11 + (b - (12*t + 25)) / 2

def H (t b : ℕ) : ℤ :=
  if b % 2 = 0 then
    if b ≤ 8*t + 16 then 0
    else if b ≤ 10*t + 20 then 2
    else if b ≤ 12*t + 22 then 0
    else if b ≤ 14*t + 26 then -1
    else 1
  else
    if b ≤ 8*t + 15 then 0
    else if b ≤ 10*t + 19 then 2
    else if b ≤ 12*t + 23 then 0
    else if b ≤ 18*t + 33 then 1
    else -1

def S (t i : ℕ) : ℕ :=
  if i ≤ 6*t + 12 then (i - (0)) % 2
  else if i ≤ 10*t + 19 then 0
  else (i - (10*t + 19)) % 2

section
variable {t : ℕ}

theorem u0 {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2*t + 4) : U t j = 12*t + 24 + 2 * (j - (1)) := by
  unfold U; rw [ite_eq_left h2]
theorem u1 {j : ℕ} (h1 : 2*t + 5 ≤ j) (h2 : j ≤ 4*t + 7) : U t j = 8*t + 16 - (j - (2*t + 5)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem u2 {j : ℕ} (h1 : 4*t + 8 ≤ j) (h2 : j ≤ 6*t + 10) : U t j = 10*t + 21 + (j - (4*t + 8)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u3 {j : ℕ} (h1 : 6*t + 11 ≤ j) (h2 : j ≤ 12*t + 21) : U t j = 12*t + 25 + 2 * (j - (6*t + 11)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u4 {j : ℕ} (h1 : 12*t + 22 ≤ j) (h2 : j ≤ 12*t + 22) : U t j = 8*t + 17 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u5 {j : ℕ} (h1 : 12*t + 23 ≤ j) (h2 : j ≤ 14*t + 26) : U t j = 4*t + 10 + (j - (12*t + 23)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u6 {j : ℕ} (h1 : 14*t + 27 ≤ j) (h2 : j ≤ 16*t + 29) : U t j = 10*t + 20 - (j - (14*t + 27)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u7 {j : ℕ} (h1 : 16*t + 30 ≤ j) (h2 : j ≤ 20*t + 38) : U t j = 1 + (j - (16*t + 30)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u8 {j : ℕ} (h1 : 20*t + 39 ≤ j) (h2 : j ≤ 24*t + 45) : U t j = 16*t + 32 + 2 * (j - (20*t + 39)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u9 {j : ℕ} (h1 : 24*t + 46 ≤ j) (h2 : j ≤ 24*t + 46) : U t j = 24*t + 46 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem ve0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 4*t + 8) : V t b = 16*t + 30 + (b - (1)) := by
  unfold V; rw [ite_eq_left p, ite_eq_left h2]
theorem ve1 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 9 ≤ b) (h2 : b ≤ 6*t + 12) : V t b = 12*t + 23 + (b - (4*t + 10)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem ve2 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 13 ≤ b) (h2 : b ≤ 8*t + 16) : V t b = 2*t + 5 + (8*t + 16 - b) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve3 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 17 ≤ b) (h2 : b ≤ 10*t + 20) : V t b = 14*t + 27 + (10*t + 20 - b) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve4 {b : ℕ} (p : b % 2 = 0) (h1 : 10*t + 21 ≤ b) (h2 : b ≤ 12*t + 22) : V t b = 4*t + 8 + (b - (10*t + 21)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve5 {b : ℕ} (p : b % 2 = 0) (h1 : 12*t + 23 ≤ b) (h2 : b ≤ 16*t + 30) : V t b = 1 + (b - (12*t + 24)) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve6 {b : ℕ} (p : b % 2 = 0) (h1 : 16*t + 31 ≤ b) (h2 : b ≤ 24*t + 44) : V t b = 20*t + 39 + (b - (16*t + 32)) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve7 {b : ℕ} (p : b % 2 = 0) (h1 : 24*t + 45 ≤ b) (h2 : b ≤ 24*t + 46) : V t b = 24*t + 46 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem vo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 4*t + 9) : V t b = 16*t + 30 + (b - (1)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem vo1 {b : ℕ} (p : b % 2 = 1) (h1 : 4*t + 10 ≤ b) (h2 : b ≤ 6*t + 13) : V t b = 12*t + 23 + (b - (4*t + 10)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo2 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 14 ≤ b) (h2 : b ≤ 8*t + 15) : V t b = 2*t + 5 + (8*t + 16 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo3 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 16 ≤ b) (h2 : b ≤ 8*t + 17) : V t b = 12*t + 22 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo4 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 18 ≤ b) (h2 : b ≤ 10*t + 19) : V t b = 14*t + 27 + (10*t + 20 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo5 {b : ℕ} (p : b % 2 = 1) (h1 : 10*t + 20 ≤ b) (h2 : b ≤ 12*t + 23) : V t b = 4*t + 8 + (b - (10*t + 21)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo6 {b : ℕ} (p : b % 2 = 1) (h1 : 12*t + 24 ≤ b) (h2 : b ≤ 24*t + 45) : V t b = 6*t + 11 + (b - (12*t + 25)) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xe0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 8*t + 16) : H t b = 0 := by
  unfold H; rw [ite_eq_left p, ite_eq_left h2]
theorem xe1 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 17 ≤ b) (h2 : b ≤ 10*t + 20) : H t b = 2 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem xe2 {b : ℕ} (p : b % 2 = 0) (h1 : 10*t + 21 ≤ b) (h2 : b ≤ 12*t + 22) : H t b = 0 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe3 {b : ℕ} (p : b % 2 = 0) (h1 : 12*t + 23 ≤ b) (h2 : b ≤ 14*t + 26) : H t b = -1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe4 {b : ℕ} (p : b % 2 = 0) (h1 : 14*t + 27 ≤ b) (h2 : b ≤ 24*t + 46) : H t b = 1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 8*t + 15) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem xo1 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 16 ≤ b) (h2 : b ≤ 10*t + 19) : H t b = 2 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo2 {b : ℕ} (p : b % 2 = 1) (h1 : 10*t + 20 ≤ b) (h2 : b ≤ 12*t + 23) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo3 {b : ℕ} (p : b % 2 = 1) (h1 : 12*t + 24 ≤ b) (h2 : b ≤ 18*t + 33) : H t b = 1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo4 {b : ℕ} (p : b % 2 = 1) (h1 : 18*t + 34 ≤ b) (h2 : b ≤ 24*t + 45) : H t b = -1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem s0 {i : ℕ} (_ : 0 ≤ i) (h2 : i ≤ 6*t + 12) : S t i = (i - (0)) % 2 := by
  unfold S; rw [ite_eq_left h2]
theorem s1 {i : ℕ} (h1 : 6*t + 13 ≤ i) (h2 : i ≤ 10*t + 19) : S t i = 0 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem s2 {i : ℕ} (h1 : 10*t + 20 ≤ i) (h2 : i ≤ 12*t + 21) : S t i = (i - (10*t + 19)) % 2 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem vu {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 24*t + 45 + 1) : (1 ≤ U t j ∧ (j ≤ 24*t + 45 → U t j ≤ 24*t + 45)) ∧ V t (U t j) = j := by
  have hj : j ≤ 2*t + 4 ∨ (2*t + 4 < j ∧ j ≤ 4*t + 7) ∨ (4*t + 7 < j ∧ j ≤ 6*t + 10) ∨ (6*t + 10 < j ∧ j ≤ 12*t + 21) ∨ (12*t + 21 < j ∧ j ≤ 12*t + 22) ∨ (12*t + 22 < j ∧ j ≤ 14*t + 26) ∨ (14*t + 26 < j ∧ j ≤ 16*t + 29) ∨ (16*t + 29 < j ∧ j ≤ 20*t + 38) ∨ (20*t + 38 < j ∧ j ≤ 24*t + 45) ∨ (24*t + 45 < j ∧ j ≤ 24*t + 46) := by omega
  rcases hj with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj
  · rw [u0 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve5 (by omega) (by omega) (by omega)]; omega
  · rw [u1 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (8*t + 16 - (j - (2*t + 5))) with p | p
    · rw [ve2 p (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; omega
  · rw [u2 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (10*t + 21 + (j - (4*t + 8))) with p | p
    · rw [ve4 p (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega)]; omega
  · rw [u3 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo6 (by omega) (by omega) (by omega)]; omega
  · rw [u4 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo3 (by omega) (by omega) (by omega)]; omega
  · rw [u5 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (4*t + 10 + (j - (12*t + 23))) with p | p
    · rw [ve1 p (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; omega
  · rw [u6 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (10*t + 20 - (j - (14*t + 27))) with p | p
    · rw [ve3 p (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega)]; omega
  · rw [u7 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (1 + (j - (16*t + 30))) with p | p
    · rw [ve0 p (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega)]; omega
  · rw [u8 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve6 (by omega) (by omega) (by omega)]; omega
  · rw [u9 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve7 (by omega) (by omega) (by omega)]; omega

theorem uv {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 24*t + 45 + 1) : (1 ≤ V t b ∧ (b ≤ 24*t + 45 → V t b ≤ 24*t + 45)) ∧ U t (V t b) = b := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 4*t + 8 ∨ (4*t + 8 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 8*t + 16) ∨ (8*t + 16 < b ∧ b ≤ 10*t + 20) ∨ (10*t + 20 < b ∧ b ≤ 12*t + 22) ∨ (12*t + 22 < b ∧ b ≤ 16*t + 30) ∨ (16*t + 30 < b ∧ b ≤ 24*t + 44) ∨ (24*t + 44 < b ∧ b ≤ 24*t + 46) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u7 (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u6 (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
    · rw [ve6 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u8 (by omega) (by omega)]; omega
    · rw [ve7 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u9 (by omega) (by omega)]; omega
  · have hb : b ≤ 4*t + 9 ∨ (4*t + 9 < b ∧ b ≤ 6*t + 13) ∨ (6*t + 13 < b ∧ b ≤ 8*t + 15) ∨ (8*t + 15 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 10*t + 19) ∨ (10*t + 19 < b ∧ b ≤ 12*t + 23) ∨ (12*t + 23 < b ∧ b ≤ 24*t + 46) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u7 (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u4 (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u6 (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega

theorem stepA {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 24*t + 45 + 1) (hv : V t b < V t (24*t + 47 - b)) :
    (H t (24*t + 47 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 4*t + 8 ∨ (4*t + 8 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 8*t + 16) ∨ (8*t + 16 < b ∧ b ≤ 10*t + 20) ∨ (10*t + 20 < b ∧ b ≤ 12*t + 22) ∨ (12*t + 22 < b ∧ b ≤ 14*t + 26) ∨ (14*t + 26 < b ∧ b ≤ 16*t + 29) ∨ (16*t + 29 < b ∧ b ≤ 16*t + 30) ∨ (16*t + 30 < b ∧ b ≤ 18*t + 33) ∨ (18*t + 33 < b ∧ b ≤ 20*t + 37) ∨ (20*t + 37 < b ∧ b ≤ 24*t + 44) ∨ (24*t + 44 < b ∧ b ≤ 24*t + 46) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve6 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [ve6 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [ve6 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [ve7 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 2 ∨ (2 < b ∧ b ≤ 4*t + 9) ∨ (4*t + 9 < b ∧ b ≤ 6*t + 13) ∨ (6*t + 13 < b ∧ b ≤ 8*t + 15) ∨ (8*t + 15 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 10*t + 19) ∨ (10*t + 19 < b ∧ b ≤ 12*t + 23) ∨ (12*t + 23 < b ∧ b ≤ 14*t + 26) ∨ (14*t + 26 < b ∧ b ≤ 16*t + 30) ∨ (16*t + 30 < b ∧ b ≤ 18*t + 33) ∨ (18*t + 33 < b ∧ b ≤ 20*t + 38) ∨ (20*t + 38 < b ∧ b ≤ 24*t + 46) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), ve7 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), ve6 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve6 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve6 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega

theorem stepB {b : ℕ} (h1 : 2 ≤ b) (h2 : b ≤ 24*t + 45 + 1) (hv : V t b < V t (24*t + 48 - b)) :
    (H t (24*t + 48 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 3 ∨ (3 < b ∧ b ≤ 4*t + 8) ∨ (4*t + 8 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 8*t + 16) ∨ (8*t + 16 < b ∧ b ≤ 10*t + 20) ∨ (10*t + 20 < b ∧ b ≤ 12*t + 22) ∨ (12*t + 22 < b ∧ b ≤ 12*t + 25) ∨ (12*t + 25 < b ∧ b ≤ 14*t + 26) ∨ (14*t + 26 < b ∧ b ≤ 16*t + 30) ∨ (16*t + 30 < b ∧ b ≤ 18*t + 35) ∨ (18*t + 35 < b ∧ b ≤ 20*t + 39) ∨ (20*t + 39 < b ∧ b ≤ 24*t + 44) ∨ (24*t + 44 < b ∧ b ≤ 24*t + 46) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), ve7 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve0 p (by omega) (by omega), ve6 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve6 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve6 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve6 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [ve6 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [ve6 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [ve7 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 4*t + 9 ∨ (4*t + 9 < b ∧ b ≤ 6*t + 13) ∨ (6*t + 13 < b ∧ b ≤ 8*t + 15) ∨ (8*t + 15 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 10*t + 19) ∨ (10*t + 19 < b ∧ b ≤ 12*t + 23) ∨ (12*t + 23 < b ∧ b ≤ 14*t + 28) ∨ (14*t + 28 < b ∧ b ≤ 16*t + 30) ∨ (16*t + 30 < b ∧ b ≤ 16*t + 32) ∨ (16*t + 32 < b ∧ b ≤ 18*t + 33) ∨ (18*t + 33 < b ∧ b ≤ 20*t + 38) ∨ (20*t + 38 < b ∧ b ≤ 24*t + 46) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega

theorem states {i : ℕ} (h1 : 1 ≤ i) (h2 : 2 * i + 3 ≤ 24*t + 45) :
    ((H t (24*t + 46 - i) % 3 = 1 ∨ H t (2 + i) % 3 = 1) ∧ S t (i - 1) ≠ 2 ∧ S t i = 0) ∨
    (H t (24*t + 46 - i) % 3 ≠ 1 ∧ H t (2 + i) % 3 ≠ 1 ∧ S t i = (S t (i - 1) + 1) % 3) := by
  rcases Nat.mod_two_eq_zero_or_one i with p | p
  · have hi : i ≤ 6*t + 12 ∨ (6*t + 12 < i ∧ i ≤ 8*t + 14) ∨ (8*t + 14 < i ∧ i ≤ 10*t + 18) ∨ (10*t + 18 < i ∧ i ≤ 10*t + 20) ∨ (10*t + 20 < i ∧ i ≤ 12*t + 21) := by omega
    rcases hi with hi | hi | hi | hi | hi
    · rw [xe4 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe4 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe4 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe3 (by omega) (by omega) (by omega), xe2 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe3 (by omega) (by omega) (by omega), xe2 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega
  · have hi : i ≤ 6*t + 12 ∨ (6*t + 12 < i ∧ i ≤ 6*t + 13) ∨ (6*t + 13 < i ∧ i ≤ 8*t + 13) ∨ (8*t + 13 < i ∧ i ≤ 10*t + 17) ∨ (10*t + 17 < i ∧ i ≤ 10*t + 19) ∨ (10*t + 19 < i ∧ i ≤ 12*t + 21) := by omega
    rcases hi with hi | hi | hi | hi | hi | hi
    · rw [xo4 (by omega) (by omega) (by omega), xo0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo0 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo0 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo2 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo2 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega

theorem sums {s : ℕ} (h1 : 3 ≤ s) (h2 : s < 2 * (24*t + 45) + (24*t + 45) % 2)
    (h3 : s ≤ 24*t + 45 ∧ s % 2 = (24*t + 45) % 2 ∨ 24*t + 45 < s ∧ s % 2 ≠ (24*t + 45) % 2) :
    ∃ j, 1 ≤ j ∧ j ≤ 24*t + 45 ∧ U t j + U t (j + 1) = s := by
  have h4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · have hs : s ≤ 24*t + 48 ∨ (24*t + 48 < s ∧ s ≤ 48*t + 88) := by omega
    rcases hs with hs | hs
    · refine ⟨6*t + 10, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨6*t + 11 + (s - (24*t + 52)) / 4, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u3 (by omega) (by omega)]; omega
  · have hs : s ≤ 8*t + 17 ∨ (8*t + 17 < s ∧ s ≤ 12*t + 25) ∨ (12*t + 25 < s ∧ s ≤ 16*t + 29) ∨ (16*t + 29 < s ∧ s ≤ 16*t + 33) ∨ (16*t + 33 < s ∧ s ≤ 20*t + 37) ∨ (20*t + 37 < s ∧ s ≤ 20*t + 41) ∨ (20*t + 41 < s ∧ s ≤ 24*t + 45) := by omega
    rcases hs with hs | hs | hs | hs | hs | hs | hs
    · refine ⟨16*t + 30 + (s - (3)) / 2, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨12*t + 23 + (s - (8*t + 21)) / 2, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨2*t + 5 + (16*t + 31 - s) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨14*t + 26, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨14*t + 27 + (20*t + 39 - s) / 2, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨20*t + 38, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u8 (by omega) (by omega)]; omega
    · refine ⟨4*t + 8 + (s - (20*t + 43)) / 2, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
  · have hs : s ≤ 24*t + 46 ∨ (24*t + 46 < s ∧ s ≤ 32*t + 58) ∨ (32*t + 58 < s ∧ s ≤ 32*t + 62) ∨ (32*t + 62 < s ∧ s ≤ 48*t + 86) ∨ (48*t + 86 < s ∧ s ≤ 48*t + 90) := by omega
    rcases hs with hs | hs | hs | hs | hs
    · refine ⟨2*t + 4, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨1 + (s - (24*t + 50)) / 4, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u0 (by omega) (by omega)]; omega
    · refine ⟨12*t + 21, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨20*t + 39 + (s - (32*t + 66)) / 4, by omega, by omega, ?_⟩; rw [u8 (by omega) (by omega), u8 (by omega) (by omega)]; omega
    · refine ⟨24*t + 45, by omega, by omega, ?_⟩; rw [u8 (by omega) (by omega), u9 (by omega) (by omega)]; omega
  · have hs : s ≤ 8*t + 15 ∨ (8*t + 15 < s ∧ s ≤ 8*t + 19) ∨ (8*t + 19 < s ∧ s ≤ 12*t + 23) ∨ (12*t + 23 < s ∧ s ≤ 12*t + 27) ∨ (12*t + 27 < s ∧ s ≤ 16*t + 31) ∨ (16*t + 31 < s ∧ s ≤ 16*t + 35) ∨ (16*t + 35 < s ∧ s ≤ 20*t + 39) ∨ (20*t + 39 < s ∧ s ≤ 24*t + 43) := by omega
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs
    · refine ⟨16*t + 30 + (s - (3)) / 2, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨16*t + 29, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨12*t + 23 + (s - (8*t + 21)) / 2, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨12*t + 22, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨2*t + 5 + (16*t + 31 - s) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨4*t + 7, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨14*t + 27 + (20*t + 39 - s) / 2, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨4*t + 8 + (s - (20*t + 43)) / 2, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega

end

def order (t : ℕ) : Ord (24*t + 45) where
  u := U t
  v := V t
  u_mem j h1 h2 := ⟨(vu h1 (by omega)).1.1, (vu h1 (by omega)).1.2 h2⟩
  v_mem b h1 h2 := ⟨(uv h1 (by omega)).1.1, (uv h1 (by omega)).1.2 h2⟩
  vu j h1 h2 := (vu h1 (by omega)).2
  uv b h1 h2 := (uv h1 (by omega)).2
  u_top := by rw [u9 (by omega) (by omega)]
  v_top := by rw [ve7 (by omega) (by omega) (by omega)]

def good (t : ℕ) : (order t).Good where
  H := H t
  st := S t
  step b b' h1 h2 h1' h2' hs hv := by
    rcases hs with hs | hs
    · obtain rfl : b' = 24*t + 47 - b := by omega
      exact stepA (by omega) h2 hv
    · obtain rfl : b' = 24*t + 48 - b := by omega
      exact stepB (by omega) h2 hv
  H1 := by rw [xo0 (by omega) (by omega) (by omega)]; rfl
  Hz := by
    have e : (24*t + 45 + 3) / 2 = 12*t + 24 := by omega
    rw [e, xe3 (by omega) (by omega) (by omega)]; rfl
  vz := by
    have e : (24*t + 45 + 3) / 2 = 12*t + 24 := by omega
    rw [e]; refine (ve5 (by omega) (by omega) (by omega)).trans ?_; omega
  h3 := by omega
  st0 := by rw [s0 (by omega) (by omega)]
  st_step i h1 h2 := states h1 h2
  st_last := by
    have e : (24*t + 45 - 3) / 2 = 12*t + 21 := by omega
    left; refine ⟨by omega, ?_⟩; rw [e, s2 (by omega) (by omega)]; omega
  sums s h1 h2 h3 := sums h1 h2 h3

theorem covers (t : ℕ) : Covers (4 * (24*t + 45) + 5) := (order t).covers (good t)

end DudeneyRoundTable.Odd05
