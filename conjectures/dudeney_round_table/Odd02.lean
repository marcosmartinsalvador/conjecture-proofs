import conjectures.dudeney_round_table.OddDone

/-! The blocks for `h = 16*t + 41` stand in this order: [8*t + 22 .. 12*t + 30, step 2] [4*t + 11 .. 6*t + 16] [2*t + 5 .. 1] [4*t + 10 .. 2*t + 6] [10*t + 27 .. 16*t + 41, step 2] [8*t + 21 .. 10*t + 25, step 2] [6*t + 17 .. 8*t + 20] [12*t + 32 .. 16*t + 40, step 2].
Written by `scripts/lean/lean.py`. -/

namespace DudeneyRoundTable.Odd02

def U (t j : ℕ) : ℕ :=
  if j ≤ 2*t + 5 then 8*t + 22 + 2 * (j - (1))
  else if j ≤ 4*t + 11 then 4*t + 11 + (j - (2*t + 6))
  else if j ≤ 6*t + 16 then 2*t + 5 - (j - (4*t + 12))
  else if j ≤ 8*t + 21 then 4*t + 10 - (j - (6*t + 17))
  else if j ≤ 11*t + 29 then 10*t + 27 + 2 * (j - (8*t + 22))
  else if j ≤ 12*t + 32 then 8*t + 21 + 2 * (j - (11*t + 30))
  else if j ≤ 14*t + 36 then 6*t + 17 + (j - (12*t + 33))
  else if j ≤ 16*t + 41 then 12*t + 32 + 2 * (j - (14*t + 37))
  else 16*t + 41 + 1

def V (t b : ℕ) : ℕ :=
  if b % 2 = 0 then
    if b ≤ 2*t + 4 then 4*t + 12 + (2*t + 5 - b)
    else if b ≤ 4*t + 10 then 6*t + 17 + (4*t + 10 - b)
    else if b ≤ 6*t + 16 then 2*t + 6 + (b - (4*t + 11))
    else if b ≤ 8*t + 20 then 12*t + 33 + (b - (6*t + 17))
    else if b ≤ 12*t + 30 then 1 + (b - (8*t + 22)) / 2
    else if b ≤ 16*t + 40 then 14*t + 37 + (b - (12*t + 32)) / 2
    else 16*t + 42
  else
    if b ≤ 2*t + 5 then 4*t + 12 + (2*t + 5 - b)
    else if b ≤ 4*t + 9 then 6*t + 17 + (4*t + 10 - b)
    else if b ≤ 6*t + 15 then 2*t + 6 + (b - (4*t + 11))
    else if b ≤ 8*t + 19 then 12*t + 33 + (b - (6*t + 17))
    else if b ≤ 10*t + 25 then 11*t + 30 + (b - (8*t + 21)) / 2
    else 8*t + 22 + (b - (10*t + 27)) / 2

def H (t b : ℕ) : ℤ :=
  if b % 2 = 0 then
    if b ≤ 6*t + 16 then 0
    else if b ≤ 8*t + 20 then 2
    else if b ≤ 8*t + 22 then -1
    else if b ≤ 10*t + 26 then 1
    else if b ≤ 12*t + 30 then -1
    else 1
  else
    if b ≤ 6*t + 15 then 0
    else if b ≤ 8*t + 19 then 2
    else if b ≤ 8*t + 21 then 0
    else 1

def S (t i : ℕ) : ℕ :=
  if i ≤ 4*t + 11 then 0
  else if i ≤ 6*t + 15 then (i - (4*t + 11)) % 2
  else 0

section
variable {t : ℕ}

theorem u0 {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2*t + 5) : U t j = 8*t + 22 + 2 * (j - (1)) := by
  unfold U; rw [ite_eq_left h2]
theorem u1 {j : ℕ} (h1 : 2*t + 6 ≤ j) (h2 : j ≤ 4*t + 11) : U t j = 4*t + 11 + (j - (2*t + 6)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem u2 {j : ℕ} (h1 : 4*t + 12 ≤ j) (h2 : j ≤ 6*t + 16) : U t j = 2*t + 5 - (j - (4*t + 12)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u3 {j : ℕ} (h1 : 6*t + 17 ≤ j) (h2 : j ≤ 8*t + 21) : U t j = 4*t + 10 - (j - (6*t + 17)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u4 {j : ℕ} (h1 : 8*t + 22 ≤ j) (h2 : j ≤ 11*t + 29) : U t j = 10*t + 27 + 2 * (j - (8*t + 22)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u5 {j : ℕ} (h1 : 11*t + 30 ≤ j) (h2 : j ≤ 12*t + 32) : U t j = 8*t + 21 + 2 * (j - (11*t + 30)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u6 {j : ℕ} (h1 : 12*t + 33 ≤ j) (h2 : j ≤ 14*t + 36) : U t j = 6*t + 17 + (j - (12*t + 33)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u7 {j : ℕ} (h1 : 14*t + 37 ≤ j) (h2 : j ≤ 16*t + 41) : U t j = 12*t + 32 + 2 * (j - (14*t + 37)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u8 {j : ℕ} (h1 : 16*t + 42 ≤ j) (h2 : j ≤ 16*t + 42) : U t j = 16*t + 42 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem ve0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 4) : V t b = 4*t + 12 + (2*t + 5 - b) := by
  unfold V; rw [ite_eq_left p, ite_eq_left h2]
theorem ve1 {b : ℕ} (p : b % 2 = 0) (h1 : 2*t + 5 ≤ b) (h2 : b ≤ 4*t + 10) : V t b = 6*t + 17 + (4*t + 10 - b) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem ve2 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 11 ≤ b) (h2 : b ≤ 6*t + 16) : V t b = 2*t + 6 + (b - (4*t + 11)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve3 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 17 ≤ b) (h2 : b ≤ 8*t + 20) : V t b = 12*t + 33 + (b - (6*t + 17)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve4 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 21 ≤ b) (h2 : b ≤ 12*t + 30) : V t b = 1 + (b - (8*t + 22)) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve5 {b : ℕ} (p : b % 2 = 0) (h1 : 12*t + 31 ≤ b) (h2 : b ≤ 16*t + 40) : V t b = 14*t + 37 + (b - (12*t + 32)) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve6 {b : ℕ} (p : b % 2 = 0) (h1 : 16*t + 41 ≤ b) (h2 : b ≤ 16*t + 42) : V t b = 16*t + 42 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem vo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 5) : V t b = 4*t + 12 + (2*t + 5 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem vo1 {b : ℕ} (p : b % 2 = 1) (h1 : 2*t + 6 ≤ b) (h2 : b ≤ 4*t + 9) : V t b = 6*t + 17 + (4*t + 10 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo2 {b : ℕ} (p : b % 2 = 1) (h1 : 4*t + 10 ≤ b) (h2 : b ≤ 6*t + 15) : V t b = 2*t + 6 + (b - (4*t + 11)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo3 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 16 ≤ b) (h2 : b ≤ 8*t + 19) : V t b = 12*t + 33 + (b - (6*t + 17)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo4 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 20 ≤ b) (h2 : b ≤ 10*t + 25) : V t b = 11*t + 30 + (b - (8*t + 21)) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo5 {b : ℕ} (p : b % 2 = 1) (h1 : 10*t + 26 ≤ b) (h2 : b ≤ 16*t + 41) : V t b = 8*t + 22 + (b - (10*t + 27)) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xe0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 6*t + 16) : H t b = 0 := by
  unfold H; rw [ite_eq_left p, ite_eq_left h2]
theorem xe1 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 17 ≤ b) (h2 : b ≤ 8*t + 20) : H t b = 2 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem xe2 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 21 ≤ b) (h2 : b ≤ 8*t + 22) : H t b = -1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe3 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 23 ≤ b) (h2 : b ≤ 10*t + 26) : H t b = 1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe4 {b : ℕ} (p : b % 2 = 0) (h1 : 10*t + 27 ≤ b) (h2 : b ≤ 12*t + 30) : H t b = -1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe5 {b : ℕ} (p : b % 2 = 0) (h1 : 12*t + 31 ≤ b) (h2 : b ≤ 16*t + 42) : H t b = 1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 6*t + 15) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem xo1 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 16 ≤ b) (h2 : b ≤ 8*t + 19) : H t b = 2 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo2 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 20 ≤ b) (h2 : b ≤ 8*t + 21) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo3 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 22 ≤ b) (h2 : b ≤ 16*t + 41) : H t b = 1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem s0 {i : ℕ} (_ : 0 ≤ i) (h2 : i ≤ 4*t + 11) : S t i = 0 := by
  unfold S; rw [ite_eq_left h2]
theorem s1 {i : ℕ} (h1 : 4*t + 12 ≤ i) (h2 : i ≤ 6*t + 15) : S t i = (i - (4*t + 11)) % 2 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem s2 {i : ℕ} (h1 : 6*t + 16 ≤ i) (h2 : i ≤ 8*t + 19) : S t i = 0 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem vu {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 16*t + 41 + 1) : (1 ≤ U t j ∧ (j ≤ 16*t + 41 → U t j ≤ 16*t + 41)) ∧ V t (U t j) = j := by
  have hj : j ≤ 2*t + 5 ∨ (2*t + 5 < j ∧ j ≤ 4*t + 11) ∨ (4*t + 11 < j ∧ j ≤ 6*t + 16) ∨ (6*t + 16 < j ∧ j ≤ 8*t + 21) ∨ (8*t + 21 < j ∧ j ≤ 11*t + 29) ∨ (11*t + 29 < j ∧ j ≤ 12*t + 32) ∨ (12*t + 32 < j ∧ j ≤ 14*t + 36) ∨ (14*t + 36 < j ∧ j ≤ 16*t + 41) ∨ (16*t + 41 < j ∧ j ≤ 16*t + 42) := by omega
  rcases hj with hj | hj | hj | hj | hj | hj | hj | hj | hj
  · rw [u0 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve4 (by omega) (by omega) (by omega)]; omega
  · rw [u1 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (4*t + 11 + (j - (2*t + 6))) with p | p
    · rw [ve2 p (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; omega
  · rw [u2 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (2*t + 5 - (j - (4*t + 12))) with p | p
    · rw [ve0 p (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega)]; omega
  · rw [u3 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (4*t + 10 - (j - (6*t + 17))) with p | p
    · rw [ve1 p (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; omega
  · rw [u4 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo5 (by omega) (by omega) (by omega)]; omega
  · rw [u5 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo4 (by omega) (by omega) (by omega)]; omega
  · rw [u6 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (6*t + 17 + (j - (12*t + 33))) with p | p
    · rw [ve3 p (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; omega
  · rw [u7 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve5 (by omega) (by omega) (by omega)]; omega
  · rw [u8 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve6 (by omega) (by omega) (by omega)]; omega

theorem uv {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 16*t + 41 + 1) : (1 ≤ V t b ∧ (b ≤ 16*t + 41 → V t b ≤ 16*t + 41)) ∧ U t (V t b) = b := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 2*t + 4 ∨ (2*t + 4 < b ∧ b ≤ 4*t + 10) ∨ (4*t + 10 < b ∧ b ≤ 6*t + 16) ∨ (6*t + 16 < b ∧ b ≤ 8*t + 20) ∨ (8*t + 20 < b ∧ b ≤ 12*t + 30) ∨ (12*t + 30 < b ∧ b ≤ 16*t + 40) ∨ (16*t + 40 < b ∧ b ≤ 16*t + 42) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u6 (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u7 (by omega) (by omega)]; omega
    · rw [ve6 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u8 (by omega) (by omega)]; omega
  · have hb : b ≤ 2*t + 5 ∨ (2*t + 5 < b ∧ b ≤ 4*t + 9) ∨ (4*t + 9 < b ∧ b ≤ 6*t + 15) ∨ (6*t + 15 < b ∧ b ≤ 8*t + 19) ∨ (8*t + 19 < b ∧ b ≤ 10*t + 25) ∨ (10*t + 25 < b ∧ b ≤ 16*t + 42) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u6 (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u4 (by omega) (by omega)]; omega

theorem stepA {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 16*t + 41 + 1) (hv : V t b < V t (16*t + 43 - b)) :
    (H t (16*t + 43 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 2*t + 4 ∨ (2*t + 4 < b ∧ b ≤ 4*t + 10) ∨ (4*t + 10 < b ∧ b ≤ 6*t + 16) ∨ (6*t + 16 < b ∧ b ≤ 8*t + 20) ∨ (8*t + 20 < b ∧ b ≤ 8*t + 22) ∨ (8*t + 22 < b ∧ b ≤ 10*t + 26) ∨ (10*t + 26 < b ∧ b ≤ 12*t + 30) ∨ (12*t + 30 < b ∧ b ≤ 12*t + 33) ∨ (12*t + 33 < b ∧ b ≤ 14*t + 37) ∨ (14*t + 37 < b ∧ b ≤ 16*t + 40) ∨ (16*t + 40 < b ∧ b ≤ 16*t + 42) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [ve6 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 2 ∨ (2 < b ∧ b ≤ 2*t + 5) ∨ (2*t + 5 < b ∧ b ≤ 4*t + 9) ∨ (4*t + 9 < b ∧ b ≤ 4*t + 12) ∨ (4*t + 12 < b ∧ b ≤ 6*t + 15) ∨ (6*t + 15 < b ∧ b ≤ 8*t + 19) ∨ (8*t + 19 < b ∧ b ≤ 8*t + 21) ∨ (8*t + 21 < b ∧ b ≤ 10*t + 25) ∨ (10*t + 25 < b ∧ b ≤ 12*t + 32) ∨ (12*t + 32 < b ∧ b ≤ 14*t + 38) ∨ (14*t + 38 < b ∧ b ≤ 16*t + 42) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), ve6 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega

theorem stepB {b : ℕ} (h1 : 2 ≤ b) (h2 : b ≤ 16*t + 41 + 1) (hv : V t b < V t (16*t + 44 - b)) :
    (H t (16*t + 44 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 3 ∨ (3 < b ∧ b ≤ 2*t + 4) ∨ (2*t + 4 < b ∧ b ≤ 4*t + 10) ∨ (4*t + 10 < b ∧ b ≤ 4*t + 13) ∨ (4*t + 13 < b ∧ b ≤ 6*t + 16) ∨ (6*t + 16 < b ∧ b ≤ 8*t + 20) ∨ (8*t + 20 < b ∧ b ≤ 8*t + 22) ∨ (8*t + 22 < b ∧ b ≤ 10*t + 26) ∨ (10*t + 26 < b ∧ b ≤ 12*t + 30) ∨ (12*t + 30 < b ∧ b ≤ 12*t + 33) ∨ (12*t + 33 < b ∧ b ≤ 14*t + 39) ∨ (14*t + 39 < b ∧ b ≤ 16*t + 40) ∨ (16*t + 40 < b ∧ b ≤ 16*t + 42) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), ve6 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [ve0 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [ve6 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 2*t + 5 ∨ (2*t + 5 < b ∧ b ≤ 4*t + 9) ∨ (4*t + 9 < b ∧ b ≤ 6*t + 15) ∨ (6*t + 15 < b ∧ b ≤ 6*t + 18) ∨ (6*t + 18 < b ∧ b ≤ 8*t + 19) ∨ (8*t + 19 < b ∧ b ≤ 8*t + 21) ∨ (8*t + 21 < b ∧ b ≤ 8*t + 24) ∨ (8*t + 24 < b ∧ b ≤ 10*t + 25) ∨ (10*t + 25 < b ∧ b ≤ 10*t + 28) ∨ (10*t + 28 < b ∧ b ≤ 12*t + 34) ∨ (12*t + 34 < b ∧ b ≤ 14*t + 38) ∨ (14*t + 38 < b ∧ b ≤ 16*t + 42) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega

theorem states {i : ℕ} (h1 : 1 ≤ i) (h2 : 2 * i + 3 ≤ 16*t + 41) :
    ((H t (16*t + 42 - i) % 3 = 1 ∨ H t (2 + i) % 3 = 1) ∧ S t (i - 1) ≠ 2 ∧ S t i = 0) ∨
    (H t (16*t + 42 - i) % 3 ≠ 1 ∧ H t (2 + i) % 3 ≠ 1 ∧ S t i = (S t (i - 1) + 1) % 3) := by
  rcases Nat.mod_two_eq_zero_or_one i with p | p
  · have hi : i ≤ 4*t + 11 ∨ (4*t + 11 < i ∧ i ≤ 4*t + 12) ∨ (4*t + 12 < i ∧ i ≤ 6*t + 14) ∨ (6*t + 14 < i ∧ i ≤ 6*t + 16) ∨ (6*t + 16 < i ∧ i ≤ 8*t + 19) := by omega
    rcases hi with hi | hi | hi | hi | hi
    · rw [xe5 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe4 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe4 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe3 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe3 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega
  · have hi : i ≤ 4*t + 11 ∨ (4*t + 11 < i ∧ i ≤ 6*t + 13) ∨ (6*t + 13 < i ∧ i ≤ 6*t + 15) ∨ (6*t + 15 < i ∧ i ≤ 8*t + 17) ∨ (8*t + 17 < i ∧ i ≤ 8*t + 19) := by omega
    rcases hi with hi | hi | hi | hi | hi
    · rw [xo3 (by omega) (by omega) (by omega), xo0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo0 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo2 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega

theorem sums {s : ℕ} (h1 : 3 ≤ s) (h2 : s < 2 * (16*t + 41) + (16*t + 41) % 2)
    (h3 : s ≤ 16*t + 41 ∧ s % 2 = (16*t + 41) % 2 ∨ 16*t + 41 < s ∧ s % 2 ≠ (16*t + 41) % 2) :
    ∃ j, 1 ≤ j ∧ j ≤ 16*t + 41 ∧ U t j + U t (j + 1) = s := by
  have h4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · have hs : s ≤ 20*t + 48 ∨ (20*t + 48 < s ∧ s ≤ 20*t + 52) ∨ (20*t + 52 < s ∧ s ≤ 32*t + 80) := by omega
    rcases hs with hs | hs | hs
    · refine ⟨11*t + 30 + (s - (16*t + 44)) / 4, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨14*t + 36, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨8*t + 22 + (s - (20*t + 56)) / 4, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u4 (by omega) (by omega)]; omega
  · have hs : s ≤ 4*t + 9 ∨ (4*t + 9 < s ∧ s ≤ 8*t + 17) ∨ (8*t + 17 < s ∧ s ≤ 8*t + 21) ∨ (8*t + 21 < s ∧ s ≤ 12*t + 29) ∨ (12*t + 29 < s ∧ s ≤ 12*t + 33) ∨ (12*t + 33 < s ∧ s ≤ 16*t + 37) ∨ (16*t + 37 < s ∧ s ≤ 16*t + 41) := by omega
    rcases hs with hs | hs | hs | hs | hs | hs | hs
    · refine ⟨4*t + 12 + (4*t + 9 - s) / 2, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨6*t + 17 + (8*t + 19 - s) / 2, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨4*t + 11, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨2*t + 6 + (s - (8*t + 23)) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨8*t + 21, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨12*t + 33 + (s - (12*t + 35)) / 2, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨2*t + 5, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u1 (by omega) (by omega)]; omega
  · have hs : s ≤ 16*t + 42 ∨ (16*t + 42 < s ∧ s ≤ 24*t + 58) ∨ (24*t + 58 < s ∧ s ≤ 24*t + 62) ∨ (24*t + 62 < s ∧ s ≤ 32*t + 78) ∨ (32*t + 78 < s ∧ s ≤ 32*t + 82) := by omega
    rcases hs with hs | hs | hs | hs | hs
    · refine ⟨12*t + 32, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨1 + (s - (16*t + 46)) / 4, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u0 (by omega) (by omega)]; omega
    · refine ⟨11*t + 29, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨14*t + 37 + (s - (24*t + 66)) / 4, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨16*t + 41, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u8 (by omega) (by omega)]; omega
  · have hs : s ≤ 4*t + 7 ∨ (4*t + 7 < s ∧ s ≤ 4*t + 11) ∨ (4*t + 11 < s ∧ s ≤ 8*t + 19) ∨ (8*t + 19 < s ∧ s ≤ 12*t + 31) ∨ (12*t + 31 < s ∧ s ≤ 16*t + 39) := by omega
    rcases hs with hs | hs | hs | hs | hs
    · refine ⟨4*t + 12 + (4*t + 9 - s) / 2, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨6*t + 16, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨6*t + 17 + (8*t + 19 - s) / 2, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨2*t + 6 + (s - (8*t + 23)) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨12*t + 33 + (s - (12*t + 35)) / 2, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u6 (by omega) (by omega)]; omega

end

def order (t : ℕ) : Ord (16*t + 41) where
  u := U t
  v := V t
  u_mem j h1 h2 := ⟨(vu h1 (by omega)).1.1, (vu h1 (by omega)).1.2 h2⟩
  v_mem b h1 h2 := ⟨(uv h1 (by omega)).1.1, (uv h1 (by omega)).1.2 h2⟩
  vu j h1 h2 := (vu h1 (by omega)).2
  uv b h1 h2 := (uv h1 (by omega)).2
  u_top := by rw [u8 (by omega) (by omega)]
  v_top := by rw [ve6 (by omega) (by omega) (by omega)]

def good (t : ℕ) : (order t).Good where
  H := H t
  st := S t
  step b b' h1 h2 h1' h2' hs hv := by
    rcases hs with hs | hs
    · obtain rfl : b' = 16*t + 43 - b := by omega
      exact stepA (by omega) h2 hv
    · obtain rfl : b' = 16*t + 44 - b := by omega
      exact stepB (by omega) h2 hv
  H1 := by rw [xo0 (by omega) (by omega) (by omega)]; rfl
  Hz := by
    have e : (16*t + 41 + 3) / 2 = 8*t + 22 := by omega
    rw [e, xe2 (by omega) (by omega) (by omega)]; rfl
  vz := by
    have e : (16*t + 41 + 3) / 2 = 8*t + 22 := by omega
    rw [e]; refine (ve4 (by omega) (by omega) (by omega)).trans ?_; omega
  h3 := by omega
  st0 := by rw [s0 (by omega) (by omega)]
  st_step i h1 h2 := states h1 h2
  st_last := by
    have e : (16*t + 41 - 3) / 2 = 8*t + 19 := by omega
    left; refine ⟨by omega, ?_⟩; rw [e, s2 (by omega) (by omega)]; omega
  sums s h1 h2 h3 := sums h1 h2 h3

theorem covers (t : ℕ) : Covers (4 * (16*t + 41) + 5) := (order t).covers (good t)

end DudeneyRoundTable.Odd02
