import conjectures.dudeney_round_table.OddDone

/-! The blocks for `h = 24*t + 16` stand in this order: 12*t + 9 [24*t + 16 .. 18*t + 14] [6*t + 5 .. 12*t + 7, step 2] [1 .. 6*t + 3, step 2] 18*t + 13 [6*t + 4 .. 2, step 2] [12*t + 8 .. 6*t + 6, step 2] [18*t + 12 .. 12*t + 10].
Written by `scripts/lean/lean.py`. -/

namespace DudeneyRoundTable.Odd11

def U (t j : ℕ) : ℕ :=
  if j ≤ 1 then 12*t + 9
  else if j ≤ 6*t + 4 then 24*t + 16 - (j - (2))
  else if j ≤ 9*t + 6 then 6*t + 5 + 2 * (j - (6*t + 5))
  else if j ≤ 12*t + 8 then 1 + 2 * (j - (9*t + 7))
  else if j ≤ 12*t + 9 then 18*t + 13
  else if j ≤ 15*t + 11 then 6*t + 4 - 2 * (j - (12*t + 10))
  else if j ≤ 18*t + 13 then 12*t + 8 - 2 * (j - (15*t + 12))
  else if j ≤ 24*t + 16 then 18*t + 12 - (j - (18*t + 14))
  else 24*t + 16 + 1

def V (t b : ℕ) : ℕ :=
  if b % 2 = 0 then
    if b ≤ 6*t + 4 then 12*t + 10 + (6*t + 4 - b) / 2
    else if b ≤ 12*t + 8 then 15*t + 12 + (12*t + 8 - b) / 2
    else if b ≤ 18*t + 12 then 18*t + 14 + (18*t + 12 - b)
    else 2 + (24*t + 16 - b)
  else
    if b ≤ 6*t + 3 then 9*t + 7 + (b - (1)) / 2
    else if b ≤ 12*t + 7 then 6*t + 5 + (b - (6*t + 5)) / 2
    else if b ≤ 12*t + 9 then 1
    else if b ≤ 18*t + 11 then 18*t + 14 + (18*t + 12 - b)
    else if b ≤ 18*t + 13 then 12*t + 9
    else if b ≤ 24*t + 15 then 2 + (24*t + 16 - b)
    else 24*t + 17

def H (t b : ℕ) : ℤ :=
  if b % 2 = 0 then
    if b ≤ 6*t + 4 then 0
    else if b ≤ 12*t + 8 then 2
    else if b ≤ 18*t + 12 then 3
    else -1
  else
    if b ≤ 6*t + 5 then 0
    else if b ≤ 12*t + 9 then 2
    else if b ≤ 18*t + 11 then 3
    else if b ≤ 18*t + 13 then 1
    else if b ≤ 24*t + 15 then -1
    else 1

def S (t i : ℕ) : ℕ :=
  if i ≤ 6*t + 3 then (i - (0)) % 3
  else (i - (6*t + 4)) % 3

section
variable {t : ℕ}

theorem u0 {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 1) : U t j = 12*t + 9 := by
  unfold U; rw [ite_eq_left h2]
theorem u1 {j : ℕ} (h1 : 2 ≤ j) (h2 : j ≤ 6*t + 4) : U t j = 24*t + 16 - (j - (2)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem u2 {j : ℕ} (h1 : 6*t + 5 ≤ j) (h2 : j ≤ 9*t + 6) : U t j = 6*t + 5 + 2 * (j - (6*t + 5)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u3 {j : ℕ} (h1 : 9*t + 7 ≤ j) (h2 : j ≤ 12*t + 8) : U t j = 1 + 2 * (j - (9*t + 7)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u4 {j : ℕ} (h1 : 12*t + 9 ≤ j) (h2 : j ≤ 12*t + 9) : U t j = 18*t + 13 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u5 {j : ℕ} (h1 : 12*t + 10 ≤ j) (h2 : j ≤ 15*t + 11) : U t j = 6*t + 4 - 2 * (j - (12*t + 10)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u6 {j : ℕ} (h1 : 15*t + 12 ≤ j) (h2 : j ≤ 18*t + 13) : U t j = 12*t + 8 - 2 * (j - (15*t + 12)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u7 {j : ℕ} (h1 : 18*t + 14 ≤ j) (h2 : j ≤ 24*t + 16) : U t j = 18*t + 12 - (j - (18*t + 14)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u8 {j : ℕ} (h1 : 24*t + 17 ≤ j) (h2 : j ≤ 24*t + 17) : U t j = 24*t + 17 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem ve0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 6*t + 4) : V t b = 12*t + 10 + (6*t + 4 - b) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_left h2]
theorem ve1 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 5 ≤ b) (h2 : b ≤ 12*t + 8) : V t b = 15*t + 12 + (12*t + 8 - b) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem ve2 {b : ℕ} (p : b % 2 = 0) (h1 : 12*t + 9 ≤ b) (h2 : b ≤ 18*t + 12) : V t b = 18*t + 14 + (18*t + 12 - b) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve3 {b : ℕ} (p : b % 2 = 0) (h1 : 18*t + 13 ≤ b) (h2 : b ≤ 24*t + 16) : V t b = 2 + (24*t + 16 - b) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem vo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 6*t + 3) : V t b = 9*t + 7 + (b - (1)) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem vo1 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 4 ≤ b) (h2 : b ≤ 12*t + 7) : V t b = 6*t + 5 + (b - (6*t + 5)) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo2 {b : ℕ} (p : b % 2 = 1) (h1 : 12*t + 8 ≤ b) (h2 : b ≤ 12*t + 9) : V t b = 1 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo3 {b : ℕ} (p : b % 2 = 1) (h1 : 12*t + 10 ≤ b) (h2 : b ≤ 18*t + 11) : V t b = 18*t + 14 + (18*t + 12 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo4 {b : ℕ} (p : b % 2 = 1) (h1 : 18*t + 12 ≤ b) (h2 : b ≤ 18*t + 13) : V t b = 12*t + 9 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo5 {b : ℕ} (p : b % 2 = 1) (h1 : 18*t + 14 ≤ b) (h2 : b ≤ 24*t + 15) : V t b = 2 + (24*t + 16 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo6 {b : ℕ} (p : b % 2 = 1) (h1 : 24*t + 16 ≤ b) (h2 : b ≤ 24*t + 17) : V t b = 24*t + 17 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xe0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 6*t + 4) : H t b = 0 := by
  unfold H; rw [ite_eq_left p, ite_eq_left h2]
theorem xe1 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 5 ≤ b) (h2 : b ≤ 12*t + 8) : H t b = 2 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem xe2 {b : ℕ} (p : b % 2 = 0) (h1 : 12*t + 9 ≤ b) (h2 : b ≤ 18*t + 12) : H t b = 3 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe3 {b : ℕ} (p : b % 2 = 0) (h1 : 18*t + 13 ≤ b) (h2 : b ≤ 24*t + 16) : H t b = -1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 6*t + 5) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem xo1 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 6 ≤ b) (h2 : b ≤ 12*t + 9) : H t b = 2 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo2 {b : ℕ} (p : b % 2 = 1) (h1 : 12*t + 10 ≤ b) (h2 : b ≤ 18*t + 11) : H t b = 3 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo3 {b : ℕ} (p : b % 2 = 1) (h1 : 18*t + 12 ≤ b) (h2 : b ≤ 18*t + 13) : H t b = 1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo4 {b : ℕ} (p : b % 2 = 1) (h1 : 18*t + 14 ≤ b) (h2 : b ≤ 24*t + 15) : H t b = -1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo5 {b : ℕ} (p : b % 2 = 1) (h1 : 24*t + 16 ≤ b) (h2 : b ≤ 24*t + 17) : H t b = 1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem s0 {i : ℕ} (_ : 0 ≤ i) (h2 : i ≤ 6*t + 3) : S t i = (i - (0)) % 3 := by
  unfold S; rw [ite_eq_left h2]
theorem s1 {i : ℕ} (h1 : 6*t + 4 ≤ i) (h2 : i ≤ 12*t + 6) : S t i = (i - (6*t + 4)) % 3 := by
  unfold S; rw [ite_eq_right (by omega)]

theorem vu {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 24*t + 16 + 1) : (1 ≤ U t j ∧ (j ≤ 24*t + 16 → U t j ≤ 24*t + 16)) ∧ V t (U t j) = j := by
  have hj : j ≤ 1 ∨ (1 < j ∧ j ≤ 6*t + 4) ∨ (6*t + 4 < j ∧ j ≤ 9*t + 6) ∨ (9*t + 6 < j ∧ j ≤ 12*t + 8) ∨ (12*t + 8 < j ∧ j ≤ 12*t + 9) ∨ (12*t + 9 < j ∧ j ≤ 15*t + 11) ∨ (15*t + 11 < j ∧ j ≤ 18*t + 13) ∨ (18*t + 13 < j ∧ j ≤ 24*t + 16) ∨ (24*t + 16 < j ∧ j ≤ 24*t + 17) := by omega
  rcases hj with hj | hj | hj | hj | hj | hj | hj | hj | hj
  · rw [u0 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo2 (by omega) (by omega) (by omega)]; omega
  · rw [u1 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (24*t + 16 - (j - (2))) with p | p
    · rw [ve3 p (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega)]; omega
  · rw [u2 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo1 (by omega) (by omega) (by omega)]; omega
  · rw [u3 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo0 (by omega) (by omega) (by omega)]; omega
  · rw [u4 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo4 (by omega) (by omega) (by omega)]; omega
  · rw [u5 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve0 (by omega) (by omega) (by omega)]; omega
  · rw [u6 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve1 (by omega) (by omega) (by omega)]; omega
  · rw [u7 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (18*t + 12 - (j - (18*t + 14))) with p | p
    · rw [ve2 p (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; omega
  · rw [u8 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo6 (by omega) (by omega) (by omega)]; omega

theorem uv {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 24*t + 16 + 1) : (1 ≤ V t b ∧ (b ≤ 24*t + 16 → V t b ≤ 24*t + 16)) ∧ U t (V t b) = b := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 6*t + 4 ∨ (6*t + 4 < b ∧ b ≤ 12*t + 8) ∨ (12*t + 8 < b ∧ b ≤ 18*t + 12) ∨ (18*t + 12 < b ∧ b ≤ 24*t + 17) := by omega
    rcases hb with hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u6 (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u7 (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
  · have hb : b ≤ 6*t + 3 ∨ (6*t + 3 < b ∧ b ≤ 12*t + 7) ∨ (12*t + 7 < b ∧ b ≤ 12*t + 9) ∨ (12*t + 9 < b ∧ b ≤ 18*t + 11) ∨ (18*t + 11 < b ∧ b ≤ 18*t + 13) ∨ (18*t + 13 < b ∧ b ≤ 24*t + 15) ∨ (24*t + 15 < b ∧ b ≤ 24*t + 17) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u7 (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u4 (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u8 (by omega) (by omega)]; omega

theorem stepA {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 24*t + 16 + 1) (hv : V t b < V t (24*t + 18 - b)) :
    (H t (24*t + 18 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 6*t + 4 ∨ (6*t + 4 < b ∧ b ≤ 12*t + 8) ∨ (12*t + 8 < b ∧ b ≤ 18*t + 12) ∨ (18*t + 12 < b ∧ b ≤ 24*t + 17) := by omega
    rcases hb with hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 2 ∨ (2 < b ∧ b ≤ 6*t + 3) ∨ (6*t + 3 < b ∧ b ≤ 6*t + 5) ∨ (6*t + 5 < b ∧ b ≤ 12*t + 7) ∨ (12*t + 7 < b ∧ b ≤ 12*t + 9) ∨ (12*t + 9 < b ∧ b ≤ 18*t + 11) ∨ (18*t + 11 < b ∧ b ≤ 18*t + 13) ∨ (18*t + 13 < b ∧ b ≤ 24*t + 15) ∨ (24*t + 15 < b ∧ b ≤ 24*t + 17) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo5 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo5 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega

theorem stepB {b : ℕ} (h1 : 2 ≤ b) (h2 : b ≤ 24*t + 16 + 1) (hv : V t b < V t (24*t + 19 - b)) :
    (H t (24*t + 19 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 3 ∨ (3 < b ∧ b ≤ 6*t + 4) ∨ (6*t + 4 < b ∧ b ≤ 6*t + 7) ∨ (6*t + 7 < b ∧ b ≤ 12*t + 8) ∨ (12*t + 8 < b ∧ b ≤ 12*t + 11) ∨ (12*t + 11 < b ∧ b ≤ 18*t + 12) ∨ (18*t + 12 < b ∧ b ≤ 18*t + 15) ∨ (18*t + 15 < b ∧ b ≤ 24*t + 17) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), vo6 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo5 (by omega) (by omega) (by omega)]; omega
    · rw [ve0 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 6*t + 3 ∨ (6*t + 3 < b ∧ b ≤ 6*t + 5) ∨ (6*t + 5 < b ∧ b ≤ 12*t + 7) ∨ (12*t + 7 < b ∧ b ≤ 12*t + 9) ∨ (12*t + 9 < b ∧ b ≤ 18*t + 11) ∨ (18*t + 11 < b ∧ b ≤ 18*t + 13) ∨ (18*t + 13 < b ∧ b ≤ 24*t + 15) ∨ (24*t + 15 < b ∧ b ≤ 24*t + 17) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [vo6 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo5 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega

theorem states {i : ℕ} (h1 : 1 ≤ i) (h2 : 2 * i + 3 ≤ 24*t + 16) :
    ((H t (24*t + 17 - i) % 3 = 1 ∨ H t (2 + i) % 3 = 1) ∧ S t (i - 1) ≠ 2 ∧ S t i = 0) ∨
    (H t (24*t + 17 - i) % 3 ≠ 1 ∧ H t (2 + i) % 3 ≠ 1 ∧ S t i = (S t (i - 1) + 1) % 3) := by
  rcases Nat.mod_two_eq_zero_or_one i with p | p
  · have hi : i ≤ 1 ∨ (1 < i ∧ i ≤ 6*t + 2) ∨ (6*t + 2 < i ∧ i ≤ 6*t + 4) ∨ (6*t + 4 < i ∧ i ≤ 12*t + 6) := by omega
    rcases hi with hi | hi | hi | hi
    · omega
    · rw [xo4 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo2 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
  · have hi : i ≤ 6*t + 3 ∨ (6*t + 3 < i ∧ i ≤ 12*t + 6) := by omega
    rcases hi with hi | hi
    · rw [xe3 (by omega) (by omega) (by omega), xo0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe2 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega

theorem sums {s : ℕ} (h1 : 3 ≤ s) (h2 : s < 2 * (24*t + 16) + (24*t + 16) % 2)
    (h3 : s ≤ 24*t + 16 ∧ s % 2 = (24*t + 16) % 2 ∨ 24*t + 16 < s ∧ s % 2 ≠ (24*t + 16) % 2) :
    ∃ j, 1 ≤ j ∧ j ≤ 24*t + 16 ∧ U t j + U t (j + 1) = s := by
  have h4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · have hs : s ≤ 12*t + 4 ∨ (12*t + 4 < s ∧ s ≤ 12*t + 8) ∨ (12*t + 8 < s ∧ s ≤ 24*t + 12) ∨ (24*t + 12 < s ∧ s ≤ 24*t + 16) := by omega
    rcases hs with hs | hs | hs | hs
    · refine ⟨9*t + 7 + (s - (4)) / 4, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨9*t + 6, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨6*t + 5 + (s - (12*t + 12)) / 4, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨12*t + 8, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u4 (by omega) (by omega)]; omega
  · have hs : s ≤ 24*t + 17 ∨ (24*t + 17 < s ∧ s ≤ 36*t + 21) ∨ (36*t + 21 < s ∧ s ≤ 36*t + 25) ∨ (36*t + 25 < s ∧ s ≤ 48*t + 29) := by omega
    rcases hs with hs | hs | hs | hs
    · refine ⟨12*t + 9, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨18*t + 14 + (36*t + 23 - s) / 2, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨1, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨2 + (48*t + 31 - s) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
  · have hs : s ≤ 12*t + 6 ∨ (12*t + 6 < s ∧ s ≤ 12*t + 10) ∨ (12*t + 10 < s ∧ s ≤ 24*t + 14) := by omega
    rcases hs with hs | hs | hs
    · refine ⟨12*t + 10 + (12*t + 6 - s) / 4, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨15*t + 11, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨15*t + 12 + (24*t + 14 - s) / 4, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u6 (by omega) (by omega)]; omega
  · have hs : s ≤ 24*t + 19 ∨ (24*t + 19 < s ∧ s ≤ 36*t + 23) ∨ (36*t + 23 < s ∧ s ≤ 36*t + 27) ∨ (36*t + 27 < s ∧ s ≤ 48*t + 31) := by omega
    rcases hs with hs | hs | hs | hs
    · refine ⟨6*t + 4, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨18*t + 14 + (36*t + 23 - s) / 2, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨24*t + 16, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u8 (by omega) (by omega)]; omega
    · refine ⟨2 + (48*t + 31 - s) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega

end

def order (t : ℕ) : Ord (24*t + 16) where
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
    · obtain rfl : b' = 24*t + 18 - b := by omega
      exact stepA (by omega) h2 hv
    · obtain rfl : b' = 24*t + 19 - b := by omega
      exact stepB (by omega) h2 hv
  H1 := by rw [xo0 (by omega) (by omega) (by omega)]; rfl
  Hz := by
    have e : (24*t + 16 + 3) / 2 = 12*t + 9 := by omega
    rw [e, xo1 (by omega) (by omega) (by omega)]; rfl
  vz := by
    have e : (24*t + 16 + 3) / 2 = 12*t + 9 := by omega
    rw [e]; refine (vo2 (by omega) (by omega) (by omega)).trans ?_; omega
  h3 := by omega
  st0 := by rw [s0 (by omega) (by omega)]
  st_step i h1 h2 := states h1 h2
  st_last := by
    have e : (24*t + 16 - 3) / 2 = 12*t + 6 := by omega
    right; refine ⟨by omega, ?_⟩; rw [e, s1 (by omega) (by omega)]; omega
  sums s h1 h2 h3 := sums h1 h2 h3

theorem covers (t : ℕ) : Covers (4 * (24*t + 16) + 5) := (order t).covers (good t)

end DudeneyRoundTable.Odd11
