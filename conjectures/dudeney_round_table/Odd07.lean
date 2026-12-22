import conjectures.dudeney_round_table.OddDone

/-! The blocks for `h = 8*t + 16` stand in this order: [4*t + 9 .. 4*t + 8] [4*t + 6 .. 2, step 2] [8*t + 16 .. 6*t + 14] [2*t + 5 .. 4*t + 7, step 2] [1 .. 2*t + 3, step 2] [6*t + 13 .. 4*t + 10].
Written by `scripts/lean/lean.py`. -/

namespace DudeneyRoundTable.Odd07

def U (t j : ℕ) : ℕ :=
  if j ≤ 2 then 4*t + 9 - (j - (1))
  else if j ≤ 2*t + 5 then 4*t + 6 - 2 * (j - (3))
  else if j ≤ 4*t + 8 then 8*t + 16 - (j - (2*t + 6))
  else if j ≤ 5*t + 10 then 2*t + 5 + 2 * (j - (4*t + 9))
  else if j ≤ 6*t + 12 then 1 + 2 * (j - (5*t + 11))
  else if j ≤ 8*t + 16 then 6*t + 13 - (j - (6*t + 13))
  else 8*t + 16 + 1

def V (t b : ℕ) : ℕ :=
  if b % 2 = 0 then
    if b ≤ 4*t + 6 then 3 + (4*t + 6 - b) / 2
    else if b ≤ 4*t + 8 then 1 + (4*t + 9 - b)
    else if b ≤ 6*t + 12 then 6*t + 13 + (6*t + 13 - b)
    else 2*t + 6 + (8*t + 16 - b)
  else
    if b ≤ 2*t + 3 then 5*t + 11 + (b - (1)) / 2
    else if b ≤ 4*t + 7 then 4*t + 9 + (b - (2*t + 5)) / 2
    else if b ≤ 4*t + 9 then 1 + (4*t + 9 - b)
    else if b ≤ 6*t + 13 then 6*t + 13 + (6*t + 13 - b)
    else if b ≤ 8*t + 15 then 2*t + 6 + (8*t + 16 - b)
    else 8*t + 17

def H (t b : ℕ) : ℤ :=
  if b % 2 = 0 then
    if b ≤ 2*t + 4 then 0
    else if b ≤ 4*t + 8 then 2
    else if b ≤ 6*t + 12 then 3
    else 1
  else
    if b ≤ 1 then 0
    else if b ≤ 4*t + 9 then 2
    else if b ≤ 6*t + 13 then 3
    else 1

def S (t i : ℕ) : ℕ :=
  if i ≤ 2*t + 3 then 0
  else (i - (2*t + 3)) % 3

section
variable {t : ℕ}

theorem u0 {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2) : U t j = 4*t + 9 - (j - (1)) := by
  unfold U; rw [ite_eq_left h2]
theorem u1 {j : ℕ} (h1 : 3 ≤ j) (h2 : j ≤ 2*t + 5) : U t j = 4*t + 6 - 2 * (j - (3)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem u2 {j : ℕ} (h1 : 2*t + 6 ≤ j) (h2 : j ≤ 4*t + 8) : U t j = 8*t + 16 - (j - (2*t + 6)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u3 {j : ℕ} (h1 : 4*t + 9 ≤ j) (h2 : j ≤ 5*t + 10) : U t j = 2*t + 5 + 2 * (j - (4*t + 9)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u4 {j : ℕ} (h1 : 5*t + 11 ≤ j) (h2 : j ≤ 6*t + 12) : U t j = 1 + 2 * (j - (5*t + 11)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u5 {j : ℕ} (h1 : 6*t + 13 ≤ j) (h2 : j ≤ 8*t + 16) : U t j = 6*t + 13 - (j - (6*t + 13)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u6 {j : ℕ} (h1 : 8*t + 17 ≤ j) (h2 : j ≤ 8*t + 17) : U t j = 8*t + 17 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem ve0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 4*t + 6) : V t b = 3 + (4*t + 6 - b) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_left h2]
theorem ve1 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 7 ≤ b) (h2 : b ≤ 4*t + 8) : V t b = 1 + (4*t + 9 - b) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem ve2 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 9 ≤ b) (h2 : b ≤ 6*t + 12) : V t b = 6*t + 13 + (6*t + 13 - b) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve3 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 13 ≤ b) (h2 : b ≤ 8*t + 16) : V t b = 2*t + 6 + (8*t + 16 - b) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem vo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 3) : V t b = 5*t + 11 + (b - (1)) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem vo1 {b : ℕ} (p : b % 2 = 1) (h1 : 2*t + 4 ≤ b) (h2 : b ≤ 4*t + 7) : V t b = 4*t + 9 + (b - (2*t + 5)) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo2 {b : ℕ} (p : b % 2 = 1) (h1 : 4*t + 8 ≤ b) (h2 : b ≤ 4*t + 9) : V t b = 1 + (4*t + 9 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo3 {b : ℕ} (p : b % 2 = 1) (h1 : 4*t + 10 ≤ b) (h2 : b ≤ 6*t + 13) : V t b = 6*t + 13 + (6*t + 13 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo4 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 14 ≤ b) (h2 : b ≤ 8*t + 15) : V t b = 2*t + 6 + (8*t + 16 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo5 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 16 ≤ b) (h2 : b ≤ 8*t + 17) : V t b = 8*t + 17 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xe0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 4) : H t b = 0 := by
  unfold H; rw [ite_eq_left p, ite_eq_left h2]
theorem xe1 {b : ℕ} (p : b % 2 = 0) (h1 : 2*t + 5 ≤ b) (h2 : b ≤ 4*t + 8) : H t b = 2 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem xe2 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 9 ≤ b) (h2 : b ≤ 6*t + 12) : H t b = 3 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe3 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 13 ≤ b) (h2 : b ≤ 8*t + 16) : H t b = 1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 1) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem xo1 {b : ℕ} (p : b % 2 = 1) (h1 : 2 ≤ b) (h2 : b ≤ 4*t + 9) : H t b = 2 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo2 {b : ℕ} (p : b % 2 = 1) (h1 : 4*t + 10 ≤ b) (h2 : b ≤ 6*t + 13) : H t b = 3 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo3 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 14 ≤ b) (h2 : b ≤ 8*t + 17) : H t b = 1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem s0 {i : ℕ} (_ : 0 ≤ i) (h2 : i ≤ 2*t + 3) : S t i = 0 := by
  unfold S; rw [ite_eq_left h2]
theorem s1 {i : ℕ} (h1 : 2*t + 4 ≤ i) (h2 : i ≤ 4*t + 6) : S t i = (i - (2*t + 3)) % 3 := by
  unfold S; rw [ite_eq_right (by omega)]

theorem vu {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 8*t + 16 + 1) : (1 ≤ U t j ∧ (j ≤ 8*t + 16 → U t j ≤ 8*t + 16)) ∧ V t (U t j) = j := by
  have hj : j ≤ 2 ∨ (2 < j ∧ j ≤ 2*t + 5) ∨ (2*t + 5 < j ∧ j ≤ 4*t + 8) ∨ (4*t + 8 < j ∧ j ≤ 5*t + 10) ∨ (5*t + 10 < j ∧ j ≤ 6*t + 12) ∨ (6*t + 12 < j ∧ j ≤ 8*t + 16) ∨ (8*t + 16 < j ∧ j ≤ 8*t + 17) := by omega
  rcases hj with hj | hj | hj | hj | hj | hj | hj
  · rw [u0 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (4*t + 9 - (j - (1))) with p | p
    · rw [ve1 p (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; omega
  · rw [u1 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve0 (by omega) (by omega) (by omega)]; omega
  · rw [u2 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (8*t + 16 - (j - (2*t + 6))) with p | p
    · rw [ve3 p (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega)]; omega
  · rw [u3 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo1 (by omega) (by omega) (by omega)]; omega
  · rw [u4 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo0 (by omega) (by omega) (by omega)]; omega
  · rw [u5 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (6*t + 13 - (j - (6*t + 13))) with p | p
    · rw [ve2 p (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; omega
  · rw [u6 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo5 (by omega) (by omega) (by omega)]; omega

theorem uv {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 8*t + 16 + 1) : (1 ≤ V t b ∧ (b ≤ 8*t + 16 → V t b ≤ 8*t + 16)) ∧ U t (V t b) = b := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 4*t + 6 ∨ (4*t + 6 < b ∧ b ≤ 4*t + 8) ∨ (4*t + 8 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 8*t + 17) := by omega
    rcases hb with hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
  · have hb : b ≤ 2*t + 3 ∨ (2*t + 3 < b ∧ b ≤ 4*t + 7) ∨ (4*t + 7 < b ∧ b ≤ 4*t + 9) ∨ (4*t + 9 < b ∧ b ≤ 6*t + 13) ∨ (6*t + 13 < b ∧ b ≤ 8*t + 15) ∨ (8*t + 15 < b ∧ b ≤ 8*t + 17) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u4 (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u6 (by omega) (by omega)]; omega

theorem stepA {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 8*t + 16 + 1) (hv : V t b < V t (8*t + 18 - b)) :
    (H t (8*t + 18 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 2*t + 4 ∨ (2*t + 4 < b ∧ b ≤ 4*t + 6) ∨ (4*t + 6 < b ∧ b ≤ 4*t + 8) ∨ (4*t + 8 < b ∧ b ≤ 4*t + 11) ∨ (4*t + 11 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 8*t + 17) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [ve0 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 1 ∨ (1 < b ∧ b ≤ 2*t + 3) ∨ (2*t + 3 < b ∧ b ≤ 4*t + 7) ∨ (4*t + 7 < b ∧ b ≤ 4*t + 9) ∨ (4*t + 9 < b ∧ b ≤ 6*t + 13) ∨ (6*t + 13 < b ∧ b ≤ 8*t + 15) ∨ (8*t + 15 < b ∧ b ≤ 8*t + 17) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega

theorem stepB {b : ℕ} (h1 : 2 ≤ b) (h2 : b ≤ 8*t + 16 + 1) (hv : V t b < V t (8*t + 19 - b)) :
    (H t (8*t + 19 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 3 ∨ (3 < b ∧ b ≤ 2*t + 4) ∨ (2*t + 4 < b ∧ b ≤ 4*t + 6) ∨ (4*t + 6 < b ∧ b ≤ 4*t + 8) ∨ (4*t + 8 < b ∧ b ≤ 4*t + 11) ∨ (4*t + 11 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 6*t + 15) ∨ (6*t + 15 < b ∧ b ≤ 8*t + 17) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), vo5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve0 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve0 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 2*t + 3 ∨ (2*t + 3 < b ∧ b ≤ 2*t + 6) ∨ (2*t + 6 < b ∧ b ≤ 4*t + 7) ∨ (4*t + 7 < b ∧ b ≤ 4*t + 9) ∨ (4*t + 9 < b ∧ b ≤ 4*t + 12) ∨ (4*t + 12 < b ∧ b ≤ 6*t + 13) ∨ (6*t + 13 < b ∧ b ≤ 8*t + 15) ∨ (8*t + 15 < b ∧ b ≤ 8*t + 17) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [vo5 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega

theorem states {i : ℕ} (ht : t % 3 = 1 ∨ t % 3 = 2) (h1 : 1 ≤ i) (h2 : 2 * i + 3 ≤ 8*t + 16) :
    ((H t (8*t + 17 - i) % 3 = 1 ∨ H t (2 + i) % 3 = 1) ∧ S t (i - 1) ≠ 2 ∧ S t i = 0) ∨
    (H t (8*t + 17 - i) % 3 ≠ 1 ∧ H t (2 + i) % 3 ≠ 1 ∧ S t i = (S t (i - 1) + 1) % 3) := by
  rcases Nat.mod_two_eq_zero_or_one i with p | p
  · have hi : i ≤ 2*t + 2 ∨ (2*t + 2 < i ∧ i ≤ 2*t + 4) ∨ (2*t + 4 < i ∧ i ≤ 4*t + 6) := by omega
    rcases hi with hi | hi | hi
    · rw [xo3 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo2 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo2 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
  · have hi : i ≤ 2*t + 3 ∨ (2*t + 3 < i ∧ i ≤ 4*t + 6) := by omega
    rcases hi with hi | hi
    · rw [xe3 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe2 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega

theorem sums {s : ℕ} (h1 : 3 ≤ s) (h2 : s < 2 * (8*t + 16) + (8*t + 16) % 2)
    (h3 : s ≤ 8*t + 16 ∧ s % 2 = (8*t + 16) % 2 ∨ 8*t + 16 < s ∧ s % 2 ≠ (8*t + 16) % 2) :
    ∃ j, 1 ≤ j ∧ j ≤ 8*t + 16 ∧ U t j + U t (j + 1) = s := by
  have h4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · have hs : s ≤ 4*t + 4 ∨ (4*t + 4 < s ∧ s ≤ 4*t + 8) ∨ (4*t + 8 < s ∧ s ≤ 8*t + 12) ∨ (8*t + 12 < s ∧ s ≤ 8*t + 16) := by omega
    rcases hs with hs | hs | hs | hs
    · refine ⟨5*t + 11 + (s - (4)) / 4, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨5*t + 10, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨4*t + 9 + (s - (4*t + 12)) / 4, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨6*t + 12, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u5 (by omega) (by omega)]; omega
  · have hs : s ≤ 8*t + 17 ∨ (8*t + 17 < s ∧ s ≤ 12*t + 25) ∨ (12*t + 25 < s ∧ s ≤ 16*t + 29) := by omega
    rcases hs with hs | hs | hs
    · refine ⟨1 + (8*t + 17 - s) / 2, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u0 (by omega) (by omega)]; omega
    · refine ⟨6*t + 13 + (12*t + 25 - s) / 2, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨2*t + 6 + (16*t + 31 - s) / 2, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
  · have hs : s ≤ 8*t + 10 ∨ (8*t + 10 < s ∧ s ≤ 8*t + 14) := by omega
    rcases hs with hs | hs
    · refine ⟨3 + (8*t + 10 - s) / 4, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨2, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u1 (by omega) (by omega)]; omega
  · have hs : s ≤ 8*t + 19 ∨ (8*t + 19 < s ∧ s ≤ 12*t + 23) ∨ (12*t + 23 < s ∧ s ≤ 12*t + 27) ∨ (12*t + 27 < s ∧ s ≤ 16*t + 31) := by omega
    rcases hs with hs | hs | hs | hs
    · refine ⟨4*t + 8, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨6*t + 13 + (12*t + 25 - s) / 2, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨8*t + 16, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨2*t + 6 + (16*t + 31 - s) / 2, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega

end

def order (t : ℕ) : Ord (8*t + 16) where
  u := U t
  v := V t
  u_mem j h1 h2 := ⟨(vu h1 (by omega)).1.1, (vu h1 (by omega)).1.2 h2⟩
  v_mem b h1 h2 := ⟨(uv h1 (by omega)).1.1, (uv h1 (by omega)).1.2 h2⟩
  vu j h1 h2 := (vu h1 (by omega)).2
  uv b h1 h2 := (uv h1 (by omega)).2
  u_top := by rw [u6 (by omega) (by omega)]
  v_top := by rw [vo5 (by omega) (by omega) (by omega)]

def good (t : ℕ) (ht : t % 3 = 1 ∨ t % 3 = 2) : (order t).Good where
  H := H t
  st := S t
  step b b' h1 h2 h1' h2' hs hv := by
    rcases hs with hs | hs
    · obtain rfl : b' = 8*t + 18 - b := by omega
      exact stepA (by omega) h2 hv
    · obtain rfl : b' = 8*t + 19 - b := by omega
      exact stepB (by omega) h2 hv
  H1 := by rw [xo0 (by omega) (by omega) (by omega)]; rfl
  Hz := by
    have e : (8*t + 16 + 3) / 2 = 4*t + 9 := by omega
    rw [e, xo1 (by omega) (by omega) (by omega)]; rfl
  vz := by
    have e : (8*t + 16 + 3) / 2 = 4*t + 9 := by omega
    rw [e]; refine (vo2 (by omega) (by omega) (by omega)).trans ?_; omega
  h3 := by omega
  st0 := by rw [s0 (by omega) (by omega)]
  st_step i h1 h2 := states ht h1 h2
  st_last := by
    have e : (8*t + 16 - 3) / 2 = 4*t + 6 := by omega
    right; refine ⟨by omega, ?_⟩; rw [e, s1 (by omega) (by omega)]; omega
  sums s h1 h2 h3 := sums h1 h2 h3

theorem covers (t : ℕ) (ht : t % 3 = 1 ∨ t % 3 = 2) : Covers (4 * (8*t + 16) + 5) := (order t).covers (good t ht)

end DudeneyRoundTable.Odd07
