import conjectures.dudeney_round_table.OddDone

/-! The blocks for `h = 8*t + 18` stand in this order: 4*t + 10 [2 .. 2*t + 4, step 2] 6*t + 14 [2*t + 7 .. 4*t + 9, step 2] [1 .. 2*t + 5, step 2] [6*t + 15 .. 8*t + 18] [4*t + 11 .. 6*t + 13] [2*t + 6 .. 4*t + 8, step 2].
Written by `scripts/lean/lean.py`. -/

namespace DudeneyRoundTable.Odd06

def U (t j : ℕ) : ℕ :=
  if j ≤ 1 then 4*t + 10
  else if j ≤ t + 3 then 2 + 2 * (j - (2))
  else if j ≤ t + 4 then 6*t + 14
  else if j ≤ 2*t + 6 then 2*t + 7 + 2 * (j - (t + 5))
  else if j ≤ 3*t + 9 then 1 + 2 * (j - (2*t + 7))
  else if j ≤ 5*t + 13 then 6*t + 15 + (j - (3*t + 10))
  else if j ≤ 7*t + 16 then 4*t + 11 + (j - (5*t + 14))
  else if j ≤ 8*t + 18 then 2*t + 6 + 2 * (j - (7*t + 17))
  else 8*t + 18 + 1

def V (t b : ℕ) : ℕ :=
  if b % 2 = 0 then
    if b ≤ 2*t + 4 then 2 + (b - (2)) / 2
    else if b ≤ 4*t + 8 then 7*t + 17 + (b - (2*t + 6)) / 2
    else if b ≤ 4*t + 10 then 1
    else if b ≤ 6*t + 12 then 5*t + 14 + (b - (4*t + 11))
    else if b ≤ 6*t + 14 then t + 4
    else 3*t + 10 + (b - (6*t + 15))
  else
    if b ≤ 2*t + 5 then 2*t + 7 + (b - (1)) / 2
    else if b ≤ 4*t + 9 then t + 5 + (b - (2*t + 7)) / 2
    else if b ≤ 6*t + 13 then 5*t + 14 + (b - (4*t + 11))
    else if b ≤ 8*t + 17 then 3*t + 10 + (b - (6*t + 15))
    else 8*t + 19

def H (t b : ℕ) : ℤ :=
  if b % 2 = 0 then
    if b ≤ 2*t + 4 then 0
    else if b ≤ 2*t + 6 then 2
    else if b ≤ 4*t + 8 then 4
    else if b ≤ 4*t + 10 then 2
    else if b ≤ 6*t + 12 then 3
    else 1
  else
    if b ≤ 2*t + 5 then 0
    else if b ≤ 4*t + 9 then 2
    else if b ≤ 6*t + 13 then 3
    else 1

def S (t i : ℕ) : ℕ :=
  if i ≤ 2*t + 6 then 0
  else (i - (2*t + 6)) % 2

section
variable {t : ℕ}

theorem u0 {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 1) : U t j = 4*t + 10 := by
  unfold U; rw [ite_eq_left h2]
theorem u1 {j : ℕ} (h1 : 2 ≤ j) (h2 : j ≤ t + 3) : U t j = 2 + 2 * (j - (2)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem u2 {j : ℕ} (h1 : t + 4 ≤ j) (h2 : j ≤ t + 4) : U t j = 6*t + 14 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u3 {j : ℕ} (h1 : t + 5 ≤ j) (h2 : j ≤ 2*t + 6) : U t j = 2*t + 7 + 2 * (j - (t + 5)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u4 {j : ℕ} (h1 : 2*t + 7 ≤ j) (h2 : j ≤ 3*t + 9) : U t j = 1 + 2 * (j - (2*t + 7)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u5 {j : ℕ} (h1 : 3*t + 10 ≤ j) (h2 : j ≤ 5*t + 13) : U t j = 6*t + 15 + (j - (3*t + 10)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u6 {j : ℕ} (h1 : 5*t + 14 ≤ j) (h2 : j ≤ 7*t + 16) : U t j = 4*t + 11 + (j - (5*t + 14)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u7 {j : ℕ} (h1 : 7*t + 17 ≤ j) (h2 : j ≤ 8*t + 18) : U t j = 2*t + 6 + 2 * (j - (7*t + 17)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u8 {j : ℕ} (h1 : 8*t + 19 ≤ j) (h2 : j ≤ 8*t + 19) : U t j = 8*t + 19 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem ve0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 4) : V t b = 2 + (b - (2)) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_left h2]
theorem ve1 {b : ℕ} (p : b % 2 = 0) (h1 : 2*t + 5 ≤ b) (h2 : b ≤ 4*t + 8) : V t b = 7*t + 17 + (b - (2*t + 6)) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem ve2 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 9 ≤ b) (h2 : b ≤ 4*t + 10) : V t b = 1 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve3 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 11 ≤ b) (h2 : b ≤ 6*t + 12) : V t b = 5*t + 14 + (b - (4*t + 11)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve4 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 13 ≤ b) (h2 : b ≤ 6*t + 14) : V t b = t + 4 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve5 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 15 ≤ b) (h2 : b ≤ 8*t + 18) : V t b = 3*t + 10 + (b - (6*t + 15)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem vo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 5) : V t b = 2*t + 7 + (b - (1)) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem vo1 {b : ℕ} (p : b % 2 = 1) (h1 : 2*t + 6 ≤ b) (h2 : b ≤ 4*t + 9) : V t b = t + 5 + (b - (2*t + 7)) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo2 {b : ℕ} (p : b % 2 = 1) (h1 : 4*t + 10 ≤ b) (h2 : b ≤ 6*t + 13) : V t b = 5*t + 14 + (b - (4*t + 11)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo3 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 14 ≤ b) (h2 : b ≤ 8*t + 17) : V t b = 3*t + 10 + (b - (6*t + 15)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo4 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 18 ≤ b) (h2 : b ≤ 8*t + 19) : V t b = 8*t + 19 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xe0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 4) : H t b = 0 := by
  unfold H; rw [ite_eq_left p, ite_eq_left h2]
theorem xe1 {b : ℕ} (p : b % 2 = 0) (h1 : 2*t + 5 ≤ b) (h2 : b ≤ 2*t + 6) : H t b = 2 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem xe2 {b : ℕ} (p : b % 2 = 0) (h1 : 2*t + 7 ≤ b) (h2 : b ≤ 4*t + 8) : H t b = 4 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe3 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 9 ≤ b) (h2 : b ≤ 4*t + 10) : H t b = 2 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe4 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 11 ≤ b) (h2 : b ≤ 6*t + 12) : H t b = 3 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe5 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 13 ≤ b) (h2 : b ≤ 8*t + 18) : H t b = 1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 5) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem xo1 {b : ℕ} (p : b % 2 = 1) (h1 : 2*t + 6 ≤ b) (h2 : b ≤ 4*t + 9) : H t b = 2 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo2 {b : ℕ} (p : b % 2 = 1) (h1 : 4*t + 10 ≤ b) (h2 : b ≤ 6*t + 13) : H t b = 3 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo3 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 14 ≤ b) (h2 : b ≤ 8*t + 19) : H t b = 1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem s0 {i : ℕ} (_ : 0 ≤ i) (h2 : i ≤ 2*t + 6) : S t i = 0 := by
  unfold S; rw [ite_eq_left h2]
theorem s1 {i : ℕ} (h1 : 2*t + 7 ≤ i) (h2 : i ≤ 4*t + 7) : S t i = (i - (2*t + 6)) % 2 := by
  unfold S; rw [ite_eq_right (by omega)]

theorem vu {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 8*t + 18 + 1) : (1 ≤ U t j ∧ (j ≤ 8*t + 18 → U t j ≤ 8*t + 18)) ∧ V t (U t j) = j := by
  have hj : j ≤ 1 ∨ (1 < j ∧ j ≤ t + 3) ∨ (t + 3 < j ∧ j ≤ t + 4) ∨ (t + 4 < j ∧ j ≤ 2*t + 6) ∨ (2*t + 6 < j ∧ j ≤ 3*t + 9) ∨ (3*t + 9 < j ∧ j ≤ 5*t + 13) ∨ (5*t + 13 < j ∧ j ≤ 7*t + 16) ∨ (7*t + 16 < j ∧ j ≤ 8*t + 18) ∨ (8*t + 18 < j ∧ j ≤ 8*t + 19) := by omega
  rcases hj with hj | hj | hj | hj | hj | hj | hj | hj | hj
  · rw [u0 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve2 (by omega) (by omega) (by omega)]; omega
  · rw [u1 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve0 (by omega) (by omega) (by omega)]; omega
  · rw [u2 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve4 (by omega) (by omega) (by omega)]; omega
  · rw [u3 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo1 (by omega) (by omega) (by omega)]; omega
  · rw [u4 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo0 (by omega) (by omega) (by omega)]; omega
  · rw [u5 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (6*t + 15 + (j - (3*t + 10))) with p | p
    · rw [ve5 p (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; omega
  · rw [u6 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (4*t + 11 + (j - (5*t + 14))) with p | p
    · rw [ve3 p (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; omega
  · rw [u7 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve1 (by omega) (by omega) (by omega)]; omega
  · rw [u8 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo4 (by omega) (by omega) (by omega)]; omega

theorem uv {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 8*t + 18 + 1) : (1 ≤ V t b ∧ (b ≤ 8*t + 18 → V t b ≤ 8*t + 18)) ∧ U t (V t b) = b := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 2*t + 4 ∨ (2*t + 4 < b ∧ b ≤ 4*t + 8) ∨ (4*t + 8 < b ∧ b ≤ 4*t + 10) ∨ (4*t + 10 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 6*t + 14) ∨ (6*t + 14 < b ∧ b ≤ 8*t + 19) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u7 (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u6 (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
  · have hb : b ≤ 2*t + 5 ∨ (2*t + 5 < b ∧ b ≤ 4*t + 9) ∨ (4*t + 9 < b ∧ b ≤ 6*t + 13) ∨ (6*t + 13 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 8*t + 19) := by omega
    rcases hb with hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u4 (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u6 (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u8 (by omega) (by omega)]; omega

theorem stepA {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 8*t + 18 + 1) (hv : V t b < V t (8*t + 20 - b)) :
    (H t (8*t + 20 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 2*t + 4 ∨ (2*t + 4 < b ∧ b ≤ 2*t + 6) ∨ (2*t + 6 < b ∧ b ≤ 4*t + 8) ∨ (4*t + 8 < b ∧ b ≤ 4*t + 10) ∨ (4*t + 10 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 6*t + 14) ∨ (6*t + 14 < b ∧ b ≤ 8*t + 19) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 2 ∨ (2 < b ∧ b ≤ 2*t + 5) ∨ (2*t + 5 < b ∧ b ≤ 4*t + 9) ∨ (4*t + 9 < b ∧ b ≤ 6*t + 13) ∨ (6*t + 13 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 8*t + 19) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega

theorem stepB {b : ℕ} (h1 : 2 ≤ b) (h2 : b ≤ 8*t + 18 + 1) (hv : V t b < V t (8*t + 21 - b)) :
    (H t (8*t + 21 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 3 ∨ (3 < b ∧ b ≤ 2*t + 4) ∨ (2*t + 4 < b ∧ b ≤ 2*t + 6) ∨ (2*t + 6 < b ∧ b ≤ 4*t + 8) ∨ (4*t + 8 < b ∧ b ≤ 4*t + 10) ∨ (4*t + 10 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 6*t + 14) ∨ (6*t + 14 < b ∧ b ≤ 8*t + 19) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve0 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 2*t + 5 ∨ (2*t + 5 < b ∧ b ≤ 2*t + 8) ∨ (2*t + 8 < b ∧ b ≤ 4*t + 9) ∨ (4*t + 9 < b ∧ b ≤ 4*t + 12) ∨ (4*t + 12 < b ∧ b ≤ 6*t + 13) ∨ (6*t + 13 < b ∧ b ≤ 6*t + 16) ∨ (6*t + 16 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 8*t + 19) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega

theorem states {i : ℕ} (h1 : 1 ≤ i) (h2 : 2 * i + 3 ≤ 8*t + 18) :
    ((H t (8*t + 19 - i) % 3 = 1 ∨ H t (2 + i) % 3 = 1) ∧ S t (i - 1) ≠ 2 ∧ S t i = 0) ∨
    (H t (8*t + 19 - i) % 3 ≠ 1 ∧ H t (2 + i) % 3 ≠ 1 ∧ S t i = (S t (i - 1) + 1) % 3) := by
  rcases Nat.mod_two_eq_zero_or_one i with p | p
  · have hi : i ≤ 2*t + 2 ∨ (2*t + 2 < i ∧ i ≤ 2*t + 4) ∨ (2*t + 4 < i ∧ i ≤ 2*t + 6) ∨ (2*t + 6 < i ∧ i ≤ 4*t + 7) := by omega
    rcases hi with hi | hi | hi | hi
    · rw [xo3 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo2 (by omega) (by omega) (by omega), xe2 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo2 (by omega) (by omega) (by omega), xe2 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
  · have hi : i ≤ 2*t + 3 ∨ (2*t + 3 < i ∧ i ≤ 2*t + 6) ∨ (2*t + 6 < i ∧ i ≤ 2*t + 7) ∨ (2*t + 7 < i ∧ i ≤ 4*t + 7) := by omega
    rcases hi with hi | hi | hi | hi
    · rw [xe5 (by omega) (by omega) (by omega), xo0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe5 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe4 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe4 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega

theorem sums {s : ℕ} (h1 : 3 ≤ s) (h2 : s < 2 * (8*t + 18) + (8*t + 18) % 2)
    (h3 : s ≤ 8*t + 18 ∧ s % 2 = (8*t + 18) % 2 ∨ 8*t + 18 < s ∧ s % 2 ≠ (8*t + 18) % 2) :
    ∃ j, 1 ≤ j ∧ j ≤ 8*t + 18 ∧ U t j + U t (j + 1) = s := by
  have h4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · have hs : s ≤ 4*t + 8 ∨ (4*t + 8 < s ∧ s ≤ 4*t + 12) ∨ (4*t + 12 < s ∧ s ≤ 8*t + 16) := by omega
    rcases hs with hs | hs | hs
    · refine ⟨2*t + 7 + (s - (4)) / 4, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨1, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨t + 5 + (s - (4*t + 16)) / 4, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u3 (by omega) (by omega)]; omega
  · have hs : s ≤ 8*t + 21 ∨ (8*t + 21 < s ∧ s ≤ 12*t + 25) ∨ (12*t + 25 < s ∧ s ≤ 12*t + 29) ∨ (12*t + 29 < s ∧ s ≤ 16*t + 33) := by omega
    rcases hs with hs | hs | hs | hs
    · refine ⟨t + 4, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨5*t + 14 + (s - (8*t + 23)) / 2, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨5*t + 13, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨3*t + 10 + (s - (12*t + 31)) / 2, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
  · have hs : s ≤ 4*t + 6 ∨ (4*t + 6 < s ∧ s ≤ 4*t + 10) ∨ (4*t + 10 < s ∧ s ≤ 8*t + 14) ∨ (8*t + 14 < s ∧ s ≤ 8*t + 18) := by omega
    rcases hs with hs | hs | hs | hs
    · refine ⟨2 + (s - (6)) / 4, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨2*t + 6, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨7*t + 17 + (s - (4*t + 14)) / 4, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨t + 3, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u2 (by omega) (by omega)]; omega
  · have hs : s ≤ 8*t + 19 ∨ (8*t + 19 < s ∧ s ≤ 12*t + 23) ∨ (12*t + 23 < s ∧ s ≤ 12*t + 27) ∨ (12*t + 27 < s ∧ s ≤ 16*t + 35) := by omega
    rcases hs with hs | hs | hs | hs
    · refine ⟨7*t + 16, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨5*t + 14 + (s - (8*t + 23)) / 2, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨8*t + 18, by omega, by omega, ?_⟩; rw [u7 (by omega) (by omega), u8 (by omega) (by omega)]; omega
    · refine ⟨3*t + 10 + (s - (12*t + 31)) / 2, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega

end

def order (t : ℕ) : Ord (8*t + 18) where
  u := U t
  v := V t
  u_mem j h1 h2 := ⟨(vu h1 (by omega)).1.1, (vu h1 (by omega)).1.2 h2⟩
  v_mem b h1 h2 := ⟨(uv h1 (by omega)).1.1, (uv h1 (by omega)).1.2 h2⟩
  vu j h1 h2 := (vu h1 (by omega)).2
  uv b h1 h2 := (uv h1 (by omega)).2
  u_top := by rw [u8 (by omega) (by omega)]
  v_top := by rw [vo4 (by omega) (by omega) (by omega)]

def good (t : ℕ) : (order t).Good where
  H := H t
  st := S t
  step b b' h1 h2 h1' h2' hs hv := by
    rcases hs with hs | hs
    · obtain rfl : b' = 8*t + 20 - b := by omega
      exact stepA (by omega) h2 hv
    · obtain rfl : b' = 8*t + 21 - b := by omega
      exact stepB (by omega) h2 hv
  H1 := by rw [xo0 (by omega) (by omega) (by omega)]; rfl
  Hz := by
    have e : (8*t + 18 + 3) / 2 = 4*t + 10 := by omega
    rw [e, xe3 (by omega) (by omega) (by omega)]; rfl
  vz := by
    have e : (8*t + 18 + 3) / 2 = 4*t + 10 := by omega
    rw [e]; refine (ve2 (by omega) (by omega) (by omega)).trans ?_; omega
  h3 := by omega
  st0 := by rw [s0 (by omega) (by omega)]
  st_step i h1 h2 := states h1 h2
  st_last := by
    have e : (8*t + 18 - 3) / 2 = 4*t + 7 := by omega
    right; refine ⟨by omega, ?_⟩; rw [e, s1 (by omega) (by omega)]; omega
  sums s h1 h2 h3 := sums h1 h2 h3

theorem covers (t : ℕ) : Covers (4 * (8*t + 18) + 5) := (order t).covers (good t)

end DudeneyRoundTable.Odd06
