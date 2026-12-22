import conjectures.dudeney_round_table.OddDone

/-! The blocks for `h = 16*t + 38` stand in this order: [8*t + 20 .. 8*t + 19] [8*t + 17 .. 1, step 2] [8*t + 21 .. 10*t + 24] [6*t + 14 .. 4*t + 12, step 2] [8*t + 18 .. 6*t + 16, step 2] [10*t + 25 .. 16*t + 38] [2 .. 4*t + 10, step 2].
Written by `scripts/lean/lean.py`. -/

namespace DudeneyRoundTable.Odd10

def U (t j : ℕ) : ℕ :=
  if j ≤ 2 then 8*t + 20 - (j - (1))
  else if j ≤ 4*t + 11 then 8*t + 17 - 2 * (j - (3))
  else if j ≤ 6*t + 15 then 8*t + 21 + (j - (4*t + 12))
  else if j ≤ 7*t + 17 then 6*t + 14 - 2 * (j - (6*t + 16))
  else if j ≤ 8*t + 19 then 8*t + 18 - 2 * (j - (7*t + 18))
  else if j ≤ 14*t + 33 then 10*t + 25 + (j - (8*t + 20))
  else if j ≤ 16*t + 38 then 2 + 2 * (j - (14*t + 34))
  else 16*t + 38 + 1

def V (t b : ℕ) : ℕ :=
  if b % 2 = 0 then
    if b ≤ 4*t + 10 then 14*t + 34 + (b - (2)) / 2
    else if b ≤ 6*t + 14 then 6*t + 16 + (6*t + 14 - b) / 2
    else if b ≤ 8*t + 18 then 7*t + 18 + (8*t + 18 - b) / 2
    else if b ≤ 8*t + 20 then 1 + (8*t + 20 - b)
    else if b ≤ 10*t + 24 then 4*t + 12 + (b - (8*t + 21))
    else 8*t + 20 + (b - (10*t + 25))
  else
    if b ≤ 8*t + 17 then 3 + (8*t + 17 - b) / 2
    else if b ≤ 8*t + 19 then 1 + (8*t + 20 - b)
    else if b ≤ 10*t + 23 then 4*t + 12 + (b - (8*t + 21))
    else if b ≤ 16*t + 37 then 8*t + 20 + (b - (10*t + 25))
    else 16*t + 39

def H (t b : ℕ) : ℤ :=
  if b % 2 = 0 then
    if b ≤ 4*t + 10 then 0
    else if b ≤ 8*t + 18 then -2
    else if b ≤ 8*t + 20 then -4
    else if b ≤ 10*t + 24 then -3
    else -1
  else
    if b ≤ 1 then 0
    else if b ≤ 6*t + 15 then -2
    else if b ≤ 8*t + 19 then -4
    else if b ≤ 10*t + 23 then -3
    else if b ≤ 16*t + 37 then -1
    else 1

def S (t i : ℕ) : ℕ :=
  if i ≤ 1 then 0
  else if i ≤ 4*t + 9 then (i - (1)) % 2
  else if i ≤ 6*t + 14 then 0
  else (i - (6*t + 14)) % 2

section
variable {t : ℕ}

theorem u0 {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2) : U t j = 8*t + 20 - (j - (1)) := by
  unfold U; rw [ite_eq_left h2]
theorem u1 {j : ℕ} (h1 : 3 ≤ j) (h2 : j ≤ 4*t + 11) : U t j = 8*t + 17 - 2 * (j - (3)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem u2 {j : ℕ} (h1 : 4*t + 12 ≤ j) (h2 : j ≤ 6*t + 15) : U t j = 8*t + 21 + (j - (4*t + 12)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u3 {j : ℕ} (h1 : 6*t + 16 ≤ j) (h2 : j ≤ 7*t + 17) : U t j = 6*t + 14 - 2 * (j - (6*t + 16)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u4 {j : ℕ} (h1 : 7*t + 18 ≤ j) (h2 : j ≤ 8*t + 19) : U t j = 8*t + 18 - 2 * (j - (7*t + 18)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u5 {j : ℕ} (h1 : 8*t + 20 ≤ j) (h2 : j ≤ 14*t + 33) : U t j = 10*t + 25 + (j - (8*t + 20)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u6 {j : ℕ} (h1 : 14*t + 34 ≤ j) (h2 : j ≤ 16*t + 38) : U t j = 2 + 2 * (j - (14*t + 34)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u7 {j : ℕ} (h1 : 16*t + 39 ≤ j) (h2 : j ≤ 16*t + 39) : U t j = 16*t + 39 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem ve0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 4*t + 10) : V t b = 14*t + 34 + (b - (2)) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_left h2]
theorem ve1 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 11 ≤ b) (h2 : b ≤ 6*t + 14) : V t b = 6*t + 16 + (6*t + 14 - b) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem ve2 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 15 ≤ b) (h2 : b ≤ 8*t + 18) : V t b = 7*t + 18 + (8*t + 18 - b) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve3 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 19 ≤ b) (h2 : b ≤ 8*t + 20) : V t b = 1 + (8*t + 20 - b) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve4 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 21 ≤ b) (h2 : b ≤ 10*t + 24) : V t b = 4*t + 12 + (b - (8*t + 21)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve5 {b : ℕ} (p : b % 2 = 0) (h1 : 10*t + 25 ≤ b) (h2 : b ≤ 16*t + 38) : V t b = 8*t + 20 + (b - (10*t + 25)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem vo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 8*t + 17) : V t b = 3 + (8*t + 17 - b) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem vo1 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 18 ≤ b) (h2 : b ≤ 8*t + 19) : V t b = 1 + (8*t + 20 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo2 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 20 ≤ b) (h2 : b ≤ 10*t + 23) : V t b = 4*t + 12 + (b - (8*t + 21)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo3 {b : ℕ} (p : b % 2 = 1) (h1 : 10*t + 24 ≤ b) (h2 : b ≤ 16*t + 37) : V t b = 8*t + 20 + (b - (10*t + 25)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo4 {b : ℕ} (p : b % 2 = 1) (h1 : 16*t + 38 ≤ b) (h2 : b ≤ 16*t + 39) : V t b = 16*t + 39 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xe0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 4*t + 10) : H t b = 0 := by
  unfold H; rw [ite_eq_left p, ite_eq_left h2]
theorem xe1 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 11 ≤ b) (h2 : b ≤ 8*t + 18) : H t b = -2 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem xe2 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 19 ≤ b) (h2 : b ≤ 8*t + 20) : H t b = -4 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe3 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 21 ≤ b) (h2 : b ≤ 10*t + 24) : H t b = -3 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe4 {b : ℕ} (p : b % 2 = 0) (h1 : 10*t + 25 ≤ b) (h2 : b ≤ 16*t + 38) : H t b = -1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 1) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem xo1 {b : ℕ} (p : b % 2 = 1) (h1 : 2 ≤ b) (h2 : b ≤ 6*t + 15) : H t b = -2 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo2 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 16 ≤ b) (h2 : b ≤ 8*t + 19) : H t b = -4 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo3 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 20 ≤ b) (h2 : b ≤ 10*t + 23) : H t b = -3 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo4 {b : ℕ} (p : b % 2 = 1) (h1 : 10*t + 24 ≤ b) (h2 : b ≤ 16*t + 37) : H t b = -1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo5 {b : ℕ} (p : b % 2 = 1) (h1 : 16*t + 38 ≤ b) (h2 : b ≤ 16*t + 39) : H t b = 1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem s0 {i : ℕ} (_ : 0 ≤ i) (h2 : i ≤ 1) : S t i = 0 := by
  unfold S; rw [ite_eq_left h2]
theorem s1 {i : ℕ} (h1 : 2 ≤ i) (h2 : i ≤ 4*t + 9) : S t i = (i - (1)) % 2 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem s2 {i : ℕ} (h1 : 4*t + 10 ≤ i) (h2 : i ≤ 6*t + 14) : S t i = 0 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem s3 {i : ℕ} (h1 : 6*t + 15 ≤ i) (h2 : i ≤ 8*t + 17) : S t i = (i - (6*t + 14)) % 2 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem vu {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 16*t + 38 + 1) : (1 ≤ U t j ∧ (j ≤ 16*t + 38 → U t j ≤ 16*t + 38)) ∧ V t (U t j) = j := by
  have hj : j ≤ 2 ∨ (2 < j ∧ j ≤ 4*t + 11) ∨ (4*t + 11 < j ∧ j ≤ 6*t + 15) ∨ (6*t + 15 < j ∧ j ≤ 7*t + 17) ∨ (7*t + 17 < j ∧ j ≤ 8*t + 19) ∨ (8*t + 19 < j ∧ j ≤ 14*t + 33) ∨ (14*t + 33 < j ∧ j ≤ 16*t + 38) ∨ (16*t + 38 < j ∧ j ≤ 16*t + 39) := by omega
  rcases hj with hj | hj | hj | hj | hj | hj | hj | hj
  · rw [u0 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (8*t + 20 - (j - (1))) with p | p
    · rw [ve3 p (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; omega
  · rw [u1 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo0 (by omega) (by omega) (by omega)]; omega
  · rw [u2 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (8*t + 21 + (j - (4*t + 12))) with p | p
    · rw [ve4 p (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; omega
  · rw [u3 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve1 (by omega) (by omega) (by omega)]; omega
  · rw [u4 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve2 (by omega) (by omega) (by omega)]; omega
  · rw [u5 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (10*t + 25 + (j - (8*t + 20))) with p | p
    · rw [ve5 p (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; omega
  · rw [u6 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve0 (by omega) (by omega) (by omega)]; omega
  · rw [u7 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo4 (by omega) (by omega) (by omega)]; omega

theorem uv {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 16*t + 38 + 1) : (1 ≤ V t b ∧ (b ≤ 16*t + 38 → V t b ≤ 16*t + 38)) ∧ U t (V t b) = b := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 4*t + 10 ∨ (4*t + 10 < b ∧ b ≤ 6*t + 14) ∨ (6*t + 14 < b ∧ b ≤ 8*t + 18) ∨ (8*t + 18 < b ∧ b ≤ 8*t + 20) ∨ (8*t + 20 < b ∧ b ≤ 10*t + 24) ∨ (10*t + 24 < b ∧ b ≤ 16*t + 39) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u6 (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u4 (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
  · have hb : b ≤ 8*t + 17 ∨ (8*t + 17 < b ∧ b ≤ 8*t + 19) ∨ (8*t + 19 < b ∧ b ≤ 10*t + 23) ∨ (10*t + 23 < b ∧ b ≤ 16*t + 37) ∨ (16*t + 37 < b ∧ b ≤ 16*t + 39) := by omega
    rcases hb with hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u7 (by omega) (by omega)]; omega

theorem stepA {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 16*t + 38 + 1) (hv : V t b < V t (16*t + 40 - b)) :
    (H t (16*t + 40 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 4*t + 10 ∨ (4*t + 10 < b ∧ b ≤ 6*t + 14) ∨ (6*t + 14 < b ∧ b ≤ 8*t + 18) ∨ (8*t + 18 < b ∧ b ≤ 8*t + 20) ∨ (8*t + 20 < b ∧ b ≤ 10*t + 24) ∨ (10*t + 24 < b ∧ b ≤ 12*t + 29) ∨ (12*t + 29 < b ∧ b ≤ 16*t + 39) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 1 ∨ (1 < b ∧ b ≤ 6*t + 15) ∨ (6*t + 15 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 8*t + 19) ∨ (8*t + 19 < b ∧ b ≤ 8*t + 22) ∨ (8*t + 22 < b ∧ b ≤ 10*t + 23) ∨ (10*t + 23 < b ∧ b ≤ 16*t + 37) ∨ (16*t + 37 < b ∧ b ≤ 16*t + 39) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo5 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo5 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega

theorem stepB {b : ℕ} (h1 : 2 ≤ b) (h2 : b ≤ 16*t + 38 + 1) (hv : V t b < V t (16*t + 41 - b)) :
    (H t (16*t + 41 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 3 ∨ (3 < b ∧ b ≤ 4*t + 10) ∨ (4*t + 10 < b ∧ b ≤ 6*t + 14) ∨ (6*t + 14 < b ∧ b ≤ 6*t + 17) ∨ (6*t + 17 < b ∧ b ≤ 8*t + 18) ∨ (8*t + 18 < b ∧ b ≤ 8*t + 20) ∨ (8*t + 20 < b ∧ b ≤ 8*t + 23) ∨ (8*t + 23 < b ∧ b ≤ 10*t + 24) ∨ (10*t + 24 < b ∧ b ≤ 16*t + 39) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), vo4 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo5 (by omega) (by omega) (by omega)]; omega
    · rw [ve0 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo4 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 6*t + 15 ∨ (6*t + 15 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 8*t + 19) ∨ (8*t + 19 < b ∧ b ≤ 8*t + 22) ∨ (8*t + 22 < b ∧ b ≤ 10*t + 23) ∨ (10*t + 23 < b ∧ b ≤ 10*t + 26) ∨ (10*t + 26 < b ∧ b ≤ 12*t + 30) ∨ (12*t + 30 < b ∧ b ≤ 16*t + 37) ∨ (16*t + 37 < b ∧ b ≤ 16*t + 39) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo4 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [vo4 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo5 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega

theorem states {i : ℕ} (h1 : 1 ≤ i) (h2 : 2 * i + 3 ≤ 16*t + 38) :
    ((H t (16*t + 39 - i) % 3 = 1 ∨ H t (2 + i) % 3 = 1) ∧ S t (i - 1) ≠ 2 ∧ S t i = 0) ∨
    (H t (16*t + 39 - i) % 3 ≠ 1 ∧ H t (2 + i) % 3 ≠ 1 ∧ S t i = (S t (i - 1) + 1) % 3) := by
  rcases Nat.mod_two_eq_zero_or_one i with p | p
  · have hi : i ≤ 1 ∨ (1 < i ∧ i ≤ 2) ∨ (2 < i ∧ i ≤ 4*t + 8) ∨ (4*t + 8 < i ∧ i ≤ 4*t + 10) ∨ (4*t + 10 < i ∧ i ≤ 6*t + 14) ∨ (6*t + 14 < i ∧ i ≤ 8*t + 17) := by omega
    rcases hi with hi | hi | hi | hi | hi | hi
    · omega
    · rw [xo4 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo4 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo4 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo4 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s3 (i := i) (by omega) (by omega), s3 (i := i - 1) (by omega) (by omega)]; omega
  · have hi : i ≤ 1 ∨ (1 < i ∧ i ≤ 4*t + 9) ∨ (4*t + 9 < i ∧ i ≤ 6*t + 13) ∨ (6*t + 13 < i ∧ i ≤ 6*t + 15) ∨ (6*t + 15 < i ∧ i ≤ 8*t + 17) := by omega
    rcases hi with hi | hi | hi | hi | hi
    · rw [xe4 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe4 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe4 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe3 (by omega) (by omega) (by omega), xo2 (by omega) (by omega) (by omega), s3 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe3 (by omega) (by omega) (by omega), xo2 (by omega) (by omega) (by omega), s3 (i := i) (by omega) (by omega), s3 (i := i - 1) (by omega) (by omega)]; omega

theorem sums {s : ℕ} (h1 : 3 ≤ s) (h2 : s < 2 * (16*t + 38) + (16*t + 38) % 2)
    (h3 : s ≤ 16*t + 38 ∧ s % 2 = (16*t + 38) % 2 ∨ 16*t + 38 < s ∧ s % 2 ≠ (16*t + 38) % 2) :
    ∃ j, 1 ≤ j ∧ j ≤ 16*t + 38 ∧ U t j + U t (j + 1) = s := by
  have h4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · have hs : s ≤ 16*t + 32 ∨ (16*t + 32 < s ∧ s ≤ 16*t + 36) := by omega
    rcases hs with hs | hs
    · refine ⟨3 + (16*t + 32 - s) / 4, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨2, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u1 (by omega) (by omega)]; omega
  · have hs : s ≤ 16*t + 41 ∨ (16*t + 41 < s ∧ s ≤ 20*t + 45) ∨ (20*t + 45 < s ∧ s ≤ 20*t + 49) ∨ (20*t + 49 < s ∧ s ≤ 32*t + 73) := by omega
    rcases hs with hs | hs | hs | hs
    · refine ⟨8*t + 19, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨4*t + 12 + (s - (16*t + 43)) / 2, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨16*t + 38, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u7 (by omega) (by omega)]; omega
    · refine ⟨8*t + 20 + (s - (20*t + 51)) / 2, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
  · have hs : s ≤ 8*t + 18 ∨ (8*t + 18 < s ∧ s ≤ 8*t + 22) ∨ (8*t + 22 < s ∧ s ≤ 12*t + 26) ∨ (12*t + 26 < s ∧ s ≤ 12*t + 30) ∨ (12*t + 30 < s ∧ s ≤ 16*t + 34) ∨ (16*t + 34 < s ∧ s ≤ 16*t + 38) := by omega
    rcases hs with hs | hs | hs | hs | hs | hs
    · refine ⟨14*t + 34 + (s - (6)) / 4, by omega, by omega, ?_⟩; rw [u6 (by omega) (by omega), u6 (by omega) (by omega)]; omega
    · refine ⟨4*t + 11, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨6*t + 16 + (12*t + 26 - s) / 4, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨7*t + 17, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨7*t + 18 + (16*t + 34 - s) / 4, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨6*t + 15, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u3 (by omega) (by omega)]; omega
  · have hs : s ≤ 16*t + 39 ∨ (16*t + 39 < s ∧ s ≤ 20*t + 47) ∨ (20*t + 47 < s ∧ s ≤ 32*t + 75) := by omega
    rcases hs with hs | hs | hs
    · refine ⟨1 + (16*t + 39 - s) / 2, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u0 (by omega) (by omega)]; omega
    · refine ⟨4*t + 12 + (s - (16*t + 43)) / 2, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨8*t + 20 + (s - (20*t + 51)) / 2, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega

end

def order (t : ℕ) : Ord (16*t + 38) where
  u := U t
  v := V t
  u_mem j h1 h2 := ⟨(vu h1 (by omega)).1.1, (vu h1 (by omega)).1.2 h2⟩
  v_mem b h1 h2 := ⟨(uv h1 (by omega)).1.1, (uv h1 (by omega)).1.2 h2⟩
  vu j h1 h2 := (vu h1 (by omega)).2
  uv b h1 h2 := (uv h1 (by omega)).2
  u_top := by rw [u7 (by omega) (by omega)]
  v_top := by rw [vo4 (by omega) (by omega) (by omega)]

def good (t : ℕ) : (order t).Good where
  H := H t
  st := S t
  step b b' h1 h2 h1' h2' hs hv := by
    rcases hs with hs | hs
    · obtain rfl : b' = 16*t + 40 - b := by omega
      exact stepA (by omega) h2 hv
    · obtain rfl : b' = 16*t + 41 - b := by omega
      exact stepB (by omega) h2 hv
  H1 := by rw [xo0 (by omega) (by omega) (by omega)]; rfl
  Hz := by
    have e : (16*t + 38 + 3) / 2 = 8*t + 20 := by omega
    rw [e, xe2 (by omega) (by omega) (by omega)]; rfl
  vz := by
    have e : (16*t + 38 + 3) / 2 = 8*t + 20 := by omega
    rw [e]; refine (ve3 (by omega) (by omega) (by omega)).trans ?_; omega
  h3 := by omega
  st0 := by rw [s0 (by omega) (by omega)]
  st_step i h1 h2 := states h1 h2
  st_last := by
    have e : (16*t + 38 - 3) / 2 = 8*t + 17 := by omega
    right; refine ⟨by omega, ?_⟩; rw [e, s3 (by omega) (by omega)]; omega
  sums s h1 h2 h3 := sums h1 h2 h3

theorem covers (t : ℕ) : Covers (4 * (16*t + 38) + 5) := (order t).covers (good t)

end DudeneyRoundTable.Odd10
