import conjectures.dudeney_round_table.OddDone

/-! The blocks for `h = 16*t + 33` stand in this order: [8*t + 18 .. 10*t + 20, step 2] [6*t + 13 .. 8*t + 16] [1 .. 4*t + 8] [8*t + 17 .. 16*t + 33, step 2] [4*t + 9 .. 6*t + 12] [10*t + 22 .. 16*t + 32, step 2].
Written by `scripts/lean/lean.py`. -/

namespace DudeneyRoundTable.Odd03

def U (t j : ℕ) : ℕ :=
  if j ≤ t + 2 then 8*t + 18 + 2 * (j - (1))
  else if j ≤ 3*t + 6 then 6*t + 13 + (j - (t + 3))
  else if j ≤ 7*t + 14 then 1 + (j - (3*t + 7))
  else if j ≤ 11*t + 23 then 8*t + 17 + 2 * (j - (7*t + 15))
  else if j ≤ 13*t + 27 then 4*t + 9 + (j - (11*t + 24))
  else if j ≤ 16*t + 33 then 10*t + 22 + 2 * (j - (13*t + 28))
  else 16*t + 33 + 1

def V (t b : ℕ) : ℕ :=
  if b % 2 = 0 then
    if b ≤ 4*t + 8 then 3*t + 7 + (b - (1))
    else if b ≤ 6*t + 12 then 11*t + 24 + (b - (4*t + 9))
    else if b ≤ 8*t + 16 then t + 3 + (b - (6*t + 13))
    else if b ≤ 10*t + 20 then 1 + (b - (8*t + 18)) / 2
    else if b ≤ 16*t + 32 then 13*t + 28 + (b - (10*t + 22)) / 2
    else 16*t + 34
  else
    if b ≤ 4*t + 7 then 3*t + 7 + (b - (1))
    else if b ≤ 6*t + 11 then 11*t + 24 + (b - (4*t + 9))
    else if b ≤ 8*t + 15 then t + 3 + (b - (6*t + 13))
    else 7*t + 15 + (b - (8*t + 17)) / 2

def H (t b : ℕ) : ℤ :=
  if b % 2 = 0 then
    if b ≤ 4*t + 8 then 0
    else if b ≤ 6*t + 12 then 2
    else if b ≤ 8*t + 16 then 0
    else if b ≤ 10*t + 20 then -1
    else if b ≤ 10*t + 22 then 1
    else if b ≤ 12*t + 26 then 3
    else 1
  else
    if b ≤ 4*t + 7 then 0
    else if b ≤ 6*t + 11 then 2
    else if b ≤ 8*t + 17 then 0
    else 1

def S (t i : ℕ) : ℕ :=
  if i ≤ 4*t + 7 then 0
  else if i ≤ 6*t + 11 then (i - (4*t + 7)) % 2
  else if i ≤ 6*t + 13 then 0
  else (i - (6*t + 13)) % 2

section
variable {t : ℕ}

theorem u0 {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ t + 2) : U t j = 8*t + 18 + 2 * (j - (1)) := by
  unfold U; rw [ite_eq_left h2]
theorem u1 {j : ℕ} (h1 : t + 3 ≤ j) (h2 : j ≤ 3*t + 6) : U t j = 6*t + 13 + (j - (t + 3)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem u2 {j : ℕ} (h1 : 3*t + 7 ≤ j) (h2 : j ≤ 7*t + 14) : U t j = 1 + (j - (3*t + 7)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u3 {j : ℕ} (h1 : 7*t + 15 ≤ j) (h2 : j ≤ 11*t + 23) : U t j = 8*t + 17 + 2 * (j - (7*t + 15)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u4 {j : ℕ} (h1 : 11*t + 24 ≤ j) (h2 : j ≤ 13*t + 27) : U t j = 4*t + 9 + (j - (11*t + 24)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u5 {j : ℕ} (h1 : 13*t + 28 ≤ j) (h2 : j ≤ 16*t + 33) : U t j = 10*t + 22 + 2 * (j - (13*t + 28)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u6 {j : ℕ} (h1 : 16*t + 34 ≤ j) (h2 : j ≤ 16*t + 34) : U t j = 16*t + 34 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem ve0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 4*t + 8) : V t b = 3*t + 7 + (b - (1)) := by
  unfold V; rw [ite_eq_left p, ite_eq_left h2]
theorem ve1 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 9 ≤ b) (h2 : b ≤ 6*t + 12) : V t b = 11*t + 24 + (b - (4*t + 9)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem ve2 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 13 ≤ b) (h2 : b ≤ 8*t + 16) : V t b = t + 3 + (b - (6*t + 13)) := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve3 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 17 ≤ b) (h2 : b ≤ 10*t + 20) : V t b = 1 + (b - (8*t + 18)) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve4 {b : ℕ} (p : b % 2 = 0) (h1 : 10*t + 21 ≤ b) (h2 : b ≤ 16*t + 32) : V t b = 13*t + 28 + (b - (10*t + 22)) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem ve5 {b : ℕ} (p : b % 2 = 0) (h1 : 16*t + 33 ≤ b) (h2 : b ≤ 16*t + 34) : V t b = 16*t + 34 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem vo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 4*t + 7) : V t b = 3*t + 7 + (b - (1)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem vo1 {b : ℕ} (p : b % 2 = 1) (h1 : 4*t + 8 ≤ b) (h2 : b ≤ 6*t + 11) : V t b = 11*t + 24 + (b - (4*t + 9)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo2 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 12 ≤ b) (h2 : b ≤ 8*t + 15) : V t b = t + 3 + (b - (6*t + 13)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem vo3 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 16 ≤ b) (h2 : b ≤ 16*t + 33) : V t b = 7*t + 15 + (b - (8*t + 17)) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xe0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 4*t + 8) : H t b = 0 := by
  unfold H; rw [ite_eq_left p, ite_eq_left h2]
theorem xe1 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 9 ≤ b) (h2 : b ≤ 6*t + 12) : H t b = 2 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem xe2 {b : ℕ} (p : b % 2 = 0) (h1 : 6*t + 13 ≤ b) (h2 : b ≤ 8*t + 16) : H t b = 0 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe3 {b : ℕ} (p : b % 2 = 0) (h1 : 8*t + 17 ≤ b) (h2 : b ≤ 10*t + 20) : H t b = -1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe4 {b : ℕ} (p : b % 2 = 0) (h1 : 10*t + 21 ≤ b) (h2 : b ≤ 10*t + 22) : H t b = 1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe5 {b : ℕ} (p : b % 2 = 0) (h1 : 10*t + 23 ≤ b) (h2 : b ≤ 12*t + 26) : H t b = 3 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xe6 {b : ℕ} (p : b % 2 = 0) (h1 : 12*t + 27 ≤ b) (h2 : b ≤ 16*t + 34) : H t b = 1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 4*t + 7) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem xo1 {b : ℕ} (p : b % 2 = 1) (h1 : 4*t + 8 ≤ b) (h2 : b ≤ 6*t + 11) : H t b = 2 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo2 {b : ℕ} (p : b % 2 = 1) (h1 : 6*t + 12 ≤ b) (h2 : b ≤ 8*t + 17) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem xo3 {b : ℕ} (p : b % 2 = 1) (h1 : 8*t + 18 ≤ b) (h2 : b ≤ 16*t + 33) : H t b = 1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem s0 {i : ℕ} (_ : 0 ≤ i) (h2 : i ≤ 4*t + 7) : S t i = 0 := by
  unfold S; rw [ite_eq_left h2]
theorem s1 {i : ℕ} (h1 : 4*t + 8 ≤ i) (h2 : i ≤ 6*t + 11) : S t i = (i - (4*t + 7)) % 2 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem s2 {i : ℕ} (h1 : 6*t + 12 ≤ i) (h2 : i ≤ 6*t + 13) : S t i = 0 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem s3 {i : ℕ} (h1 : 6*t + 14 ≤ i) (h2 : i ≤ 8*t + 15) : S t i = (i - (6*t + 13)) % 2 := by
  unfold S; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem vu {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 16*t + 33 + 1) : (1 ≤ U t j ∧ (j ≤ 16*t + 33 → U t j ≤ 16*t + 33)) ∧ V t (U t j) = j := by
  have hj : j ≤ t + 2 ∨ (t + 2 < j ∧ j ≤ 3*t + 6) ∨ (3*t + 6 < j ∧ j ≤ 7*t + 14) ∨ (7*t + 14 < j ∧ j ≤ 11*t + 23) ∨ (11*t + 23 < j ∧ j ≤ 13*t + 27) ∨ (13*t + 27 < j ∧ j ≤ 16*t + 33) ∨ (16*t + 33 < j ∧ j ≤ 16*t + 34) := by omega
  rcases hj with hj | hj | hj | hj | hj | hj | hj
  · rw [u0 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve3 (by omega) (by omega) (by omega)]; omega
  · rw [u1 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (6*t + 13 + (j - (t + 3))) with p | p
    · rw [ve2 p (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; omega
  · rw [u2 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (1 + (j - (3*t + 7))) with p | p
    · rw [ve0 p (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega)]; omega
  · rw [u3 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo3 (by omega) (by omega) (by omega)]; omega
  · rw [u4 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (4*t + 9 + (j - (11*t + 24))) with p | p
    · rw [ve1 p (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; omega
  · rw [u5 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve4 (by omega) (by omega) (by omega)]; omega
  · rw [u6 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve5 (by omega) (by omega) (by omega)]; omega

theorem uv {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 16*t + 33 + 1) : (1 ≤ V t b ∧ (b ≤ 16*t + 33 → V t b ≤ 16*t + 33)) ∧ U t (V t b) = b := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 4*t + 8 ∨ (4*t + 8 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 8*t + 16) ∨ (8*t + 16 < b ∧ b ≤ 10*t + 20) ∨ (10*t + 20 < b ∧ b ≤ 16*t + 32) ∨ (16*t + 32 < b ∧ b ≤ 16*t + 34) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u4 (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u6 (by omega) (by omega)]; omega
  · have hb : b ≤ 4*t + 7 ∨ (4*t + 7 < b ∧ b ≤ 6*t + 11) ∨ (6*t + 11 < b ∧ b ≤ 8*t + 15) ∨ (8*t + 15 < b ∧ b ≤ 16*t + 34) := by omega
    rcases hb with hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u4 (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega

theorem stepA {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 16*t + 33 + 1) (hv : V t b < V t (16*t + 35 - b)) :
    (H t (16*t + 35 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 4*t + 8 ∨ (4*t + 8 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 8*t + 16) ∨ (8*t + 16 < b ∧ b ≤ 8*t + 19) ∨ (8*t + 19 < b ∧ b ≤ 10*t + 20) ∨ (10*t + 20 < b ∧ b ≤ 10*t + 22) ∨ (10*t + 22 < b ∧ b ≤ 12*t + 26) ∨ (12*t + 26 < b ∧ b ≤ 16*t + 32) ∨ (16*t + 32 < b ∧ b ≤ 16*t + 34) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe6 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe6 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 2 ∨ (2 < b ∧ b ≤ 4*t + 7) ∨ (4*t + 7 < b ∧ b ≤ 6*t + 11) ∨ (6*t + 11 < b ∧ b ≤ 6*t + 14) ∨ (6*t + 14 < b ∧ b ≤ 8*t + 15) ∨ (8*t + 15 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 10*t + 22) ∨ (10*t + 22 < b ∧ b ≤ 12*t + 26) ∨ (12*t + 26 < b ∧ b ≤ 16*t + 34) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe6 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe6 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega

theorem stepB {b : ℕ} (h1 : 2 ≤ b) (h2 : b ≤ 16*t + 33 + 1) (hv : V t b < V t (16*t + 36 - b)) :
    (H t (16*t + 36 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 3 ∨ (3 < b ∧ b ≤ 4*t + 8) ∨ (4*t + 8 < b ∧ b ≤ 6*t + 12) ∨ (6*t + 12 < b ∧ b ≤ 6*t + 15) ∨ (6*t + 15 < b ∧ b ≤ 8*t + 16) ∨ (8*t + 16 < b ∧ b ≤ 8*t + 19) ∨ (8*t + 19 < b ∧ b ≤ 10*t + 20) ∨ (10*t + 20 < b ∧ b ≤ 10*t + 22) ∨ (10*t + 22 < b ∧ b ≤ 12*t + 26) ∨ (12*t + 26 < b ∧ b ≤ 16*t + 32) ∨ (16*t + 32 < b ∧ b ≤ 16*t + 34) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), ve5 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe6 (by omega) (by omega) (by omega)]; omega
    · rw [ve0 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe6 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe5 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve4 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xe4 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xe2 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), ve3 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xe3 (by omega) (by omega) (by omega)]; omega
    · rw [ve3 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe3 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe4 p (by omega) (by omega), xe2 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe5 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve4 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe6 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [ve5 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe6 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 4*t + 7 ∨ (4*t + 7 < b ∧ b ≤ 6*t + 11) ∨ (6*t + 11 < b ∧ b ≤ 8*t + 15) ∨ (8*t + 15 < b ∧ b ≤ 8*t + 17) ∨ (8*t + 17 < b ∧ b ≤ 8*t + 20) ∨ (8*t + 20 < b ∧ b ≤ 10*t + 24) ∨ (10*t + 24 < b ∧ b ≤ 12*t + 28) ∨ (12*t + 28 < b ∧ b ≤ 16*t + 34) := by omega
    rcases hb with hb | hb | hb | hb | hb | hb | hb | hb
    · rw [vo0 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo2 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo2 p (by omega) (by omega), xo3 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo3 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo2 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo2 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo3 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo3 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega

theorem states {i : ℕ} (h1 : 1 ≤ i) (h2 : 2 * i + 3 ≤ 16*t + 33) :
    ((H t (16*t + 34 - i) % 3 = 1 ∨ H t (2 + i) % 3 = 1) ∧ S t (i - 1) ≠ 2 ∧ S t i = 0) ∨
    (H t (16*t + 34 - i) % 3 ≠ 1 ∧ H t (2 + i) % 3 ≠ 1 ∧ S t i = (S t (i - 1) + 1) % 3) := by
  rcases Nat.mod_two_eq_zero_or_one i with p | p
  · have hi : i ≤ 4*t + 6 ∨ (4*t + 6 < i ∧ i ≤ 4*t + 8) ∨ (4*t + 8 < i ∧ i ≤ 6*t + 10) ∨ (6*t + 10 < i ∧ i ≤ 6*t + 12) ∨ (6*t + 12 < i ∧ i ≤ 6*t + 14) ∨ (6*t + 14 < i ∧ i ≤ 8*t + 15) := by omega
    rcases hi with hi | hi | hi | hi | hi | hi
    · rw [xe6 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe5 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe5 (by omega) (by omega) (by omega), xe1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe4 (by omega) (by omega) (by omega), xe2 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe3 (by omega) (by omega) (by omega), xe2 (by omega) (by omega) (by omega), s3 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xe3 (by omega) (by omega) (by omega), xe2 (by omega) (by omega) (by omega), s3 (i := i) (by omega) (by omega), s3 (i := i - 1) (by omega) (by omega)]; omega
  · have hi : i ≤ 4*t + 5 ∨ (4*t + 5 < i ∧ i ≤ 4*t + 7) ∨ (4*t + 7 < i ∧ i ≤ 6*t + 9) ∨ (6*t + 9 < i ∧ i ≤ 6*t + 11) ∨ (6*t + 11 < i ∧ i ≤ 6*t + 13) ∨ (6*t + 13 < i ∧ i ≤ 8*t + 15) := by omega
    rcases hi with hi | hi | hi | hi | hi | hi
    · rw [xo3 (by omega) (by omega) (by omega), xo0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo1 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo2 (by omega) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo2 (by omega) (by omega) (by omega), s2 (i := i) (by omega) (by omega), s2 (i := i - 1) (by omega) (by omega)]; omega
    · rw [xo3 (by omega) (by omega) (by omega), xo2 (by omega) (by omega) (by omega), s3 (i := i) (by omega) (by omega), s3 (i := i - 1) (by omega) (by omega)]; omega

theorem sums {s : ℕ} (h1 : 3 ≤ s) (h2 : s < 2 * (16*t + 33) + (16*t + 33) % 2)
    (h3 : s ≤ 16*t + 33 ∧ s % 2 = (16*t + 33) % 2 ∨ 16*t + 33 < s ∧ s % 2 ≠ (16*t + 33) % 2) :
    ∃ j, 1 ≤ j ∧ j ≤ 16*t + 33 ∧ U t j + U t (j + 1) = s := by
  have h4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · have hs : s ≤ 32*t + 64 := by omega
    refine ⟨7*t + 15 + (s - (16*t + 36)) / 4, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u3 (by omega) (by omega)]; omega
  · have hs : s ≤ 8*t + 13 ∨ (8*t + 13 < s ∧ s ≤ 8*t + 17) ∨ (8*t + 17 < s ∧ s ≤ 12*t + 21) ∨ (12*t + 21 < s ∧ s ≤ 12*t + 25) ∨ (12*t + 25 < s ∧ s ≤ 16*t + 29) ∨ (16*t + 29 < s ∧ s ≤ 16*t + 33) := by omega
    rcases hs with hs | hs | hs | hs | hs | hs
    · refine ⟨3*t + 7 + (s - (3)) / 2, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨3*t + 6, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨11*t + 24 + (s - (8*t + 19)) / 2, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨7*t + 14, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨t + 3 + (s - (12*t + 27)) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨t + 2, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u1 (by omega) (by omega)]; omega
  · have hs : s ≤ 16*t + 34 ∨ (16*t + 34 < s ∧ s ≤ 20*t + 38) ∨ (20*t + 38 < s ∧ s ≤ 20*t + 42) ∨ (20*t + 42 < s ∧ s ≤ 32*t + 62) ∨ (32*t + 62 < s ∧ s ≤ 32*t + 66) := by omega
    rcases hs with hs | hs | hs | hs | hs
    · refine ⟨13*t + 27, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨1 + (s - (16*t + 38)) / 4, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u0 (by omega) (by omega)]; omega
    · refine ⟨11*t + 23, by omega, by omega, ?_⟩; rw [u3 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨13*t + 28 + (s - (20*t + 46)) / 4, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨16*t + 33, by omega, by omega, ?_⟩; rw [u5 (by omega) (by omega), u6 (by omega) (by omega)]; omega
  · have hs : s ≤ 8*t + 15 ∨ (8*t + 15 < s ∧ s ≤ 12*t + 23) ∨ (12*t + 23 < s ∧ s ≤ 16*t + 31) := by omega
    rcases hs with hs | hs | hs
    · refine ⟨3*t + 7 + (s - (3)) / 2, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨11*t + 24 + (s - (8*t + 19)) / 2, by omega, by omega, ?_⟩; rw [u4 (by omega) (by omega), u4 (by omega) (by omega)]; omega
    · refine ⟨t + 3 + (s - (12*t + 27)) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega

end

def order (t : ℕ) : Ord (16*t + 33) where
  u := U t
  v := V t
  u_mem j h1 h2 := ⟨(vu h1 (by omega)).1.1, (vu h1 (by omega)).1.2 h2⟩
  v_mem b h1 h2 := ⟨(uv h1 (by omega)).1.1, (uv h1 (by omega)).1.2 h2⟩
  vu j h1 h2 := (vu h1 (by omega)).2
  uv b h1 h2 := (uv h1 (by omega)).2
  u_top := by rw [u6 (by omega) (by omega)]
  v_top := by rw [ve5 (by omega) (by omega) (by omega)]

def good (t : ℕ) : (order t).Good where
  H := H t
  st := S t
  step b b' h1 h2 h1' h2' hs hv := by
    rcases hs with hs | hs
    · obtain rfl : b' = 16*t + 35 - b := by omega
      exact stepA (by omega) h2 hv
    · obtain rfl : b' = 16*t + 36 - b := by omega
      exact stepB (by omega) h2 hv
  H1 := by rw [xo0 (by omega) (by omega) (by omega)]; rfl
  Hz := by
    have e : (16*t + 33 + 3) / 2 = 8*t + 18 := by omega
    rw [e, xe3 (by omega) (by omega) (by omega)]; rfl
  vz := by
    have e : (16*t + 33 + 3) / 2 = 8*t + 18 := by omega
    rw [e]; refine (ve3 (by omega) (by omega) (by omega)).trans ?_; omega
  h3 := by omega
  st0 := by rw [s0 (by omega) (by omega)]
  st_step i h1 h2 := states h1 h2
  st_last := by
    have e : (16*t + 33 - 3) / 2 = 8*t + 15 := by omega
    left; refine ⟨by omega, ?_⟩; rw [e, s3 (by omega) (by omega)]; omega
  sums s h1 h2 h3 := sums h1 h2 h3

theorem covers (t : ℕ) : Covers (4 * (16*t + 33) + 5) := (order t).covers (good t)

end DudeneyRoundTable.Odd03
