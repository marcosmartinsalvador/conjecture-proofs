import conjectures.dudeney_round_table.OddDone

/-! The blocks for `h = 4*t + 7` stand in this order: [2*t + 5 .. 4*t + 7, step 2] [1 .. 2*t + 4] [2*t + 6 .. 4*t + 6, step 2].
Written by `scripts/lean/lean.py`. -/

namespace DudeneyRoundTable.Odd01

def U (t j : ℕ) : ℕ :=
  if j ≤ t + 2 then 2*t + 5 + 2 * (j - (1))
  else if j ≤ 3*t + 6 then 1 + (j - (t + 3))
  else if j ≤ 4*t + 7 then 2*t + 6 + 2 * (j - (3*t + 7))
  else 4*t + 7 + 1

def V (t b : ℕ) : ℕ :=
  if b % 2 = 0 then
    if b ≤ 2*t + 4 then t + 3 + (b - (1))
    else if b ≤ 4*t + 6 then 3*t + 7 + (b - (2*t + 6)) / 2
    else 4*t + 8
  else
    if b ≤ 2*t + 3 then t + 3 + (b - (1))
    else 1 + (b - (2*t + 5)) / 2

def H (t b : ℕ) : ℤ :=
  if b % 2 = 0 then
    if b ≤ 2*t + 4 then 0
    else 1
  else
    if b ≤ 2*t + 3 then 0
    else -1

def S (t i : ℕ) : ℕ :=
  (i - (0)) % 2

section
variable {t : ℕ}

theorem u0 {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ t + 2) : U t j = 2*t + 5 + 2 * (j - (1)) := by
  unfold U; rw [ite_eq_left h2]
theorem u1 {j : ℕ} (h1 : t + 3 ≤ j) (h2 : j ≤ 3*t + 6) : U t j = 1 + (j - (t + 3)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem u2 {j : ℕ} (h1 : 3*t + 7 ≤ j) (h2 : j ≤ 4*t + 7) : U t j = 2*t + 6 + 2 * (j - (3*t + 7)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u3 {j : ℕ} (h1 : 4*t + 8 ≤ j) (h2 : j ≤ 4*t + 8) : U t j = 4*t + 8 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem ve0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 4) : V t b = t + 3 + (b - (1)) := by
  unfold V; rw [ite_eq_left p, ite_eq_left h2]
theorem ve1 {b : ℕ} (p : b % 2 = 0) (h1 : 2*t + 5 ≤ b) (h2 : b ≤ 4*t + 6) : V t b = 3*t + 7 + (b - (2*t + 6)) / 2 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_left h2]
theorem ve2 {b : ℕ} (p : b % 2 = 0) (h1 : 4*t + 7 ≤ b) (h2 : b ≤ 4*t + 8) : V t b = 4*t + 8 := by
  unfold V; rw [ite_eq_left p, ite_eq_right (by omega), ite_eq_right (by omega)]
theorem vo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 3) : V t b = t + 3 + (b - (1)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem vo1 {b : ℕ} (p : b % 2 = 1) (h1 : 2*t + 4 ≤ b) (h2 : b ≤ 4*t + 7) : V t b = 1 + (b - (2*t + 5)) / 2 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem xe0 {b : ℕ} (p : b % 2 = 0) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 4) : H t b = 0 := by
  unfold H; rw [ite_eq_left p, ite_eq_left h2]
theorem xe1 {b : ℕ} (p : b % 2 = 0) (h1 : 2*t + 5 ≤ b) (h2 : b ≤ 4*t + 8) : H t b = 1 := by
  unfold H; rw [ite_eq_left p, ite_eq_right (by omega)]
theorem xo0 {b : ℕ} (p : b % 2 = 1) (_ : 1 ≤ b) (h2 : b ≤ 2*t + 3) : H t b = 0 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem xo1 {b : ℕ} (p : b % 2 = 1) (h1 : 2*t + 4 ≤ b) (h2 : b ≤ 4*t + 7) : H t b = -1 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
theorem s0 {i : ℕ} (_ : 0 ≤ i) (h2 : i ≤ 2*t + 2) : S t i = (i - (0)) % 2 := by
  rfl

theorem vu {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 4*t + 7 + 1) : (1 ≤ U t j ∧ (j ≤ 4*t + 7 → U t j ≤ 4*t + 7)) ∧ V t (U t j) = j := by
  have hj : j ≤ t + 2 ∨ (t + 2 < j ∧ j ≤ 3*t + 6) ∨ (3*t + 6 < j ∧ j ≤ 4*t + 7) ∨ (4*t + 7 < j ∧ j ≤ 4*t + 8) := by omega
  rcases hj with hj | hj | hj | hj
  · rw [u0 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [vo1 (by omega) (by omega) (by omega)]; omega
  · rw [u1 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (1 + (j - (t + 3))) with p | p
    · rw [ve0 p (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega)]; omega
  · rw [u2 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve1 (by omega) (by omega) (by omega)]; omega
  · rw [u3 (by omega) (by omega)]; refine ⟨by omega, ?_⟩
    rw [ve2 (by omega) (by omega) (by omega)]; omega

theorem uv {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 4*t + 7 + 1) : (1 ≤ V t b ∧ (b ≤ 4*t + 7 → V t b ≤ 4*t + 7)) ∧ U t (V t b) = b := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 2*t + 4 ∨ (2*t + 4 < b ∧ b ≤ 4*t + 6) ∨ (4*t + 6 < b ∧ b ≤ 4*t + 8) := by omega
    rcases hb with hb | hb | hb
    · rw [ve0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega
  · have hb : b ≤ 2*t + 3 ∨ (2*t + 3 < b ∧ b ≤ 4*t + 8) := by omega
    rcases hb with hb | hb
    · rw [vo0 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega

theorem stepA {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 4*t + 7 + 1) (hv : V t b < V t (4*t + 9 - b)) :
    (H t (4*t + 9 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 2*t + 4 ∨ (2*t + 4 < b ∧ b ≤ 4*t + 6) ∨ (4*t + 6 < b ∧ b ≤ 4*t + 8) := by omega
    rcases hb with hb | hb | hb
    · rw [ve0 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 2 ∨ (2 < b ∧ b ≤ 2*t + 3) ∨ (2*t + 3 < b ∧ b ≤ 4*t + 8) := by omega
    rcases hb with hb | hb | hb
    · rw [vo0 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo0 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega

theorem stepB {b : ℕ} (h1 : 2 ≤ b) (h2 : b ≤ 4*t + 7 + 1) (hv : V t b < V t (4*t + 10 - b)) :
    (H t (4*t + 10 - b) - H t b) % 3 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one b with p | p
  · have hb : b ≤ 3 ∨ (3 < b ∧ b ≤ 2*t + 4) ∨ (2*t + 4 < b ∧ b ≤ 4*t + 6) ∨ (4*t + 6 < b ∧ b ≤ 4*t + 8) := by omega
    rcases hb with hb | hb | hb | hb
    · rw [ve0 p (by omega) (by omega), ve2 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve0 p (by omega) (by omega), ve1 (by omega) (by omega) (by omega)] at hv; rw [xe0 p (by omega) (by omega), xe1 (by omega) (by omega) (by omega)]; omega
    · rw [ve1 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
    · rw [ve2 p (by omega) (by omega), ve0 (by omega) (by omega) (by omega)] at hv; rw [xe1 p (by omega) (by omega), xe0 (by omega) (by omega) (by omega)]; omega
  · have hb : b ≤ 2*t + 3 ∨ (2*t + 3 < b ∧ b ≤ 2*t + 6) ∨ (2*t + 6 < b ∧ b ≤ 4*t + 8) := by omega
    rcases hb with hb | hb | hb
    · rw [vo0 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xo0 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), vo1 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo1 (by omega) (by omega) (by omega)]; omega
    · rw [vo1 p (by omega) (by omega), vo0 (by omega) (by omega) (by omega)] at hv; rw [xo1 p (by omega) (by omega), xo0 (by omega) (by omega) (by omega)]; omega

theorem states {i : ℕ} (h1 : 1 ≤ i) (h2 : 2 * i + 3 ≤ 4*t + 7) :
    ((H t (4*t + 8 - i) % 3 = 1 ∨ H t (2 + i) % 3 = 1) ∧ S t (i - 1) ≠ 2 ∧ S t i = 0) ∨
    (H t (4*t + 8 - i) % 3 ≠ 1 ∧ H t (2 + i) % 3 ≠ 1 ∧ S t i = (S t (i - 1) + 1) % 3) := by
  rcases Nat.mod_two_eq_zero_or_one i with p | p
  · have hi : i ≤ 2*t + 2 := by omega
    rw [xe1 (by omega) (by omega) (by omega), xe0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega
  · have hi : i ≤ 2*t + 2 := by omega
    rw [xo1 (by omega) (by omega) (by omega), xo0 (by omega) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i - 1) (by omega) (by omega)]; omega

theorem sums {s : ℕ} (h1 : 3 ≤ s) (h2 : s < 2 * (4*t + 7) + (4*t + 7) % 2)
    (h3 : s ≤ 4*t + 7 ∧ s % 2 = (4*t + 7) % 2 ∨ 4*t + 7 < s ∧ s % 2 ≠ (4*t + 7) % 2) :
    ∃ j, 1 ≤ j ∧ j ≤ 4*t + 7 ∧ U t j + U t (j + 1) = s := by
  have h4 : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4 | h4
  · have hs : s ≤ 4*t + 8 ∨ (4*t + 8 < s ∧ s ≤ 8*t + 12) := by omega
    rcases hs with hs | hs
    · refine ⟨t + 2, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨1 + (s - (4*t + 12)) / 4, by omega, by omega, ?_⟩; rw [u0 (by omega) (by omega), u0 (by omega) (by omega)]; omega
  · have hs : s ≤ 4*t + 5 := by omega
    refine ⟨t + 3 + (s - (3)) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega
  · have hs : s ≤ 4*t + 10 ∨ (4*t + 10 < s ∧ s ≤ 8*t + 10) ∨ (8*t + 10 < s ∧ s ≤ 8*t + 14) := by omega
    rcases hs with hs | hs | hs
    · refine ⟨3*t + 6, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨3*t + 7 + (s - (4*t + 14)) / 4, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨4*t + 7, by omega, by omega, ?_⟩; rw [u2 (by omega) (by omega), u3 (by omega) (by omega)]; omega
  · have hs : s ≤ 4*t + 7 := by omega
    refine ⟨t + 3 + (s - (3)) / 2, by omega, by omega, ?_⟩; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega

end

def order (t : ℕ) : Ord (4*t + 7) where
  u := U t
  v := V t
  u_mem j h1 h2 := ⟨(vu h1 (by omega)).1.1, (vu h1 (by omega)).1.2 h2⟩
  v_mem b h1 h2 := ⟨(uv h1 (by omega)).1.1, (uv h1 (by omega)).1.2 h2⟩
  vu j h1 h2 := (vu h1 (by omega)).2
  uv b h1 h2 := (uv h1 (by omega)).2
  u_top := by rw [u3 (by omega) (by omega)]
  v_top := by rw [ve2 (by omega) (by omega) (by omega)]

def good (t : ℕ) : (order t).Good where
  H := H t
  st := S t
  step b b' h1 h2 h1' h2' hs hv := by
    rcases hs with hs | hs
    · obtain rfl : b' = 4*t + 9 - b := by omega
      exact stepA (by omega) h2 hv
    · obtain rfl : b' = 4*t + 10 - b := by omega
      exact stepB (by omega) h2 hv
  H1 := by rw [xo0 (by omega) (by omega) (by omega)]; rfl
  Hz := by
    have e : (4*t + 7 + 3) / 2 = 2*t + 5 := by omega
    rw [e, xo1 (by omega) (by omega) (by omega)]; rfl
  vz := by
    have e : (4*t + 7 + 3) / 2 = 2*t + 5 := by omega
    rw [e]; refine (vo1 (by omega) (by omega) (by omega)).trans ?_; omega
  h3 := by omega
  st0 := by rw [s0 (by omega) (by omega)]
  st_step i h1 h2 := states h1 h2
  st_last := by
    have e : (4*t + 7 - 3) / 2 = 2*t + 2 := by omega
    left; refine ⟨by omega, ?_⟩; rw [e, s0 (by omega) (by omega)]; omega
  sums s h1 h2 h3 := sums h1 h2 h3

theorem covers (t : ℕ) : Covers (4 * (4*t + 7) + 5) := (order t).covers (good t)

end DudeneyRoundTable.Odd01
