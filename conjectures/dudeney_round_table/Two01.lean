import conjectures.dudeney_round_table.TwoDone

/-! `r = 2h` with `h = 12*t + 15`. The blocks stand in this order (places from 0): 0 [6*t + 7 .. 3*t + 5] [3*t + 3 .. 1] [6*t + 8 .. 9*t + 11] 3*t + 4 [9*t + 12 .. 12*t + 14].
Written by `scripts/lean/lean2.py`. -/

namespace DudeneyRoundTable.Two01

def U (t j : ℕ) : ℕ :=
  if j ≤ 1 then 0
  else if j ≤ 3*t + 4 then 6*t + 7 - (j - (2))
  else if j ≤ 6*t + 7 then 3*t + 3 - (j - (3*t + 5))
  else if j ≤ 9*t + 11 then 6*t + 8 + (j - (6*t + 8))
  else if j ≤ 9*t + 12 then 3*t + 4
  else 9*t + 12 + (j - (9*t + 13))

def V (t b : ℕ) : ℕ :=
  if b ≤ 0 then 1
  else if b ≤ 3*t + 3 then 3*t + 5 + (3*t + 3 - b)
  else if b ≤ 3*t + 4 then 9*t + 12
  else if b ≤ 6*t + 7 then 2 + (6*t + 7 - b)
  else if b ≤ 9*t + 11 then 6*t + 8 + (b - (6*t + 8))
  else 9*t + 13 + (b - (9*t + 12))

def H (t b : ℕ) : ℤ :=
  if b ≤ 3*t + 3 then 2
  else if b ≤ 3*t + 4 then 4
  else if b ≤ 6*t + 7 then 2
  else 3

def S (t i : ℕ) : ℕ :=
  if i ≤ 3*t + 3 then (i - (0) + 1) % 3
  else (i - (3*t + 4) + 0) % 3

section
variable {t : ℕ}

theorem u0 {j : ℕ} (_ : 1 ≤ j) (h2 : j ≤ 1) : U t j = 0 := by
  unfold U; rw [ite_eq_left h2]
theorem u1 {j : ℕ} (h1 : 2 ≤ j) (h2 : j ≤ 3*t + 4) : U t j = 6*t + 7 - (j - (2)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem u2 {j : ℕ} (h1 : 3*t + 5 ≤ j) (h2 : j ≤ 6*t + 7) : U t j = 3*t + 3 - (j - (3*t + 5)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u3 {j : ℕ} (h1 : 6*t + 8 ≤ j) (h2 : j ≤ 9*t + 11) : U t j = 6*t + 8 + (j - (6*t + 8)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u4 {j : ℕ} (h1 : 9*t + 12 ≤ j) (h2 : j ≤ 9*t + 12) : U t j = 3*t + 4 := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem u5 {j : ℕ} (h1 : 9*t + 13 ≤ j) (h2 : j ≤ 12*t + 15) : U t j = 9*t + 12 + (j - (9*t + 13)) := by
  unfold U; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem v0 {b : ℕ} (_ : 0 ≤ b) (h2 : b ≤ 0) : V t b = 1 := by
  unfold V; rw [ite_eq_left h2]
theorem v1 {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 3*t + 3) : V t b = 3*t + 5 + (3*t + 3 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem v2 {b : ℕ} (h1 : 3*t + 4 ≤ b) (h2 : b ≤ 3*t + 4) : V t b = 9*t + 12 := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem v3 {b : ℕ} (h1 : 3*t + 5 ≤ b) (h2 : b ≤ 6*t + 7) : V t b = 2 + (6*t + 7 - b) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem v4 {b : ℕ} (h1 : 6*t + 8 ≤ b) (h2 : b ≤ 9*t + 11) : V t b = 6*t + 8 + (b - (6*t + 8)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem v5 {b : ℕ} (h1 : 9*t + 12 ≤ b) (h2 : b ≤ 12*t + 14) : V t b = 9*t + 13 + (b - (9*t + 12)) := by
  unfold V; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem x0 {b : ℕ} (_ : 0 ≤ b) (h2 : b ≤ 3*t + 3) : H t b = 2 := by
  unfold H; rw [ite_eq_left h2]
theorem x1 {b : ℕ} (h1 : 3*t + 4 ≤ b) (h2 : b ≤ 3*t + 4) : H t b = 4 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_left h2]
theorem x2 {b : ℕ} (h1 : 3*t + 5 ≤ b) (h2 : b ≤ 6*t + 7) : H t b = 2 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
theorem x3 {b : ℕ} (h1 : 6*t + 8 ≤ b) (h2 : b ≤ 12*t + 14) : H t b = 3 := by
  unfold H; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
theorem s0 {i : ℕ} (_ : 0 ≤ i) (h2 : i ≤ 3*t + 3) : S t i = (i - (0) + 1) % 3 := by
  unfold S; rw [ite_eq_left h2]
theorem s1 {i : ℕ} (h1 : 3*t + 4 ≤ i) (h2 : i ≤ 6*t + 7) : S t i = (i - (3*t + 4) + 0) % 3 := by
  unfold S; rw [ite_eq_right (by omega)]

theorem vu {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 12*t + 15) : U t j < 12*t + 15 ∧ V t (U t j) = j := by
  have hj : j ≤ 1 ∨ (1 < j ∧ j ≤ 3*t + 4) ∨ (3*t + 4 < j ∧ j ≤ 6*t + 7) ∨ (6*t + 7 < j ∧ j ≤ 9*t + 11) ∨ (9*t + 11 < j ∧ j ≤ 9*t + 12) ∨ (9*t + 12 < j ∧ j ≤ 12*t + 15) := by omega
  rcases hj with hj | hj | hj | hj | hj | hj
  · rw [u0 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [v0 (by omega) (by omega)]; omega
  · rw [u1 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [v3 (by omega) (by omega)]; omega
  · rw [u2 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [v1 (by omega) (by omega)]; omega
  · rw [u3 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [v4 (by omega) (by omega)]; omega
  · rw [u4 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [v2 (by omega) (by omega)]; omega
  · rw [u5 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [v5 (by omega) (by omega)]; omega

theorem uv {b : ℕ} (h2 : b < 12*t + 15) : (1 ≤ V t b ∧ V t b ≤ 12*t + 15) ∧ U t (V t b) = b := by
  have hb : b ≤ 0 ∨ (0 < b ∧ b ≤ 3*t + 3) ∨ (3*t + 3 < b ∧ b ≤ 3*t + 4) ∨ (3*t + 4 < b ∧ b ≤ 6*t + 7) ∨ (6*t + 7 < b ∧ b ≤ 9*t + 11) ∨ (9*t + 11 < b ∧ b ≤ 12*t + 14) := by omega
  rcases hb with hb | hb | hb | hb | hb | hb
  · rw [v0 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u0 (by omega) (by omega)]; omega
  · rw [v1 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u2 (by omega) (by omega)]; omega
  · rw [v2 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u4 (by omega) (by omega)]; omega
  · rw [v3 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u1 (by omega) (by omega)]; omega
  · rw [v4 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u3 (by omega) (by omega)]; omega
  · rw [v5 (by omega) (by omega)]; refine ⟨by omega, ?_⟩; rw [u5 (by omega) (by omega)]; omega

theorem stepA {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 12*t + 14) (hv : V t b < V t (12*t + 15 - b)) :
    (H t (12*t + 15 - b) - H t b) % 3 = 1 := by
  have hb : b ≤ 3*t + 3 ∨ (3*t + 3 < b ∧ b ≤ 3*t + 4) ∨ (3*t + 4 < b ∧ b ≤ 6*t + 7) ∨ (6*t + 7 < b ∧ b ≤ 9*t + 10) ∨ (9*t + 10 < b ∧ b ≤ 9*t + 11) ∨ (9*t + 11 < b ∧ b ≤ 12*t + 14) := by omega
  rcases hb with hb | hb | hb | hb | hb | hb
  · rw [v1 (by omega) (by omega), v5 (by omega) (by omega)] at hv; rw [x0 (b := b) (by omega) (by omega), x3 (b := 12*t + 15 - b) (by omega) (by omega)]; omega
  · rw [v2 (by omega) (by omega), v4 (by omega) (by omega)] at hv; rw [x1 (b := b) (by omega) (by omega), x3 (b := 12*t + 15 - b) (by omega) (by omega)]; omega
  · rw [v3 (by omega) (by omega), v4 (by omega) (by omega)] at hv; rw [x2 (b := b) (by omega) (by omega), x3 (b := 12*t + 15 - b) (by omega) (by omega)]; omega
  · rw [v4 (by omega) (by omega), v3 (by omega) (by omega)] at hv; rw [x3 (b := b) (by omega) (by omega), x2 (b := 12*t + 15 - b) (by omega) (by omega)]; omega
  · rw [v4 (by omega) (by omega), v2 (by omega) (by omega)] at hv; rw [x3 (b := b) (by omega) (by omega), x1 (b := 12*t + 15 - b) (by omega) (by omega)]; omega
  · rw [v5 (by omega) (by omega), v1 (by omega) (by omega)] at hv; rw [x3 (b := b) (by omega) (by omega), x0 (b := 12*t + 15 - b) (by omega) (by omega)]; omega

theorem stepB {b : ℕ} (h1 : 0 ≤ b) (h2 : b ≤ 12*t + 14) (hv : V t b < V t (12*t + 14 - b)) :
    (H t (12*t + 14 - b) - H t b) % 3 = 1 := by
  have hb : b ≤ 0 ∨ (0 < b ∧ b ≤ 3*t + 2) ∨ (3*t + 2 < b ∧ b ≤ 3*t + 3) ∨ (3*t + 3 < b ∧ b ≤ 3*t + 4) ∨ (3*t + 4 < b ∧ b ≤ 6*t + 6) ∨ (6*t + 6 < b ∧ b ≤ 6*t + 7) ∨ (6*t + 7 < b ∧ b ≤ 9*t + 9) ∨ (9*t + 9 < b ∧ b ≤ 9*t + 10) ∨ (9*t + 10 < b ∧ b ≤ 9*t + 11) ∨ (9*t + 11 < b ∧ b ≤ 12*t + 13) ∨ (12*t + 13 < b ∧ b ≤ 12*t + 14) := by omega
  rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · rw [v0 (by omega) (by omega), v5 (by omega) (by omega)] at hv; rw [x0 (b := b) (by omega) (by omega), x3 (b := 12*t + 14 - b) (by omega) (by omega)]; omega
  · rw [v1 (by omega) (by omega), v5 (by omega) (by omega)] at hv; rw [x0 (b := b) (by omega) (by omega), x3 (b := 12*t + 14 - b) (by omega) (by omega)]; omega
  · rw [v1 (by omega) (by omega), v4 (by omega) (by omega)] at hv; rw [x0 (b := b) (by omega) (by omega), x3 (b := 12*t + 14 - b) (by omega) (by omega)]; omega
  · rw [v2 (by omega) (by omega), v4 (by omega) (by omega)] at hv; rw [x1 (b := b) (by omega) (by omega), x3 (b := 12*t + 14 - b) (by omega) (by omega)]; omega
  · rw [v3 (by omega) (by omega), v4 (by omega) (by omega)] at hv; rw [x2 (b := b) (by omega) (by omega), x3 (b := 12*t + 14 - b) (by omega) (by omega)]; omega
  · rw [v3 (by omega) (by omega), v3 (by omega) (by omega)] at hv; rw [x2 (b := b) (by omega) (by omega), x2 (b := 12*t + 14 - b) (by omega) (by omega)]; omega
  · rw [v4 (by omega) (by omega), v3 (by omega) (by omega)] at hv; rw [x3 (b := b) (by omega) (by omega), x2 (b := 12*t + 14 - b) (by omega) (by omega)]; omega
  · rw [v4 (by omega) (by omega), v2 (by omega) (by omega)] at hv; rw [x3 (b := b) (by omega) (by omega), x1 (b := 12*t + 14 - b) (by omega) (by omega)]; omega
  · rw [v4 (by omega) (by omega), v1 (by omega) (by omega)] at hv; rw [x3 (b := b) (by omega) (by omega), x0 (b := 12*t + 14 - b) (by omega) (by omega)]; omega
  · rw [v5 (by omega) (by omega), v1 (by omega) (by omega)] at hv; rw [x3 (b := b) (by omega) (by omega), x0 (b := 12*t + 14 - b) (by omega) (by omega)]; omega
  · rw [v5 (by omega) (by omega), v0 (by omega) (by omega)] at hv; rw [x3 (b := b) (by omega) (by omega), x0 (b := 12*t + 14 - b) (by omega) (by omega)]; omega

theorem states {i : ℕ} (h1 : i ≤ 6*t + 6) :
    ((H t (6*t + 7 - i) % 3 = 1 ∨ H t (6*t + 8 + i) % 3 = 1) ∧ S t i ≠ 2 ∧ S t (i + 1) = 0) ∨
    (H t (6*t + 7 - i) % 3 ≠ 1 ∧ H t (6*t + 8 + i) % 3 ≠ 1 ∧ S t (i + 1) = (S t i + 1) % 3) := by
  have hi : i ≤ 3*t + 2 ∨ (3*t + 2 < i ∧ i ≤ 3*t + 3) ∨ (3*t + 3 < i ∧ i ≤ 6*t + 6) := by omega
  rcases hi with hi | hi | hi
  · rw [x2 (b := 6*t + 7 - i) (by omega) (by omega), x3 (b := 6*t + 8 + i) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s0 (i := i + 1) (by omega) (by omega)]; omega
  · rw [x1 (b := 6*t + 7 - i) (by omega) (by omega), x3 (b := 6*t + 8 + i) (by omega) (by omega), s0 (i := i) (by omega) (by omega), s1 (i := i + 1) (by omega) (by omega)]; omega
  · rw [x0 (b := 6*t + 7 - i) (by omega) (by omega), x3 (b := 6*t + 8 + i) (by omega) (by omega), s1 (i := i) (by omega) (by omega), s1 (i := i + 1) (by omega) (by omega)]; omega

theorem sums {s : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ 12*t + 15 - 2) :
    ∃ j, 1 ≤ j ∧ j < 12*t + 15 ∧ (U t j + U t (j + 1) = s ∨ U t j + U t (j + 1) = s + (12*t + 15)) := by
  rcases Nat.mod_two_eq_zero_or_one s with p | p
  · have hs : s ≤ 6*t + 6 ∨ (6*t + 6 < s ∧ s ≤ 6*t + 8) ∨ (6*t + 8 < s ∧ s ≤ 12*t + 12) := by omega
    rcases hs with hs | hs | hs
    · refine ⟨6*t + 8 + (s + (12*t + 15) - (12*t + 17)) / 2, by omega, by omega, ?_⟩; right; rw [u3 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨3*t + 4, by omega, by omega, ?_⟩; left; rw [u1 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨9*t + 13 + (s + (12*t + 15) - (18*t + 25)) / 2, by omega, by omega, ?_⟩; right; rw [u5 (by omega) (by omega), u5 (by omega) (by omega)]; omega
  · have hs : s ≤ 1 ∨ (1 < s ∧ s ≤ 6*t + 5) ∨ (6*t + 5 < s ∧ s ≤ 6*t + 7) ∨ (6*t + 7 < s ∧ s ≤ 6*t + 9) ∨ (6*t + 9 < s ∧ s ≤ 12*t + 13) := by omega
    rcases hs with hs | hs | hs | hs | hs
    · refine ⟨9*t + 12, by omega, by omega, ?_⟩; right; rw [u4 (by omega) (by omega), u5 (by omega) (by omega)]; omega
    · refine ⟨3*t + 5 + (6*t + 5 - (s)) / 2, by omega, by omega, ?_⟩; left; rw [u2 (by omega) (by omega), u2 (by omega) (by omega)]; omega
    · refine ⟨1, by omega, by omega, ?_⟩; left; rw [u0 (by omega) (by omega), u1 (by omega) (by omega)]; omega
    · refine ⟨6*t + 7, by omega, by omega, ?_⟩; left; rw [u2 (by omega) (by omega), u3 (by omega) (by omega)]; omega
    · refine ⟨2 + (12*t + 13 - (s)) / 2, by omega, by omega, ?_⟩; left; rw [u1 (by omega) (by omega), u1 (by omega) (by omega)]; omega

end

def order (t : ℕ) : Ord2 (12*t + 15) where
  u := U t
  v := V t
  u_mem j h1 h2 := (vu h1 h2).1
  v_mem b h2 := (uv h2).1
  vu j h1 h2 := (vu h1 h2).2
  uv b h2 := (uv h2).2
  u_one := by rw [u0 (by omega) (by omega)]
  odd := by omega
  h3 := by omega

def good (t : ℕ) : (order t).Good where
  H := H t
  st := S t
  u_last := by
    refine (u5 (t := t) (j := 12*t + 15) (by omega) (by omega)).trans ?_; omega
  step b b' h2 h2' hs hv := by
    rcases hs with hs | hs
    · obtain rfl : b' = 12*t + 15 - b := by omega
      exact stepA (by omega) (by omega) hv
    · obtain rfl : b' = 12*t + 14 - b := by omega
      exact stepB (by omega) (by omega) hv
  H0 := by rw [x0 (by omega) (by omega)]; rfl
  Hz := by
    have e : (12*t + 15 - 1) / 2 = 6*t + 7 := by omega
    rw [e, x2 (by omega) (by omega)]; rfl
  st0 := by rw [s0 (by omega) (by omega)]
  st_step i h1 := by
    have e : (12*t + 15 - 1) / 2 = 6*t + 7 := by omega
    have e' : (12*t + 15 + 1) / 2 = 6*t + 8 := by omega
    rw [e, e']; exact states (by omega)
  st_last := by
    have e : (12*t + 15 - 1) / 2 = 6*t + 7 := by omega
    rw [e, s1 (by omega) (by omega)]; omega
  sums s h1 h2 := sums h1 h2

theorem covers (t : ℕ) : Covers (4 * (12*t + 15) + 3) := (order t).covers (good t)

end DudeneyRoundTable.Two01
