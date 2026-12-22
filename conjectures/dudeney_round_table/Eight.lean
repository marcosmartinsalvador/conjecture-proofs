import conjectures.dudeney_round_table.AnySwap

/-! The order for `r = 8q`: units `y, y+3, y+2, y+1`, one longer unit `y, y+3, y+2, y+5, y+4, y+1` in the middle
(at `y = 4q - 3`), and `r - 1, r` at the end. -/

namespace DudeneyRoundTable
namespace Eight

/-- The place of `x`. -/
def P (r x : ℕ) : ℕ :=
  if x % 2 = 1 then x - 1 else if x = r then r - 1 else
  if x % 4 = 2 then (if 2 * x + 12 ≤ r then x + 1 else if 2 * x + 4 = r then x + 3 else x - 3)
  else (if 2 * x ≤ r then x - 3 else x + 1)

/-- The number at place `p`. -/
def L (r p : ℕ) : ℕ :=
  if p % 2 = 0 then p + 1 else if p = r - 1 then r else if 2 * p = r + 2 then p - 3 else
  if p % 4 = 3 then (if 2 * p + 10 ≤ r then p - 1 else p + 3) else (if 2 * p + 6 ≤ r then p + 3 else p - 1)

/-- The sign at `x` changes after `x + b x`. -/
def b (r x : ℕ) : ℕ :=
  if 2 * x + 2 = r then 3 else if 2 * x + 4 = r then 4 else
  if x % 4 = 3 then (if 2 * x < r then 1 else 0) else if x % 4 = 1 then (if r < 2 * x then 1 else 0) else
  if x % 4 = 2 then (if 2 * x < r then 2 else 0) else (if r ≤ 2 * x then 2 else 0)

theorem b_spec (r x : ℕ) : (2 * x + 2 = r ∧ b r x = 3) ∨ (2 * x + 4 = r ∧ b r x = 4) ∨
    (2 * x + 2 ≠ r ∧ 2 * x + 4 ≠ r ∧ x % 4 = 3 ∧ 2 * x < r ∧ b r x = 1) ∨ (x % 4 = 3 ∧ r ≤ 2 * x ∧ b r x = 0) ∨
    (x % 4 = 1 ∧ 2 * x + 2 ≠ r ∧ 2 * x + 4 ≠ r ∧ 2 * x ≤ r ∧ b r x = 0) ∨ (x % 4 = 1 ∧ r < 2 * x ∧ b r x = 1) ∨
    (2 * x + 2 ≠ r ∧ 2 * x + 4 ≠ r ∧ x % 4 = 2 ∧ 2 * x < r ∧ b r x = 2) ∨ (x % 4 = 2 ∧ r ≤ 2 * x ∧ b r x = 0) ∨
    (2 * x + 2 ≠ r ∧ 2 * x + 4 ≠ r ∧ x % 4 = 0 ∧ 2 * x < r ∧ b r x = 0) ∨ (x % 4 = 0 ∧ r ≤ 2 * x ∧ b r x = 2) := by
  unfold b; split_ifs <;> first
    | (left; omega)
    | (right; left; omega)
    | (right; right; left; omega)
    | (right; right; right; left; omega)
    | (right; right; right; right; left; omega)
    | (right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; right; right; right; omega)

def K (r x y : ℕ) : Prop := (x % 2 = 1 ∧ x + b r x < y) ∨ (x % 2 = 0 ∧ y ≤ x + b r x)

def Z (r x : ℕ) : Prop :=
  (x % 4 = 3 ∧ 2 * x < r) ∨ (x % 4 = 1 ∧ r < 2 * x) ∨ (x % 2 = 0 ∧ 2 * x ≤ r + 4 ∧ 2 * x + 4 ≠ r)

theorem P_spec (r x : ℕ) : (x % 2 = 1 ∧ P r x = x - 1) ∨ (x % 2 = 0 ∧ x = r ∧ P r x = r - 1) ∨
    (x % 4 = 2 ∧ x ≠ r ∧ 2 * x + 12 ≤ r ∧ P r x = x + 1) ∨ (x % 4 = 2 ∧ x ≠ r ∧ 2 * x + 4 = r ∧ P r x = x + 3) ∨
    (x % 4 = 2 ∧ x ≠ r ∧ r < 2 * x + 12 ∧ 2 * x + 4 ≠ r ∧ P r x = x - 3) ∨
    (x % 4 = 0 ∧ x ≠ r ∧ 2 * x ≤ r ∧ P r x = x - 3) ∨ (x % 4 = 0 ∧ x ≠ r ∧ r < 2 * x ∧ P r x = x + 1) := by
  unfold P; split_ifs <;> first
    | (left; omega)
    | (right; left; omega)
    | (right; right; left; omega)
    | (right; right; right; left; omega)
    | (right; right; right; right; left; omega)
    | (right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; omega)

theorem L_spec (r p : ℕ) : (p % 2 = 0 ∧ L r p = p + 1) ∨ (p % 2 = 1 ∧ p = r - 1 ∧ L r p = r) ∨
    (p % 2 = 1 ∧ p ≠ r - 1 ∧ 2 * p = r + 2 ∧ L r p = p - 3) ∨
    (p % 4 = 3 ∧ p ≠ r - 1 ∧ 2 * p ≠ r + 2 ∧ 2 * p + 10 ≤ r ∧ L r p = p - 1) ∨
    (p % 4 = 3 ∧ p ≠ r - 1 ∧ 2 * p ≠ r + 2 ∧ r < 2 * p + 10 ∧ L r p = p + 3) ∨
    (p % 4 = 1 ∧ p ≠ r - 1 ∧ 2 * p ≠ r + 2 ∧ 2 * p + 6 ≤ r ∧ L r p = p + 3) ∨
    (p % 4 = 1 ∧ p ≠ r - 1 ∧ 2 * p ≠ r + 2 ∧ r < 2 * p + 6 ∧ L r p = p - 1) := by
  unfold L; split_ifs <;> first
    | (left; omega)
    | (right; left; omega)
    | (right; right; left; omega)
    | (right; right; right; left; omega)
    | (right; right; right; right; left; omega)
    | (right; right; right; right; right; left; omega)
    | (right; right; right; right; right; right; omega)

variable (q : ℕ)

theorem next {r : ℕ} (hr : r = 8 * q) (hq : 2 ≤ q) (y y' : ℕ) (h3 : 1 ≤ y) (h4 : y ≤ r)
    (h5 : 1 ≤ y') (h6 : y' ≤ r) (h : P r y' = P r y + 1 ∨ (P r y = r - 1 ∧ P r y' = 0)) :
    (y % 4 = 3 → 2 * y + 10 ≤ r → y' = y - 1) ∧ (y % 4 = 3 → r < 2 * y + 10 → y ≠ r - 1 → y' = y + 3) ∧
    (y = r - 1 → y' = r) ∧ (y % 4 = 1 → 2 * y + 6 ≤ r → y' = y + 3) ∧ (2 * y = r + 2 → y' = y - 3) ∧
    (y % 4 = 1 → r + 10 ≤ 2 * y → y' = y - 1) ∧ (y % 4 = 2 → 2 * y + 12 ≤ r → y' = y + 3) ∧ (2 * y + 4 = r → y' = y + 5) ∧
    (y % 4 = 2 → r + 4 ≤ 2 * y → y' = y - 1) ∧ (y % 4 = 0 → 2 * y ≤ r → y' = y - 1) ∧ (y = r → y' = 1) ∧
    (y % 4 = 0 → r < 2 * y → y ≠ r → y' = y + 3) := by
  have h7 := P_spec r y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    rcases P_spec r y' with h8 | h8 | h8 | h8 | h8 | h8 | h8 <;> omega

local macro "loc3 " a:term:max c:term:max : tactic => `(tactic| (
  refine loc_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k1 k2 <;> (try unfold K) <;> (try unfold Z) <;>
    first
    | omega
    | (rcases b_spec $a $c with b1 | b1 | b1 | b1 | b1 | b1 | b1 | b1 | b1 | b1 <;> omega)))

set_option maxHeartbeats 4000000

theorem loc {r : ℕ} (hr : r = 8 * q) (hq : 2 ≤ q) (x y y' : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ r) (h3 : 1 ≤ y) (h4 : y ≤ r)
    (h5 : 1 ≤ y') (h6 : y' ≤ r) (h : P r y' = P r y + 1 ∨ (P r y = r - 1 ∧ P r y' = 0)) :
    SF (K r) (Z r) x y ↔ ¬ ST (K r) (Z r) x y' := by
  have h := next q hr hq y y' h3 h4 h5 h6 h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hy with hy | hy | hy | hy
  · by_cases b : y = r
    · replace a11 := a11 b; clear a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a12; loc3 r x
    · by_cases b' : 2 * y ≤ r
      · replace a10 := a10 hy b'; clear a1 a2 a3 a4 a5 a6 a7 a8 a9 a11 a12; loc3 r x
      · replace a12 := a12 hy (by omega) b; clear a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11; loc3 r x
  · by_cases b : 2 * y + 6 ≤ r
    · replace a4 := a4 hy b; clear a1 a2 a3 a5 a6 a7 a8 a9 a10 a11 a12; loc3 r x
    · by_cases b' : 2 * y = r + 2
      · replace a5 := a5 b'; clear a1 a2 a3 a4 a6 a7 a8 a9 a10 a11 a12; loc3 r x
      · replace a6 := a6 hy (by omega); clear a1 a2 a3 a4 a5 a7 a8 a9 a10 a11 a12; loc3 r x
  · by_cases b : 2 * y + 12 ≤ r
    · replace a7 := a7 hy b; clear a1 a2 a3 a4 a5 a6 a8 a9 a10 a11 a12; loc3 r x
    · by_cases b' : 2 * y + 4 = r
      · replace a8 := a8 b'; clear a1 a2 a3 a4 a5 a6 a7 a9 a10 a11 a12; loc3 r x
      · replace a9 := a9 hy (by omega); clear a1 a2 a3 a4 a5 a6 a7 a8 a10 a11 a12; loc3 r x
  · by_cases b : 2 * y + 10 ≤ r
    · replace a1 := a1 hy b; clear a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12; loc3 r x
    · by_cases b' : y = r - 1
      · replace a3 := a3 b'; clear a1 a2 a4 a5 a6 a7 a8 a9 a10 a11 a12; loc3 r x
      · replace a2 := a2 hy (by omega) b'; clear a1 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12; loc3 r x

/-- The order. -/
def E (hq : 2 ≤ q) : Ex (8 * q) where
  P := P (8 * q)
  L := L (8 * q)
  K := K (8 * q)
  Z := Z (8 * q)
  even := by omega
  hr := by omega
  P_mem x h1 h2 := by have := P_spec (8 * q) x; omega
  L_mem p h := by have := L_spec (8 * q) p; omega
  LP x h1 h2 := by
    have h3 := L_spec (8 * q) (P (8 * q) x)
    rcases P_spec (8 * q) x with h | h | h | h | h | h | h <;> omega
  PL p h1 := by
    have h3 := P_spec (8 * q) (L (8 * q) p)
    rcases L_spec (8 * q) p with h | h | h | h | h | h | h <;> omega
  loc := loc q rfl hq
  opp x y h1 h2 h3 h4 h := by
    rcases P_spec (8 * q) x with h5 | h5 | h5 | h5 | h5 | h5 | h5 <;>
      rcases P_spec (8 * q) y with h6 | h6 | h6 | h6 | h6 | h6 | h6 <;>
      first
      | (exfalso; omega)
      | (unfold Z; omega)

end Eight
end DudeneyRoundTable
