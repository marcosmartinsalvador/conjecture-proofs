import conjectures.dudeney_round_table.AnySwap

/-! The order `1 2 | 3 6 5 4 | 7 10 9 8 | ... | r-1 r` for `r = 8m + 4`. -/

namespace DudeneyRoundTable
namespace Four

/-- The place of `x`. -/
def P (r x : ℕ) : ℕ :=
  if x % 2 = 1 then x - 1 else if x = 2 then 1 else if x = r then r - 1 else if x % 4 = 2 then x - 3 else x + 1

/-- The number at place `p`. -/
def L (r p : ℕ) : ℕ :=
  if p % 2 = 0 then p + 1 else if p = 1 then 2 else if p = r - 1 then r else if p % 4 = 1 then p - 1 else p + 3

def K (x y : ℕ) : Prop := x % 4 = 3 ∨ (x % 4 = 1 ∧ x ≠ 1 ∧ y ≠ x + 1) ∨ (x % 4 = 0 ∧ y ≤ x + 2)

def Z (r x : ℕ) : Prop := x % 4 = 1 ∨ (x % 2 = 0 ∧ r < 2 * x)

theorem P_spec (r x : ℕ) : (x % 2 = 1 ∧ P r x = x - 1) ∨ (x = 2 ∧ P r x = 1) ∨ (x % 2 = 0 ∧ x ≠ 2 ∧ x = r ∧ P r x = r - 1) ∨
    (x % 4 = 2 ∧ x ≠ 2 ∧ x ≠ r ∧ P r x = x - 3) ∨ (x % 4 = 0 ∧ x ≠ r ∧ P r x = x + 1) := by
  unfold P; split_ifs <;> omega

variable (m : ℕ)

theorem next {r : ℕ} (hr : r = 8 * m + 4) (hm : 1 ≤ m) (y y' : ℕ) (h3 : 1 ≤ y) (h4 : y ≤ r)
    (h5 : 1 ≤ y') (h6 : y' ≤ r) (h : P r y' = P r y + 1 ∨ (P r y = r - 1 ∧ P r y' = 0)) :
    (y = 1 → y' = 2) ∧ (y = r - 1 → y' = r) ∧ (y % 4 = 3 → y ≠ r - 1 → y' = y + 3) ∧ (y % 4 = 1 → y ≠ 1 → y' = y - 1) ∧
    (y = 2 → y' = 3) ∧ (y = r → y' = 1) ∧ (y % 4 = 2 → y ≠ 2 → y' = y - 1) ∧ (y % 4 = 0 → y ≠ r → y' = y + 3) := by
  have h7 := P_spec r y
  refine ⟨fun h9 => ?_, fun h9 => ?_, fun h9 h9' => ?_, fun h9 h9' => ?_, fun h9 => ?_, fun h9 => ?_, fun h9 h9' => ?_,
    fun h9 h9' => ?_⟩ <;> rcases P_spec r y' with h8 | h8 | h8 | h8 | h8 <;> omega

set_option maxHeartbeats 2000000 in
theorem loc {r : ℕ} (hr : r = 8 * m + 4) (hm : 1 ≤ m) (x y y' : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ r) (h3 : 1 ≤ y) (h4 : y ≤ r)
    (h5 : 1 ≤ y') (h6 : y' ≤ r) (h : P r y' = P r y + 1 ∨ (P r y = r - 1 ∧ P r y' = 0)) :
    SF K (Z r) x y ↔ ¬ ST K (Z r) x y' := by
  have h := next m hr hm y y' h3 h4 h5 h6 h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hy with hy | hy | hy | hy
  · by_cases b : y = r
    · replace a6 := a6 b; clear a1 a2 a3 a4 a5 a7 a8
      refine loc_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k1 k2 <;> (try unfold K) <;> (try unfold Z) <;> omega
    · replace a8 := a8 hy b; clear a1 a2 a3 a4 a5 a6 a7
      refine loc_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k1 k2 <;> (try unfold K) <;> (try unfold Z) <;> omega
  · by_cases b : y = 1
    · replace a1 := a1 b; clear a2 a3 a4 a5 a6 a7 a8
      refine loc_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k1 k2 <;> (try unfold K) <;> (try unfold Z) <;> omega
    · replace a4 := a4 hy b; clear a1 a2 a3 a5 a6 a7 a8
      refine loc_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k1 k2 <;> (try unfold K) <;> (try unfold Z) <;> omega
  · by_cases b : y = 2
    · replace a5 := a5 b; clear a1 a2 a3 a4 a6 a7 a8
      refine loc_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k1 k2 <;> (try unfold K) <;> (try unfold Z) <;> omega
    · replace a7 := a7 hy b; clear a1 a2 a3 a4 a5 a6 a8
      refine loc_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k1 k2 <;> (try unfold K) <;> (try unfold Z) <;> omega
  · by_cases b : y = r - 1
    · replace a2 := a2 b; clear a1 a3 a4 a5 a6 a7 a8
      refine loc_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k1 k2 <;> (try unfold K) <;> (try unfold Z) <;> omega
    · replace a3 := a3 hy b; clear a1 a2 a4 a5 a6 a7 a8
      refine loc_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro k1 k2 <;> (try unfold K) <;> (try unfold Z) <;> omega

theorem L_spec (r p : ℕ) : (p % 2 = 0 ∧ L r p = p + 1) ∨ (p = 1 ∧ L r p = 2) ∨ (p % 2 = 1 ∧ p ≠ 1 ∧ p = r - 1 ∧ L r p = r) ∨
    (p % 4 = 1 ∧ p ≠ 1 ∧ p ≠ r - 1 ∧ L r p = p - 1) ∨ (p % 4 = 3 ∧ p ≠ r - 1 ∧ L r p = p + 3) := by
  unfold L; split_ifs <;> omega

/-- The order. -/
def E (hm : 1 ≤ m) : Ex (8 * m + 4) where
  P := P (8 * m + 4)
  L := L (8 * m + 4)
  K := K
  Z := Z (8 * m + 4)
  even := by omega
  hr := by omega
  P_mem x h1 h2 := by have := P_spec (8 * m + 4) x; omega
  L_mem p h := by have := L_spec (8 * m + 4) p; omega
  LP x h1 h2 := by
    have h3 := L_spec (8 * m + 4) (P (8 * m + 4) x)
    rcases P_spec (8 * m + 4) x with h | h | h | h | h <;> omega
  PL p h1 := by
    have h3 := P_spec (8 * m + 4) (L (8 * m + 4) p)
    rcases L_spec (8 * m + 4) p with h | h | h | h | h <;> omega
  loc := loc m rfl hm
  opp x y h1 h2 h3 h4 h := by
    unfold Z
    rcases P_spec (8 * m + 4) x with h5 | h5 | h5 | h5 | h5 <;> rcases P_spec (8 * m + 4) y with h6 | h6 | h6 | h6 | h6 <;> omega

end Four
end DudeneyRoundTable
