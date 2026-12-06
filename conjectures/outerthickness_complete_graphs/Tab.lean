import conjectures.outerthickness_complete_graphs.Pos

/-!
# The pattern of size 9 (certs/pattern_q9.json) as tables

Cells `J < 36` of `Z_36`; the old vertex `J * w + o` (`o < w`) lies in cell `J`, layer `o`.
Part `i = c * w + o` (`c < 9`, `o < w`) is the graph `H_i`; its letters `X = 0, 1, 2` (A, B, C)
sit between the positions `Atab c X * w` and `Atab c X * w + 1` of the base order. Two of the
three letters (`t1 c`, `t2 c`) are tripods, with apex at position `Ztab c X * w`; the third
is an ear. `dg c` is the diagonal kept in `H_i`.
-/

namespace OT

def tab1 (L : List ℕ) (c : ℕ) : ℕ := L.getD c 0
def tab2 (L : List (List ℕ)) (c X : ℕ) : ℕ := (L.getD c []).getD X 0

def Atab (c X : ℕ) : ℕ := tab2 [[19, 12, 28], [12, 16, 7], [16, 7, 3], [1, 28, 21], [16, 21, 25],
  [12, 25, 16], [30, 10, 1], [34, 25, 30], [25, 21, 34]] c X
def Ztab (c X : ℕ) : ℕ := tab2 [[18, 0, 27], [9, 0, 0], [9, 0, 0], [0, 27, 0], [9, 18, 0],
  [9, 18, 0], [0, 9, 0], [0, 18, 27], [0, 18, 27]] c X
def t1 (c : ℕ) : ℕ := tab1 [0, 0, 0, 0, 0, 0, 1, 1, 1] c
def t2 (c : ℕ) : ℕ := tab1 [2, 2, 2, 1, 1, 1, 2, 2, 2] c
def dg (c : ℕ) : ℕ := tab1 [1, 1, 1, 0, 0, 0, 1, 1, 1] c
/-- zone of a cell in the last graph -/
def zn (J : ℕ) : ℕ := tab1 [1, 0, 0, 1, 0, 0, 0, 2, 2, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 0, 0, 2, 2, 2,
  0, 2, 2, 0, 2, 2, 2, 1, 1, 0, 0, 0] J
/-- index of a cell inside its zone in the last graph -/
def ix (J : ℕ) : ℕ := tab1 [0, 10, 7, 3, 5, 6, 1, 9, 8, 4, 11, 2, 0, 10, 7, 3, 5, 6, 1, 9, 8, 4, 11,
  2, 0, 10, 7, 3, 5, 6, 1, 9, 8, 4, 11, 2] J
def dec (k : ℕ) : ℕ := tab1 [24, 6, 35, 27, 33, 4, 5, 2, 20, 19, 1, 34, 0, 18, 11, 3, 9, 16, 17, 14,
  32, 31, 13, 10, 12, 30, 23, 15, 21, 28, 29, 26, 8, 7, 25, 22] k
/-- the class whose item of letter `X` contains cell `J` (when `X` is not the zone of `J`) -/
def cls (J X : ℕ) : ℕ := tab2 [[8, 0, 3], [0, 4, 1], [0, 8, 2], [3, 0, 4], [0, 5, 0], [0, 8, 0],
  [0, 7, 6], [8, 3, 0], [7, 3, 0], [6, 0, 8], [1, 0, 7], [2, 0, 1], [6, 2, 0], [4, 0, 7], [5, 0, 2],
  [7, 6, 0], [3, 0, 8], [3, 0, 2], [0, 0, 1], [0, 2, 6], [0, 1, 6], [2, 0, 0], [1, 4, 0], [4, 5, 0],
  [0, 0, 5], [1, 7, 0], [5, 8, 0], [0, 1, 0], [2, 6, 0], [5, 6, 0], [4, 3, 0], [0, 0, 5], [0, 0, 4],
  [0, 5, 3], [0, 4, 7], [0, 7, 8]] J X
/-- the two feet of the tripod of letter `X` in class `c` -/
def JL (c X : ℕ) : ℕ := tab2 [[31, 0, 4], [22, 0, 11], [21, 0, 14], [16, 7, 0], [23, 34, 0],
  [26, 33, 0], [0, 28, 19], [0, 35, 10], [0, 2, 9]] c X
def JR (c X : ℕ) : ℕ := tab2 [[32, 0, 5], [25, 0, 18], [28, 0, 17], [17, 8, 0], [30, 1, 0],
  [29, 4, 0], [0, 29, 20], [0, 6, 13], [0, 5, 16]] c X
/-- the left-over diameter of class `c` is `{DU c, DU c + 18}` -/
def DU (c : ℕ) : ℕ := tab1 [0, 1, 2, 12, 13, 14, 6, 7, 8] c

/-- position of cell `R` (relative to the class) in the base order, in units of `w`:
`pr (9 w) (R * w) = α R * w + β R`. -/
def α (R : ℕ) : ℕ :=
  if R % 9 = 0 then 9 * (R / 9)
  else if R % 9 ≤ 4 then (if R / 9 = 0 then 36 else 9 * (R / 9)) - 2 * (R % 9)
  else (if R / 9 = 0 then 36 else 9 * (R / 9)) + 2 * (R % 9) - 18

def β (R : ℕ) : ℕ := if 5 ≤ R % 9 then 1 else 0

/-- `X` is adjacent, in the graph of class `c`, to the cell at relative place `R`. -/
def adjOK (c X R : ℕ) : Prop :=
  (α R = Atab c X ∧ β R ≤ 1) ∨ ((X = t1 c ∨ X = t2 c) ∧ α R = Ztab c X ∧ β R = 0)

/-- consecutive in the last graph -/
def consS (J J' : ℕ) : Prop := zn J = zn J' ∧ (ix J' = ix J + 1 ∨ ix J = ix J' + 1)

theorem tab_letters : ∀ J < 36, ∀ X < 3, zn J = X ∨
    (cls J X < 9 ∧ adjOK (cls J X) X ((J + 36 - cls J X) % 36)) := by
  unfold adjOK; decide

theorem tab_feet : ∀ c < 9, ∀ X < 3, ¬ (X = t1 c ∨ X = t2 c) ∨
    JL c X < 36 ∧ JR c X < 36 ∧
    α ((JL c X + 36 - c) % 36) = Atab c X ∧ β ((JL c X + 36 - c) % 36) = 0 ∧
    α ((JR c X + 36 - c) % 36) = Atab c X ∧ β ((JR c X + 36 - c) % 36) = 1 ∧
    consS (JL c X) (JR c X) := by
  unfold consS; decide

theorem tab_dia : ∀ c < 9, DU c + 18 < 36 ∧
    α ((DU c + 36 - c) % 36) = 9 * (1 - dg c) ∧ β ((DU c + 36 - c) % 36) = 0 ∧
    α ((DU c + 18 + 36 - c) % 36) = 9 * (1 - dg c) + 18 ∧ β ((DU c + 18 + 36 - c) % 36) = 0 ∧
    consS (DU c) (DU c + 18) := by
  unfold consS; decide

theorem tab_code : ∀ J < 36, zn J < 3 ∧ ix J < 12 ∧ dec (zn J * 12 + ix J) = J := by decide

theorem tab_tripods : ∀ c < 9,
    (Ztab c (t1 c) = 0 ∨ Ztab c (t1 c) = 9 ∨ Ztab c (t1 c) = 18 ∨ Ztab c (t1 c) = 27) ∧
    Ztab c (t1 c) < Atab c (t1 c) ∧ Atab c (t1 c) + 1 ≤ Ztab c (t1 c) + 9 ∧ Atab c (t1 c) ≤ 34 ∧
    (Ztab c (t2 c) = 0 ∨ Ztab c (t2 c) = 9 ∨ Ztab c (t2 c) = 18 ∨ Ztab c (t2 c) = 27) ∧
    Ztab c (t2 c) < Atab c (t2 c) ∧ Atab c (t2 c) + 1 ≤ Ztab c (t2 c) + 9 ∧ Atab c (t2 c) ≤ 34 ∧
    Atab c (t1 c) ≠ Atab c (t2 c) ∧ dg c ≤ 1 := by
  decide

theorem tab_t : ∀ c < 9, t1 c < 3 ∧ t2 c < 3 := by decide

theorem tab_letters_distinct : ∀ c < 9, ∀ X < 3, ∀ Y < 3, Atab c X = Atab c Y → X = Y := by
  decide

theorem pr_mul {w R : ℕ} (hw : 1 ≤ w) (hR : R < 36) : pr (9 * w) (R * w) = α R * w + β R := by
  interval_cases R <;> simp [α, β] <;> unfold pr tt <;> split_ifs <;> omega

theorem rr_mul {w c J o : ℕ} (hc : c < 36) (hJ : J < 36) :
    rr (9 * w) (c * w + o) (J * w + o) = ((J + 36 - c) % 36) * w := by
  unfold rr
  by_cases h : c ≤ J
  · have e1 : (J + 36 - c) % 36 = J - c := by omega
    have e2 : J * w = c * w + (J - c) * w := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [e1, if_pos (by omega)]; omega
  · have e1 : (J + 36 - c) % 36 = J + 36 - c := by omega
    have e2 : J * w + 36 * w = c * w + (J + 36 - c) * w := by
      rw [← Nat.add_mul, ← Nat.add_mul]; congr 1; omega
    have e3 : J * w < c * w ∨ w = 0 := by
      rcases Nat.eq_zero_or_pos w with hw | hw
      · right; exact hw
      · left; exact Nat.mul_lt_mul_of_pos_right (by omega) hw
    rcases e3 with e3 | e3
    · rw [e1, if_neg (by omega)]; omega
    · subst e3; simp

/-- Forward computation: the old vertex `J * w + o` sits at position `α R * w + β R` of the
base order of part `c * w + o`, where `R = (J - c) mod 36`. -/
theorem fwd {w c J o : ℕ} (hw : 1 ≤ w) (hc : c < 36) (hJ : J < 36) :
    pr (9 * w) (rr (9 * w) (c * w + o) (J * w + o)) =
      α ((J + 36 - c) % 36) * w + β ((J + 36 - c) % 36) := by
  rw [rr_mul hc hJ, pr_mul hw (Nat.mod_lt _ (by norm_num))]

end OT
