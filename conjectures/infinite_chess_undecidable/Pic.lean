import conjectures.infinite_chess_undecidable.Queen

/-!
# Pictures of the board, and windows cut out of them

A picture is a list of rows from below; a row is a number with four bits a square, from the left.
-/

namespace InfiniteChess

abbrev Pic := List ℕ

/-- What stands in column `x` and row `y`. -/
def Pic.sq (R : Pic) (x y : ℕ) : ℕ := cell (R.getD y 0) x

/-- `n` rows, 32 squares of each from column `x` on, as one number. -/
def stack (x : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | _, [] => 0
  | n + 1, r :: R => 2 ^ 128 * stack x n R + (r >>> (4 * x)) % 2 ^ 128

theorem cell_shift (r x j : ℕ) : cell (r >>> (4 * x)) j = cell r (x + j) := by
  unfold cell; rw [← Nat.shiftRight_add, mul_add]

theorem cell_zero (j : ℕ) : cell 0 j = 0 := by simp [cell]

theorem cell_stack (x : ℕ) : ∀ (n : ℕ) (R : List ℕ) (i : ℕ),
    cell (stack x n R) i = if i / 32 < n then cell (R.getD (i / 32) 0) (x + i % 32) else 0 := by
  intro n
  induction n with
  | zero => intro R i; simp [stack, cell_zero]
  | succ n ih =>
    intro R i
    cases R with
    | nil => simp [stack, cell_zero]
    | cons r R =>
      have key : cell (stack x (n + 1) (r :: R)) i =
          if i < 32 then cell (r >>> (4 * x)) i else cell (stack x n R) (i - 32) := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [apply_ite (fun w : ℕ => w.testBit j), testBit_cell, testBit_cell, testBit_cell]
        simp only [stack]
        rw [Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow]
        by_cases hj : j < 4
        · by_cases hi : i < 32
          · have h1 : 4 * i + j < 128 := by omega
            simp [hj, hi, h1]
          · have h1 : ¬ 4 * i + j < 128 := by omega
            have h2 : 4 * i + j - 128 = 4 * (i - 32) + j := by omega
            simp [hj, hi, h1, h2]
        · simp [hj]
      rw [key]
      by_cases hi : i < 32
      · have h1 : i / 32 = 0 := by omega
        have h2 : i % 32 = i := by omega
        rw [ite_eq_left hi, cell_shift, h1, h2]; simp
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 32 := ⟨i - 32, by omega⟩
        rw [ite_eq_right hi, Nat.add_sub_cancel, ih]
        have h1 : (i' + 32) / 32 = i' / 32 + 1 := by omega
        have h2 : (i' + 32) % 32 = i' % 32 := by omega
        rw [h1, h2, List.getD_cons_succ]
        simp only [Nat.add_lt_add_iff_right]

/-- The border of the window. -/
def edge : List ℕ := (List.range 32).flatMap fun j => [j, 992 + j, 32 * j, 32 * j + 31]

theorem mem_edge {i : ℕ} (hi : i < 1024) : i ∈ edge ↔ ¬ Inner 1 i := by
  have h : ∀ i < 1024, i ∈ edge ↔ ¬ Inner 1 i := by decide +kernel
  exact h i hi

/-- Empty squares on the border become open ends, `8`. -/
def rim (w : ℕ) : List ℕ → ℕ
  | [] => w
  | i :: l => if cell (rim w l) i = 0 then put (rim w l) i 8 else rim w l

theorem cell_rim (w : ℕ) (l : List ℕ) (i : ℕ) :
    cell (rim w l) i = if i ∈ l ∧ cell w i = 0 then 8 else cell w i := by
  induction l with
  | nil => simp [rim]
  | cons j l ih =>
    simp only [rim]
    by_cases hj : i = j
    · subst hj
      by_cases h : cell (rim w l) i = 0
      · rw [ite_eq_left h, cell_put_self (by norm_num)]
        rw [ih] at h
        split_ifs at h with h1
        simp [h]
      · rw [ite_eq_right h, ih]
        rw [ih] at h
        by_cases h1 : i ∈ l <;> by_cases h2 : cell w i = 0 <;> simp_all
    · have : cell (if cell (rim w l) j = 0 then put (rim w l) j 8 else rim w l) i = cell (rim w l) i := by
        split_ifs
        · exact cell_put_ne (by norm_num) hj
        · rfl
      rw [this, ih]
      simp [hj]

/-- The window with its lower left corner at `(x, y)`. -/
def Pic.win (R : Pic) (x y : ℕ) : ℕ := rim (stack x 32 (R.drop y)) edge

theorem Pic.cell_win (R : Pic) (x y : ℕ) {i : ℕ} (hi : i < 1024) :
    cell (R.win x y) i = if ¬ Inner 1 i ∧ R.sq (x + i % 32) (y + i / 32) = 0 then 8
      else R.sq (x + i % 32) (y + i / 32) := by
  have h : cell (stack x 32 (R.drop y)) i = R.sq (x + i % 32) (y + i / 32) := by
    rw [cell_stack, ite_eq_left (by omega), Pic.sq, List.getD_eq_getElem?_getD, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD]
  rw [Pic.win, cell_rim, h]
  simp only [mem_edge hi]

/-! ### Pieces that stand elsewhere than at the start -/

/-- Entries are column, row, piece; the first one counts. -/
abbrev Dif := List (ℕ × ℕ × ℕ)

/-- What the list says about a square of the board, when the picture stands `h` rows above the row 0. -/
def Dif.look (h : ℤ) : Dif → Square → Option ℕ
  | [], _ => none
  | d :: l, q => if q = ((d.1 : ℤ), (d.2.1 : ℤ) + h) then some d.2.2 else Dif.look h l q

/-- The window with the entries of the list. -/
def Dif.puts (x y w : ℕ) : Dif → ℕ
  | [] => w
  | d :: l => put (Dif.puts x y w l) ((d.2.1 - y) * 32 + (d.1 - x)) d.2.2

/-- All entries lie in the window, not on its border. -/
def Dif.In (x y : ℕ) (l : Dif) : Prop :=
  ∀ d ∈ l, x < d.1 ∧ d.1 < x + 31 ∧ y < d.2.1 ∧ d.2.1 < y + 31 ∧ d.2.2 < 16

instance (x y : ℕ) (l : Dif) : Decidable (l.In x y) := by unfold Dif.In; infer_instance

/-- The corner of the window on the board. -/
def corner (h : ℤ) (x y : ℕ) : Square := ((x : ℤ), (y : ℤ) + h)

theorem pos_corner (h : ℤ) (x y i : ℕ) :
    pos (corner h x y) i = (((x + i % 32 : ℕ) : ℤ), ((y + i / 32 : ℕ) : ℤ) + h) := by
  simp only [pos, corner, Prod.mk.injEq]; push_cast; constructor <;> ring

theorem Dif.cell_puts {h : ℤ} {x y w : ℕ} {l : Dif} (hl : l.In x y) {i : ℕ} (hi : i < 1024) :
    cell (l.puts x y w) i = (l.look h (pos (corner h x y) i)).getD (cell w i) := by
  have _ := hi
  induction l with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hl d (by simp)
    have ih := ih fun d hd => hl d (by simp [hd])
    simp only [Dif.puts, Dif.look, cell_put h5, ih, pos_corner, Prod.mk.injEq]
    by_cases hc : i = (d.2.1 - y) * 32 + (d.1 - x)
    · rw [ite_eq_left hc, ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right hc, ite_eq_right (by omega)]

theorem Dif.look_mem {h : ℤ} {l : Dif} {q : Square} {c : ℕ} (hl : l.look h q = some c) :
    ∃ d ∈ l, q = ((d.1 : ℤ), (d.2.1 : ℤ) + h) ∧ d.2.2 = c := by
  induction l with
  | nil => simp [Dif.look] at hl
  | cons d l ih =>
    simp only [Dif.look] at hl
    split_ifs at hl with h1
    · exact ⟨d, by simp, h1, by simpa using hl⟩
    · obtain ⟨d', h2, h3⟩ := ih hl
      exact ⟨d', by simp [h2], h3⟩

end InfiniteChess
