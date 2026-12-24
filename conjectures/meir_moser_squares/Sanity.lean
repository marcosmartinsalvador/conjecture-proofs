import conjectures.meir_moser_squares.Statement

/-!
Two small facts that would fail if the statement did not say what it should.
-/

namespace MeirMoser

/-- The areas of the squares of side `1/2, 1/3, 1/4, ...` add up to `π² / 6 - 1`. -/
theorem area_sum : HasSum (fun n : ℕ => (1 / ((n + 2 : ℕ) : ℝ)) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
  have h := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 2).2 hasSum_zeta_two
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  simpa using h

/-- In a square of this area there is no room even for the first two: the rectangle of the claim is not a square. -/
theorem not_a_square {a : ℝ} (ha : 0 < a) (h : a * a = Real.pi ^ 2 / 6 - 1) : ¬ ∃ x y : ℕ → ℝ,
    (∀ n, 2 ≤ n → 0 ≤ x n ∧ x n + 1 / n ≤ a ∧ 0 ≤ y n ∧ y n + 1 / n ≤ a) ∧
    ∀ m n, 2 ≤ m → 2 ≤ n → m ≠ n → x m + 1 / m ≤ x n ∨ x n + 1 / n ≤ x m ∨ y m + 1 / m ≤ y n ∨ y n + 1 / n ≤ y m := by
  rintro ⟨x, y, h1, h2⟩
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have ha2 : a < 5 / 6 := by nlinarith
  have a2 := h1 2 le_rfl
  have a3 := h1 3 (by norm_num)
  have s := h2 2 3 le_rfl (by norm_num) (by norm_num)
  push_cast at a2 a3 s
  obtain ⟨b1, b2, b3, b4⟩ := a2
  obtain ⟨c1, c2, c3, c4⟩ := a3
  rcases s with s | s | s | s <;> linarith

end MeirMoser
