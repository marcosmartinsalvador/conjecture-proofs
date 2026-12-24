import conjectures.meir_moser_squares.Geometry
import conjectures.meir_moser_squares.Bins

/-!
What the start has to give: the squares with labels below `2^33` are in the rectangle, and the free space is one
large box, rows and ends. `b j = 4096 / j^3`, so `b (2^15) = 1 / 2^33`.
-/

namespace MeirMoser

/-- The total width of the rows whose height is in the bins from `l` to `l + 15`. -/
noncomputable def widthIn (R : Multiset (ℝ × ℝ)) (l : ℕ) : ℝ :=
  ((R.filter fun r => b (l + 16) < r.2 ∧ r.2 ≤ b l).map Prod.fst).sum

/-- A good start: a box `P × Q`, rows `(W, H)`, ends `(L, s)` with the long side first. -/
structure GoodStart (x y P Q : ℝ) (R E : Multiset (ℝ × ℝ)) : Prop where
  x_pos : 0 < x
  y_pos : 0 < y
  area_eq : x * y = Real.pi ^ 2 / 6 - 1
  move : Move {(x, y)} (Finset.Ico 2 (2 ^ 33)) ((P, Q) ::ₘ (R + E))
  P_ge : 1 / 2 ^ 20 ≤ P
  P_le : P ≤ 1 / 2 ^ 10
  Q_nonneg : 0 ≤ Q
  row_pos : ∀ r ∈ R, 0 < r.1
  row_ge : ∀ r ∈ R, 61 / 2 ^ 48 ≤ r.2
  row_le : ∀ r ∈ R, r.2 ≤ 1 / 2 ^ 33
  end_nonneg : ∀ e ∈ E, 0 ≤ e.2
  end_le : ∀ e ∈ E, e.2 ≤ e.1
  end_small : ∀ e ∈ E, e.2 ≤ 1 / 2 ^ 33
  load : ∀ l : ℕ, 2 ^ 15 ≤ l → ((l : ℝ) + 15) / 48 * widthIn R l ≤ 0.85
  ends : (R.map Prod.snd).sum + (E.map Prod.fst).sum ≤ 0.0065

end MeirMoser
