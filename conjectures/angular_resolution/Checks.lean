import conjectures.angular_resolution.Proof

/-! Small facts that would fail if a definition in `Statement.lean` were wrong. Not used in the proof. -/

open scoped EuclideanGeometry

namespace AngRes

/-- The middle point is the corner of the angle: the two axes meet at a right angle at the origin. -/
theorem right_angle : ∠ (!₂[1, 0] : E2) (!₂[0, 0]) (!₂[0, 1]) = Real.pi / 2 := by
  rw [EuclideanGeometry.angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

/-- The bound of 1990, a constant times `1 / d²`, follows. -/
theorem old_bound : ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ d → (∀ v, (G.neighborSet v).ncard ≤ d) →
    ∃ p : V → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
      ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → c / d ^ 2 ≤ ∠ (p u) (p v) (p w) := by
  obtain ⟨c, hc, h⟩ := result
  refine ⟨c, hc, fun d V _ G hd hG => ?_⟩
  obtain ⟨p, p1, -, p3⟩ := h d V G hG
  refine ⟨p, p1, fun v u w h1 h2 h3 => le_trans ?_ (p3 v u w h1 h2 h3)⟩
  have h4 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h5 : 1 ≤ Real.log d := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- The new bound is larger than any constant times `1 / d²` when `d` is large. -/
theorem beats (c : ℝ) (hc : 0 < c) (K : ℝ) : ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d →
    K / d ^ 2 ≤ c * Real.log d / d ^ 2 := by
  refine ⟨⌈Real.exp (K / c)⌉₊, fun d hd => div_le_div_of_nonneg_right ?_ (by positivity)⟩
  have h1 : Real.exp (K / c) ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast hd)
  have h2 := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h1)).2 h1
  rw [div_le_iff₀ hc] at h2
  linarith

/-- An edge condition that is never empty: a vertex with two neighbours does get a real angle bound. -/
theorem path_angle : ∃ c : ℝ, 0 < c ∧ ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2),
    c * Real.log 2 / 2 ^ 2 ≤ ∠ (p 0) (p 1) (p 2) ∧ 0 < c * Real.log 2 / 2 ^ 2 := by
  obtain ⟨c, hc, h⟩ := result
  obtain ⟨p, -, -, h3⟩ := h 2 (Fin 3) (SimpleGraph.pathGraph 3) (by
    intro v
    rw [Set.ncard_eq_toFinset_card']
    fin_cases v <;> decide)
  refine ⟨c, hc, p, ?_, by have := Real.log_pos (one_lt_two); positivity⟩
  exact_mod_cast h3 1 0 2 (by decide) (by decide) (by decide)

end AngRes
