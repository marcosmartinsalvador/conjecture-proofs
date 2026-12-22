import conjectures.tree_drawing_area.Statement

/-! Two small facts about the definitions in `Statement.lean`; they would fail if a definition were wrong. -/

namespace TreeDrawingArea

/-- In a drawing no vertex lies on an edge that it does not belong to (if it has an edge at all). -/
theorem vertex_not_on_edge {V : Type*} {G : SimpleGraph V} {W H : ℕ} {f : V → ℤ × ℤ}
    (hf : IsPlanarGridDrawing G W H f) {u v w x : V} (huv : G.Adj u v) (hwx : G.Adj w x)
    (hu : w ≠ u) (hv : w ≠ v) : toPlane (f w) ∉ segment ℝ (toPlane (f u)) (toPlane (f v)) := by
  intro h
  have hne : s(u, v) ≠ s(w, x) := by
    intro e
    have : w ∈ s(u, v) := by rw [e]; simp
    rcases Sym2.mem_iff.1 this with h | h
    · exact hu h
    · exact hv h
  obtain ⟨y, h1, _, h3⟩ := hf.planar u v w x huv hwx hne _ ⟨h, left_mem_segment _ _ _⟩
  have h4 : f w = f y := by
    simp only [toPlane, Prod.mk.injEq, Int.cast_inj] at h3
    exact Prod.ext h3.1 h3.2
  have h5 := hf.injective h4
  subst h5
  rcases Sym2.mem_iff.1 h1 with h | h
  · exact hu h
  · exact hv h

/-- Two edges that cross are refused: the path `0 - 1 - 2 - 3` with its first and last edge drawn as
the two diagonals of a square. -/
theorem crossing_refused (W H : ℕ) (f : Fin 4 → ℤ × ℤ) (h0 : f 0 = (1, 1)) (h1 : f 1 = (3, 3))
    (h2 : f 2 = (3, 1)) (h3 : f 3 = (1, 3)) :
    ¬ IsPlanarGridDrawing (SimpleGraph.pathGraph 4) W H f := by
  intro hf
  have a01 : (SimpleGraph.pathGraph 4).Adj 0 1 := by simp [SimpleGraph.pathGraph_adj]
  have a23 : (SimpleGraph.pathGraph 4).Adj 2 3 := by simp [SimpleGraph.pathGraph_adj]
  have key : ∀ p q r : ℝ × ℝ, r = ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) → r ∈ segment ℝ p q :=
    fun p q r h => ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, h.symm⟩
  obtain ⟨w, hw, hw', _⟩ := hf.planar 0 1 2 3 a01 a23 (by decide) (2, 2)
    ⟨key _ _ _ (by rw [h0, h1]; ext <;> norm_num [toPlane]),
      key _ _ _ (by rw [h2, h3]; ext <;> norm_num [toPlane])⟩
  revert hw hw'
  fin_cases w <;> decide

end TreeDrawingArea
