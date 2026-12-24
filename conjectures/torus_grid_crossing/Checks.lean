import conjectures.torus_grid_crossing.Link

/-! Small facts that would fail if a definition in `Statement.lean` were wrong. Not used in the proof. -/

namespace TorusGridCrossing

open SimpleGraph

/-- The two axes cross properly at the origin. -/
theorem proper_axes : ProperCrossing {q | q.2 = 0} {q | q.1 = 0} (0, 0) :=
  ⟨OpenPartialHomeomorph.refl _, by simp, by simp, by simp, by simp⟩

/-- Two edges that run along each other do not cross properly. -/
theorem not_proper_self (A : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ¬ ProperCrossing A A p := by
  rintro ⟨c, h1, h2, h3, h4⟩
  rw [h3] at h4
  have h0 : (0, 0) ∈ c.target := h2 ▸ c.map_source h1
  have hc : Continuous fun t : ℝ => ((t, 0) : ℝ × ℝ) := by fun_prop
  have ho : IsOpen {t : ℝ | ((t, 0) : ℝ × ℝ) ∈ c.target} := c.open_target.preimage hc
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho 0 h0
  have hm : ((ε / 2, 0) : ℝ × ℝ) ∈ c.target := by
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have : ((ε / 2, 0) : ℝ × ℝ) ∈ c.target ∩ {q | q.1 = 0} := h4 ▸ ⟨hm, rfl⟩
  have h5 : ε / 2 = 0 := this.2
  linarith

/-- The graph `K_{3,3}` is not planar: each of its drawings has a crossing. -/
theorem k33_pos (D : AdmissibleDrawing (completeBipartiteGraph (Fin 3) (Fin 3))) :
    1 ≤ crossingCount D := by
  let e : Fin 3 → Fin 3 → (completeBipartiteGraph (Fin 3) (Fin 3)).edgeSet :=
    fun i j => ⟨s(.inl i, .inr j), by simp⟩
  have hj : ∀ i j, JoinedIn (toC '' Set.range (D.curve (e i j))) (toC (D.pos (.inl i)))
      (toC (D.pos (.inr j))) := by
    intro i j
    have h : JoinedIn (toC '' Set.range (D.curve (e i j))) (toC (D.curve (e i j) 0))
        (toC (D.curve (e i j) 1)) :=
      ⟨⟨⟨fun t => toC (D.curve (e i j) t), toC_cont.comp (D.curve_continuous _)⟩, rfl, rfl⟩,
        fun t => ⟨_, ⟨t, rfl⟩, rfl⟩⟩
    have h' := D.curve_ends (e i j)
    simp only [e, Sym2.map_mk, Sym2.eq_iff] at h'
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact h
    · rw [← h1, ← h2]; exact h.symm
  obtain ⟨i, k, j, l, hik, hjl, z, ⟨p, hp, rfl⟩, ⟨q, hq, hpq⟩⟩ := nine_sets _ _ _ hj
  obtain rfl := toC_inj hpq
  have hm : Meet D.toDrawing (e i j) (e k l) := by
    refine meet_of_disjoint D.toDrawing ?_ hp hq
    intro a ha hb
    simp only [e, Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb <;> simp_all
  obtain ⟨hne, x, hx1, hx2⟩ := hm
  exact Finset.card_pos.2 ⟨x, by rw [Set.Finite.mem_toFinset]; exact ⟨_, _, hne, hx1, hx2⟩⟩

end TorusGridCrossing
