import conjectures.boolean_dimension_planar.Statement
import conjectures.boolean_dimension_planar.Labels
import conjectures.boolean_dimension_planar.Facts

open BooleanDimensionPlanar

/-- a drawing in the sense of the statement gives a plane map -/
theorem BDP.Planar.map {V : Type} [Fintype V] {G : V → V → Prop} (h : Planar G) :
    ∃ P : BDP.PMap V, P.adj = fun a b => a ≠ b ∧ (G a b ∨ G b a) := by
  obtain ⟨φ, inj, h⟩ := h
  refine BDP.exists_pmap (fun a b q => ⟨q.1.symm, q.2.symm⟩) (fun a q => q.1 rfl) inj ?_
  intro a b c d h1 h2 h3 h4 p h5 h6
  have n1 : s(a, b) ≠ s(c, d) := fun q => by
    rcases Sym2.eq_iff.1 q with q | q
    · exact h3 q
    · exact h4 q
  rcases h1.2 with h1 | h1 <;> rcases h2.2 with h2 | h2
  · exact h a b c d h1 h2 n1 p ⟨h5, h6⟩
  · rw [segment_symm] at h6
    have := h a b d c h1 h2 (by rw [Sym2.eq_swap (a := d)]; exact n1) p ⟨h5, h6⟩
    exact ⟨this.1, this.2.symm⟩
  · rw [segment_symm] at h5
    have := h b a c d h1 h2 (by rw [Sym2.eq_swap (a := b)]; exact n1) p ⟨h5, h6⟩
    exact ⟨this.1.symm, this.2⟩
  · rw [segment_symm] at h5 h6
    have := h b a d c h1 h2 (by rw [Sym2.eq_swap (a := b), Sym2.eq_swap (a := d)]; exact n1) p ⟨h5, h6⟩
    exact ⟨this.1.symm, this.2.symm⟩

/-- **Problem A**, and the question of Nešetřil and Pudlák -/
theorem bounded : BoundedBy 3922 := by
  intro α _ _ h
  haveI := Fintype.ofFinite α
  obtain ⟨P, hP⟩ := BDP.Planar.map h
  have n : BDP.nt + BDP.nt = 3922 := by decide
  rw [← n]
  refine (BDP.map_tst P (hP.trans ?_)).orders
  funext a b
  refine propext ⟨fun q => q.2, fun q => ⟨?_, q⟩⟩
  rcases q with q | q
  · exact q.ne
  · exact q.ne'

/-- **Problem C** -/
theorem labels : LogLabels := by
  obtain ⟨C, D, h⟩ := BDP.exists_labels BDP.nt
  refine ⟨C, D, fun V _ G hG => ?_⟩
  haveI := Fintype.ofFinite V
  obtain ⟨P, hP⟩ := BDP.Planar.map hG
  obtain ⟨f, g, Φ, k⟩ := BDP.digraph_tst P (fun v q => by rw [hP] at q; exact q.1 rfl)
    (fun a b => a ≠ b ∧ G a b) (fun u v q => by rw [hP]; exact ⟨q.1, Or.inl q.2⟩)
  exact h V _ ⟨f, g, Φ, fun u v => (BDP.reach_noloop G u v).trans (k u v)⟩

theorem result : Claim := ⟨bounded, labels⟩
