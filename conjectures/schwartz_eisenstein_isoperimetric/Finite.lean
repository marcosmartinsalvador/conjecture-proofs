import conjectures.schwartz_eisenstein_isoperimetric.Local

/-!
# `𝒯(β)` has finitely many edges

The translations by `3 N(β)` in both coordinate directions lie in `G_β`, so every edge class
has a representative `(x, y, d)` with `0 ≤ x, y < 3 N(β)`.
-/

namespace Schwartz

/-- Every translation by `3 N(β) (m + n α)` lies in `G_β`: with `β = a + b α`,
`(1 - ω) β (a + 2 b + (a - b) α) = 3 N(β)`. -/
theorem finite_InG_trans (β : Pt) (m n : ℤ) :
    InG β (0, (3 * normSq β * m, 3 * normSq β * n)) := by
  refine ⟨emul (β.1 + 2 * β.2, β.1 - β.2) (m, n), ?_⟩
  obtain ⟨a, b⟩ := β
  simp only [emul, normSq]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem InG_trans_x (β : Pt) : InG β (0, (3 * normSq β, 0)) := by
  have h := finite_InG_trans β 1 0
  simpa using h

theorem InG_trans_y (β : Pt) : InG β (0, (0, 3 * normSq β)) := by
  have h := finite_InG_trans β 0 1
  simpa using h

theorem finite_normSq_pos {β : Pt} (hβ : β ≠ 0) : 0 < normSq β := by
  rcases (normSq_nonneg β).lt_or_eq with h | h
  · exact h
  · exact absurd ((normSq_eq_zero β).1 h.symm) hβ

/-- Every edge has a representative of its class with both coordinates in `[0, 3 N(β))`. -/
theorem finite_edge_rep {β : Pt} (hβ : β ≠ 0) (e : EIdx) :
    ∃ e' : EIdx, e' ∈ (Finset.Ico (0 : ℤ) (3 * normSq β) ×ˢ
        Finset.Ico (0 : ℤ) (3 * normSq β) ×ˢ (Finset.univ : Finset (Fin 3))) ∧
      cls β (edgeSet e') = cls β (edgeSet e) := by
  obtain ⟨x, y, d⟩ := e
  set M := 3 * normSq β with hM
  have hMpos : 0 < M := by have := finite_normSq_pos hβ; omega
  have hg := finite_InG_trans β (-(x / M)) (-(y / M))
  rw [← hM] at hg
  refine ⟨gE (0, (M * -(x / M), M * -(y / M))) (x, y, d), ?_, cls_edgeSet_gE hg _⟩
  have hx := Int.emod_add_mul_ediv x M
  have hy := Int.emod_add_mul_ediv y M
  have hx0 := Int.emod_nonneg x hMpos.ne'
  have hy0 := Int.emod_nonneg y hMpos.ne'
  have hx1 := Int.emod_lt_of_pos x hMpos
  have hy1 := Int.emod_lt_of_pos y hMpos
  simp only [gE, Fin.val_zero, Function.iterate_zero, id, Finset.mem_product, Finset.mem_Ico,
    Finset.mem_univ, and_true]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

theorem edgeClasses_finite {β : Pt} (hβ : β ≠ 0) :
    {q : Cell β | ∃ e : EIdx, cls β (edgeSet e) = q}.Finite := by
  refine Set.Finite.subset ((Finset.finite_toSet (Finset.Ico (0 : ℤ) (3 * normSq β) ×ˢ
        Finset.Ico (0 : ℤ) (3 * normSq β) ×ˢ (Finset.univ : Finset (Fin 3)))).image
      (fun e => cls β (edgeSet e))) ?_
  rintro q ⟨e, rfl⟩
  obtain ⟨e', he', hcls⟩ := finite_edge_rep hβ e
  exact ⟨e', Finset.mem_coe.2 he', hcls⟩

theorem foldClasses_finite {β : Pt} (hβ : β ≠ 0) (c : Cell β → Bool) :
    {q : Cell β | IsFold β c q}.Finite := by
  refine (edgeClasses_finite hβ).subset ?_
  intro q hq
  obtain ⟨e, he, _⟩ := (isFold_iff β c q).1 hq
  exact ⟨e, he⟩

end Schwartz
