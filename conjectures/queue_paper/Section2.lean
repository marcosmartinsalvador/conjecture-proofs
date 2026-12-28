import conjectures.queue_paper.Layout

/-! Section 2, first part: monotone colourings (Lemmas 2.1 and 2.2). -/

namespace QueuePaper

open SimpleGraph

variable {X Y κ : Type} {E : X → Y → Prop}

/-- **Lemma 2.1.** A `q`-queue layout of a bipartite graph gives orders of the two sides and a
monotone colouring with at most `2q` colours: the queue of the edge `(x, y)`, and whether `x`
comes before `y`. -/
theorem lemma_2_1 {q : ℕ} (h : HasQueueLayout (bipartiteGraph E) q) :
    ∃ (_ : LinearOrder X) (_ : LinearOrder Y) (φ : X → Y → Fin q × Bool), IsMonotone E φ := by
  classical
  obtain ⟨o, col, hcol⟩ := h
  refine ⟨LinearOrder.lift' (fun x : X => (Sum.inl x : X ⊕ Y)) Sum.inl_injective,
    LinearOrder.lift' (fun y : Y => (Sum.inr y : X ⊕ Y)) Sum.inr_injective,
    fun x y => (col s(.inl x, .inr y), decide ((Sum.inl x : X ⊕ Y) < .inr y)), ?_⟩
  intro x y x' y' h1 h2 hc hy
  change (Sum.inr y : X ⊕ Y) < .inr y' at hy
  change (Sum.inl x : X ⊕ Y) ≤ .inl x'
  by_contra hx
  rw [not_le] at hx
  obtain ⟨hc1, hc2⟩ := Prod.mk.inj hc
  have e1 : s((Sum.inl x : X ⊕ Y), .inr y) ∈
      edgeClass (bipartiteGraph E) col (col s(.inl x, .inr y)) := ⟨h1, rfl⟩
  have e2 : s((Sum.inl x' : X ⊕ Y), .inr y') ∈
      edgeClass (bipartiteGraph E) col (col s(.inl x, .inr y)) := ⟨h2, hc1.symm⟩
  rw [decide_eq_decide] at hc2
  by_cases hxy : (Sum.inl x : X ⊕ Y) < .inr y
  · -- `x' < x < y < y'`
    exact hcol _ _ _ _ _ e2 e1 ⟨hx, hxy, hy⟩
  · -- `y < y' < x' < x`
    have hxy' : (Sum.inr y' : X ⊕ Y) < .inl x' :=
      lt_of_le_of_ne (not_lt.mp (fun h => hxy (hc2.mpr h))) (by simp)
    exact hcol _ (.inr y) (.inl x) (.inr y') (.inl x') (mem_swap e1) (mem_swap e2)
      ⟨hy, hxy', hx⟩

variable [LinearOrder X] [LinearOrder Y] {φ : X → Y → κ}

/-- **Lemma 2.2(a).** -/
theorem lemma_2_2a (mono : IsMonotone E φ) {z z' : X} (hz : z < z') {y y' : Y} {c : κ}
    (h : E z y) (hc : φ z y = c) (h' : E z' y') (hc' : φ z' y' = c) : y ≤ y' := by
  by_contra hy
  exact absurd (mono z' y' z y h' h (hc'.trans hc.symm) (not_le.mp hy)) (not_le.mpr hz)

/-- **Lemma 2.2(b).** -/
theorem lemma_2_2b (mono : IsMonotone E φ) {x x' : X} {y₁ y y₂ : Y} {d : κ}
    (h₁ : E x y₁) (c₁ : φ x y₁ = d) (h₂ : E x y₂) (c₂ : φ x y₂ = d)
    (h : E x' y) (c : φ x' y = d) (lt₁ : y₁ < y) (lt₂ : y < y₂) : x' = x :=
  le_antisymm (mono x' y x y₂ h h₂ (c.trans c₂.symm) lt₂)
    (mono x y₁ x' y h₁ h (c₁.trans c.symm) lt₁)

end QueuePaper
