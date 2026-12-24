import conjectures.polyhedra_simple_grid.Three

/-! Section 3 of `PROOF.md`: every set of corners of a triangulated sphere has a corner with at most six neighbours in it. -/

namespace PolyhedraGrid

open Finset Classical Sphere

variable {V : Type} [Fintype V] {S : Sphere V}

/-- the neighbours of `x` in the set `A` -/
noncomputable def nb (S : Sphere V) (A : Finset V) (x : V) : Finset V := {y ∈ A | S.Adj x y}

theorem exists_low {a b c : V} (hT : S.T a b c) {A : Finset V} (hA : A.Nonempty) : ∃ f ∈ A, #(nb S A f) ≤ 6 := by
  obtain ⟨ρ, W⟩ := exists_wood (S := S) ![a, b, c] hT
  by_cases h7 : #A ≤ 7
  · obtain ⟨f, hf⟩ := hA
    refine ⟨f, hf, ?_⟩
    have : nb S A f ⊆ A.erase f := fun y hy => by
      rw [nb, mem_filter] at hy; exact mem_erase.2 ⟨hy.2.ne.symm, hy.1⟩
    have := card_le_card this
    rw [card_erase_of_mem hf] at this; omega
  by_contra hcon
  push Not at hcon
  let E : Finset (V × V) := {q ∈ A ×ˢ A | S.Adj q.1 q.2}
  have h1 : 7 * #A ≤ #E := by
    have e : #E = ∑ x ∈ A, #(nb S A x) := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A) (fun q hq => by
        have := (mem_filter.1 hq).1; exact (mem_product.1 this).1)]
      refine sum_congr rfl fun x hx => ?_
      refine card_bij (fun q _ => q.2) ?_ ?_ ?_
      · intro q hq
        simp only [E, mem_filter, mem_product, nb] at hq ⊢
        obtain ⟨⟨⟨-, h2⟩, h3⟩, rfl⟩ := hq; exact ⟨h2, h3⟩
      · rintro ⟨x1, y1⟩ hq ⟨x2, y2⟩ hq' h
        simp only [mem_filter] at hq hq' h
        rw [Prod.mk.injEq]; exact ⟨hq.2.trans hq'.2.symm, h⟩
      · intro y hy
        simp only [E, mem_filter, mem_product, nb] at hy ⊢
        exact ⟨(x, y), ⟨⟨⟨hx, hy.1⟩, hy.2⟩, rfl⟩, rfl⟩
    rw [e, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => hcon x hx
  let F : Fin 3 → Finset (V × V) := fun i => {q ∈ A ×ˢ A | Par ρ i q.1 q.2}
  let F' : Fin 3 → Finset (V × V) := fun i => {q ∈ A ×ˢ A | Par ρ i q.2 q.1}
  have pu : ∀ {i x y y'}, Par ρ i x y → Par ρ i x y' → y = y' := fun {i x y y'} h h' =>
    W.inj i (le_antisymm (h.2 _ h'.1) (h'.2 _ h.1))
  have hF : ∀ i, #(F i) ≤ #A := fun i => by
    refine card_le_card_of_injOn Prod.fst (fun q hq => (mem_product.1 (mem_filter.1 hq).1).1) ?_
    rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq' h
    have h1 := (mem_filter.1 hq).2; have h2 := (mem_filter.1 hq').2
    simp only at h h1 h2; subst h; rw [pu h1 h2]
  have hF' : ∀ i, #(F' i) ≤ #A := fun i => by
    refine card_le_card_of_injOn Prod.snd (fun q hq => (mem_product.1 (mem_filter.1 hq).1).2) ?_
    rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq' h
    have h1 := (mem_filter.1 hq).2; have h2 := (mem_filter.1 hq').2
    simp only at h h1 h2; subst h; rw [pu h1 h2]
  let O : Finset (V × V) := ((univ : Finset (Fin 3 × Fin 3)).filter fun q => q.1 ≠ q.2).image
    fun q => (![a, b, c] q.1, ![a, b, c] q.2)
  have hO : #O ≤ 6 := card_image_le.trans (by decide)
  have h2 : E ⊆ O ∪ (univ.biUnion F ∪ univ.biUnion F') := by
    rintro ⟨x, y⟩ hq
    obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
    by_cases h : ∃ i j, x = ![a, b, c] i ∧ y = ![a, b, c] j
    · obtain ⟨i, j, hi, hj⟩ := h
      refine mem_union_left _ (mem_image.2 ⟨(i, j), mem_filter.2 ⟨mem_univ _, ?_⟩, by rw [hi, hj]⟩)
      rintro hij; simp only at hij; subst hij; exact hq2.ne (hi.trans hj.symm)
    · push Not at h
      obtain ⟨i, hi | hi⟩ := W.edge x y hq2 (fun i j h' => h i j h'.1 h'.2)
      · exact mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨hq1, hi⟩⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨hq1, hi⟩⟩))
  have h3 := card_le_card h2
  have h4 := card_union_le O (univ.biUnion F ∪ univ.biUnion F')
  have h5 := card_union_le (univ.biUnion F) (univ.biUnion F')
  have h6 : #(univ.biUnion F) ≤ 3 * #A := card_biUnion_le.trans ((sum_le_sum fun i _ => hF i).trans (by simp))
  have h7' : #(univ.biUnion F') ≤ 3 * #A := card_biUnion_le.trans ((sum_le_sum fun i _ => hF' i).trans (by simp))
  omega

end PolyhedraGrid
