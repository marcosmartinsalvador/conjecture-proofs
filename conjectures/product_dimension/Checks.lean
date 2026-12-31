import conjectures.product_dimension.Proof

/-! Facts that would fail if a definition were wrong, and two consequences. -/

namespace ProductDimension

/-- Every finite order has a realizer, so `dimension` is never the junk value `0`. -/
theorem dimension_pos (P : Type) [Fintype P] [PartialOrder P] :
    0 < dimension P ∧ Realizes (dimension P) P := by
  classical
  rcases isEmpty_or_nonempty P with h | h
  · refine realizes_dimension (d := 1) one_pos ⟨fun _ => LinearOrder.lift' (fun x : P => (0 : ℕ))
      (fun x => (h.false x).elim), fun x => (h.false x).elim⟩
  · refine realizes_dimension Fintype.card_pos
      (realizes_of_maps (ι := P) (fun a x => decide (¬ x ≤ a)) ?_ ?_)
    · intro a x y hxy
      by_cases h1 : x ≤ a
      · simp [h1]
      · have h2 : ¬ y ≤ a := fun h2 => h1 (hxy.trans h2)
        simp [h1, h2]
    · intro x y hxy
      exact ⟨y, by simp [hxy]⟩

/-- A linear order has dimension one. -/
theorem dimension_linear (P : Type) [LinearOrder P] : dimension P = 1 := by
  have h : Realizes 1 P := ⟨fun _ => inferInstance, fun x y => by simp⟩
  have h1 := dimension_le one_pos h
  have h2 := (realizes_dimension one_pos h).1
  omega

/-- An order with two incomparable elements has dimension at least two. -/
theorem two_le_dimension (P : Type) [Fintype P] [PartialOrder P] {x y : P}
    (h1 : ¬ x ≤ y) (h2 : ¬ y ≤ x) : 2 ≤ dimension P := by
  obtain ⟨h0, L, hL⟩ := dimension_pos P
  by_contra h
  have hd : dimension P = 1 := by omega
  have hi : ∀ i j : Fin (dimension P), i = j := by
    intro i j; ext; have := i.2; have := j.2; omega
  rw [hL, not_forall] at h1 h2
  obtain ⟨i, h1⟩ := h1
  obtain ⟨j, h2⟩ := h2
  rw [hi j i] at h2
  exact ((L i).le_total x y).elim h1 h2

/-- The trivial lower bound. -/
theorem max_le_dimension_prod (P Q : Type) [Fintype P] [Fintype Q] [PartialOrder P] [PartialOrder Q]
    [Nonempty P] [Nonempty Q] : max (dimension P) (dimension Q) ≤ dimension (P × Q) := by
  obtain ⟨h0, h⟩ := dimension_pos (P × Q)
  exact max_le (dimension_le h0 h.fst) (dimension_le h0 h.snd)

/-- The Kelly-Trotter bound fails by as much as wanted (Dong and Wang 2026 were first). -/
theorem kelly_trotter_fails (c : ℕ) :
    ∃ (P Q : Type) (_ : Fintype P) (_ : Fintype Q) (_ : PartialOrder P) (_ : PartialOrder Q),
      dimension (P × Q) + c < dimension P + dimension Q := by
  obtain ⟨P, Q, iP, iQ, oP, oQ, h1, h2, h3⟩ := result (1 / 2) (by norm_num) (2 * c + 1)
  refine ⟨P, Q, iP, iQ, oP, oQ, ?_⟩
  have h4 : ((2 * dimension (P × Q) : ℕ) : ℝ) ≤ ((3 * min (dimension P) (dimension Q) : ℕ) : ℝ) := by
    push_cast at h3 ⊢; linarith
  have h5 : 2 * dimension (P × Q) ≤ 3 * min (dimension P) (dimension Q) := by exact_mod_cast h4
  rcases min_choice (dimension P) (dimension Q) with h | h <;> rw [h] at h5 <;> omega

end ProductDimension
