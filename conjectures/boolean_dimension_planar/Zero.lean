import conjectures.boolean_dimension_planar.DrawD

/-!
The theorem of Blake, Micek and Trotter (arXiv 2206.06942), with our own proof and a larger constant:
finite posets with a least element and a planar cover graph have bounded Boolean dimension.
-/

namespace BDP

open Classical

theorem reach_covBy {α : Type*} [Fintype α] [PartialOrder α] (a b : α) :
    Reach (fun x y : α => x ⋖ y) a b ↔ a ≤ b := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans h.le
  · intro h
    haveI : LocallyFiniteOrder α := Fintype.toLocallyFiniteOrder
    exact le_iff_reflTransGen_covBy.1 h

/-- 20 comparisons of numbers, and one fixed rule `Phi` for all such posets -/
theorem planar_with_zero {α : Type*} [Fintype α] [PartialOrder α] [OrderBot α] {φ : α → ℝ × ℝ}
    (inj : Function.Injective φ) (h : Straight (fun a b : α => a ⋖ b ∨ b ⋖ a) φ) :
    ∃ f : Fin 20 → α → ℕ, ∀ u b : α, u ≠ b → (u ≤ b ↔ Phi fun i => f i u < f i b) := by
  obtain ⟨P, hP⟩ := exists_pmap (fun a b => Or.symm) (fun a q => by
    rcases q with q | q <;> exact lt_irrefl _ q.lt) inj h
  obtain ⟨f, hf⟩ := one_source P (E := fun x y : α => x ⋖ y) (root := ⊥)
    { adj := fun x y q => by rw [hP]; exact Or.inl q
      irr := fun x q => lt_irrefl _ q.lt
      ac := fun a b q r => le_antisymm ((reach_covBy a b).1 q) ((reach_covBy b a).1 r)
      src := fun v => (reach_covBy ⊥ v).2 bot_le }
  exact ⟨f, fun u b hne => by rw [← reach_covBy]; exact hf u b hne⟩

end BDP
