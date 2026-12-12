import conjectures.queue_by_stack.CoreDef
import conjectures.queue_by_stack.Basic

/-!
The reflection `R_s` maps each `(A, D)` list onto another whole `(A, D)` list and preserves
the order of `Y` on it.
-/

namespace QueueByStack.Analysis

variable {m : ℕ}

theorem refl_refl (s x : Pt m) : refl s (refl s x) = x := by
  unfold refl
  exact sub_sub_cancel s x

/-- The reflection as a permutation of the points. -/
def reflPerm (s : Pt m) : Equiv.Perm (Pt m) where
  toFun := refl s
  invFun := refl s
  left_inv := refl_refl s
  right_inv := refl_refl s

theorem refl_lists {K : ℕ} (S : Fin (64 * m) → ZMod (2 ^ m)) (Y : ZMod (2 ^ m) → ℕ)
    (C : Fin (64 * m) → ZMod (2 ^ m) → Fin K) (hC : Constraints m K S Y C) (a : ℕ)
    (i : Fin (64 * m)) :
    (∀ x y : Pt m, labAD a (S i) (C i) (refl (S i) x) = labAD a (S i) (C i) (refl (S i) y) ↔
        labAD a (S i) (C i) x = labAD a (S i) (C i) y) ∧
    (∀ x y : Pt m, labAD a (S i) (C i) x = labAD a (S i) (C i) y →
        (Y (refl (S i) x) < Y (refl (S i) y) ↔ Y x < Y y)) := by
  have key : ∀ x y : Pt m, labAD a (S i) (C i) x = labAD a (S i) (C i) y →
      labAD a (S i) (C i) (refl (S i) x) = labAD a (S i) (C i) (refl (S i) y) := by
    intro x y h
    simp only [labAD, labD, Prod.mk.injEq] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h3, hC.colour_of_image i x y h2, ?_⟩
    rw [refl_refl, refl_refl]
    exact h1
  have first : ∀ x y : Pt m,
      labAD a (S i) (C i) (refl (S i) x) = labAD a (S i) (C i) (refl (S i) y) ↔
        labAD a (S i) (C i) x = labAD a (S i) (C i) y := by
    intro x y
    refine ⟨fun h => ?_, key x y⟩
    have := key _ _ h
    rwa [refl_refl, refl_refl] at this
  have colour : ∀ x y : Pt m, labAD a (S i) (C i) x = labAD a (S i) (C i) y →
      C i x = C i y := by
    intro x y h
    simp only [labAD, labD, Prod.mk.injEq] at h
    exact h.2.1
  refine ⟨first, fun x y h => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · have hR := colour _ _ (key x y h)
    have := hC.increasing i (refl (S i) x) (refl (S i) y) hR hlt
    change Y (refl (S i) (refl (S i) x)) < Y (refl (S i) (refl (S i) y)) at this
    rwa [refl_refl, refl_refl] at this
  · exact hC.increasing i x y (colour x y h) hlt

end QueueByStack.Analysis
