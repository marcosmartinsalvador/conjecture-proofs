import conjectures.kotzig_cubes.Proof
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! Small facts that would fail if a definition in `Statement.lean` were wrong. Not used in the
proof. -/

namespace Kotzig

instance (d : ℕ) : DecidableRel (cube d).Adj :=
  fun x y => inferInstanceAs (Decidable (hammingDist x y = 1))

/-- The square is the cycle of length four. -/
theorem cube_two : Nonempty (cube 2 ≃g SimpleGraph.cycleGraph 4) :=
  ⟨{ toFun := fun x => if x 0 then (if x 1 then 2 else 1) else (if x 1 then 3 else 0)
     invFun := ![![false, false], ![true, false], ![true, true], ![false, true]]
     left_inv := by decide
     right_inv := by decide
     map_rel_iff' := by decide }⟩

/-- The usual cube has eight corners, three edges at each corner and twelve edges in all. -/
theorem cube_three : Fintype.card (Fin 3 → Bool) = 8 ∧ (∀ x, (cube 3).degree x = 3) ∧
    (cube 3).edgeFinset.card = 12 := by
  refine ⟨by decide, by decide +kernel, by decide +kernel⟩

/-- Sixteen points are enough for usual cubes, and nine for squares. -/
theorem small_yes : CubesSplit 3 16 ∧ CubesSplit 2 9 ∧ CubesSplit 1 2 := by
  refine ⟨(result _ _ ?_ ?_).2 ?_, (result _ _ ?_ ?_).2 ?_, (result _ _ ?_ ?_).2 ?_⟩ <;> decide

/-- Eight points do not work for usual cubes, nor five for squares. -/
theorem small_no : ¬ CubesSplit 3 8 ∧ ¬ CubesSplit 2 5 := by
  constructor <;> rw [result _ _ (by decide) (by decide)] <;> decide

end Kotzig
