import Mathlib
import conjectures.berge_side_arcs.Statement

/-!
Small facts that would fail if a definition of the statement were wrong.
-/

namespace BergeSideArcs

/-- On the path `0, 1, 2, 3`, with `k = 4`: the arcs `0 → 2` and `3 → 1` are side arcs, the arc
`1 → 2` of the path and the arc `3 → 0` into the first vertex are not. -/
theorem sideArc_examples :
    SideArc 4 [(0 : Fin 4), 1, 2, 3] 0 2 ∧ SideArc 4 [(0 : Fin 4), 1, 2, 3] 3 1 ∧
      ¬ SideArc 4 [(0 : Fin 4), 1, 2, 3] 1 2 ∧ ¬ SideArc 4 [(0 : Fin 4), 1, 2, 3] 3 0 ∧
      ¬ SideArc 5 [(0 : Fin 4), 1, 2, 3] 0 2 := by
  unfold SideArc; decide

/-- The norm: a path with five vertices and one with two have norm `3 + 2` for `k = 3`. -/
theorem kNorm_example : kNorm 3 ({[0, 1, 2, 3, 4], [5, 6]} : Finset (List (Fin 7))) = 5 := by decide

/-- One path that contains every vertex is `k`-optimal as soon as it has at least `k` vertices
and no path partition has a smaller norm; for the two-cycle and `k = 1` the partition into one
path is optimal and the partition into two single vertices is not. -/
theorem optimal_example :
    IsKOptimal (fun u v : Fin 2 => u ≠ v) 1 {[0, 1]} ∧
      ¬ IsKOptimal (fun u v : Fin 2 => u ≠ v) 1 {[0], [1]} := by
  have h1 : IsPathPartition (fun u v : Fin 2 => u ≠ v) {[0, 1]} := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact ⟨by simp, by decide, by simp⟩
    · intro v
      refine ⟨[0, 1], ⟨by simp, by fin_cases v <;> simp⟩, ?_⟩
      rintro q ⟨hq, _⟩
      simpa using hq
  refine ⟨⟨h1, ?_⟩, ?_⟩
  · intro Q hQ
    obtain ⟨q, ⟨hq, hv⟩, _⟩ := hQ.2 0
    have h2 : 1 ≤ min q.length 1 := le_min (List.length_pos_of_mem hv) le_rfl
    have h3 : min q.length 1 ≤ kNorm 1 Q :=
      Finset.single_le_sum (f := fun p : List (Fin 2) => min p.length 1) (fun _ _ => Nat.zero_le _) hq
    calc kNorm 1 ({[0, 1]} : Finset (List (Fin 2))) = 1 := by decide
      _ ≤ _ := h2.trans h3
  · intro h
    have := h.2 _ h1
    revert this
    decide

end BergeSideArcs
