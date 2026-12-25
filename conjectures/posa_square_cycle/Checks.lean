import conjectures.posa_square_cycle.Statement
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic

/-!
Small tests of the definitions in `Statement.lean`. They are not used in the proof.
-/

namespace Posa.Checks

/-- Cyclic distances go both ways round. -/
example : cyclicDist (0 : Fin 7) 6 = 1 ∧ cyclicDist (1 : Fin 7) 6 = 2 ∧
    cyclicDist (5 : Fin 7) 2 = 3 ∧ cyclicDist (4 : Fin 7) 4 = 0 := by decide

/-- On five points any two points are at distance one or two, so only the complete graph contains
the square of a Hamilton cycle. -/
theorem five_points (G : SimpleGraph (Fin 5)) (h : ContainsHamiltonCyclePower G 2) : G = ⊤ := by
  obtain ⟨f, hf⟩ := h
  have h5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
  have key : ∀ i j : Fin (Fintype.card (Fin 5)), cyclicDist i j ≤ 2 := by
    intro i j
    have hi := i.2
    have hj := j.2
    unfold cyclicDist
    simp only
    split_ifs <;> omega
  ext x y
  constructor
  · intro hxy
    exact hxy.ne
  · intro hxy
    have hne : f.symm x ≠ f.symm y := fun e => hxy (f.symm.injective e)
    have := hf _ _ hne (key _ _)
    simpa using this

/-- The bound cannot be lowered by one on six points: in the complete bipartite graph on three and
three points every point has three neighbours, and it does not contain the square of a Hamilton
cycle. -/
theorem bipartite_six :
    ¬ ContainsHamiltonCyclePower (completeBipartiteGraph (Fin 3) (Fin 3)) 2 := by
  rintro ⟨f, hf⟩
  have h6 : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
  have h01 := hf ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) (by simp [cyclicDist])
  have h12 := hf ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp [cyclicDist])
  have h02 := hf ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp [cyclicDist])
  revert h01 h12 h02
  rcases f ⟨0, by omega⟩ with a | a <;> rcases f ⟨1, by omega⟩ with b | b <;>
    rcases f ⟨2, by omega⟩ with c | c <;> simp

/-- A complete graph contains every power of a Hamilton cycle. -/
theorem complete (n k : ℕ) : ContainsHamiltonCyclePower (⊤ : SimpleGraph (Fin n)) k :=
  ⟨(finCongr (Fintype.card_fin n)), fun _ _ hij _ => fun e => hij ((finCongr _).injective e)⟩

end Posa.Checks
