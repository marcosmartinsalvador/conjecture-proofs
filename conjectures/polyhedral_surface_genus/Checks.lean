import conjectures.polyhedral_surface_genus.Statement
import Mathlib.Tactic

/-! # Small tests of the definitions (not used in the proof) -/

namespace PolyhedralSurface

/-- The surface of a tetrahedron: all faces of `{0, 1, 2, 3}` except the empty one and the whole. -/
def tetra : Set (Finset (Fin 4)) := {s | s ≠ ∅ ∧ s ≠ Finset.univ}

instance : DecidablePred (· ∈ tetra) := fun s => by unfold tetra; infer_instance

/-- The four triangles, all directed outwards. -/
def tetraDir : List (Fin 4 × Fin 4 × Fin 4) :=
  [(1, 2, 3), (2, 3, 1), (3, 1, 2), (0, 2, 1), (2, 1, 0), (1, 0, 2),
   (0, 1, 3), (1, 3, 0), (3, 0, 1), (0, 3, 2), (3, 2, 0), (2, 0, 3)]

theorem tetra_count (k : ℕ) :
    {s ∈ tetra | s.card = k}.ncard = (Finset.univ.filter fun s => s ∈ tetra ∧ s.card = k).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext s
  simp

/-- The surface of a tetrahedron is a closed surface with 4 vertices and genus 0. -/
theorem tetra_genus : HasGenus tetra 4 0 := by
  refine ⟨⟨Set.toFinite _, ⟨{0}, by decide⟩, by decide, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he hc
    have : {t ∈ tetra | t.card = 3 ∧ e ⊆ t}
        = ↑(Finset.univ.filter fun t => t ∈ tetra ∧ t.card = 3 ∧ e ⊆ t) := by ext t; simp
    rw [this, Set.ncard_coe_finset]
    clear this
    revert e
    decide
  · intro v a b h h'
    by_cases hab : a = b
    · subst hab; exact .refl _
    · refine SimpleGraph.Adj.reachable ⟨?_, ?_⟩
      · exact Finset.card_eq_three.2 ⟨v, a, b, h.1, h'.1, hab, rfl⟩
      · have := h.1
        have := h'.1
        clear h h'
        revert v a b
        decide
  · intro a b _ _
    by_cases hab : a = b
    · subst hab; exact .refl _
    · refine SimpleGraph.Adj.reachable ⟨hab, ?_⟩
      revert a b
      decide
  · refine ⟨fun a b c => (a, b, c) ∈ tetraDir, by decide, by decide, ?_⟩
    have h : ∀ p ∈ tetraDir, ∀ r ∈ tetraDir, p.1 = r.1 → p.2.1 = r.2.1 → p.2.2 = r.2.2 := by
      decide
    exact fun a b c d h1 h2 => h _ h1 _ h2 rfl rfl
  · rw [tetra_count]; decide
  · rw [eulerChar, tetra_count, tetra_count, tetra_count]; decide

/-- A single triangle is not a closed surface: its edges lie in one triangle only. -/
theorem triangle_not_closed :
    ¬ IsClosedSurface {s : Finset (Fin 3) | s.Nonempty} := by
  intro h
  have h2 := h.two_triangles {0, 1} (by simp) (by decide)
  have : {t ∈ {s : Finset (Fin 3) | s.Nonempty} | t.card = 3 ∧ {0, 1} ⊆ t} = {Finset.univ} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    revert t
    decide
  rw [this, Set.ncard_singleton] at h2
  omega

end PolyhedralSurface
