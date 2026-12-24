import conjectures.evasiveness_general_bound.Tree
import conjectures.evasiveness_general_bound.OliverAb

/-!
The interface between the two halves of the Lean proof.

`Case3Bound` is the bound for properties "of case 3" (the star has the property, the complete graph
on all vertices but one, plus that vertex isolated, does not) on `k = 4p + 1 + r` vertices, for a
prime `p ≡ 11 (mod 12)` and `2 ≤ r ≤ p - 3`. It is sections 2 and 3 of PROOF.md, computer step
included. `main_of_case3 : Case3Bound → Claim` is the rest (decision trees, the reduction of Kahn,
Saks and Sturtevant, prime powers, the choice of p).
-/

namespace Evasive

/-- The star with centre `c`: every pair that contains `c`. -/
def starGraph {k : ℕ} (c : Fin k) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel (fun a b => a = c ∨ b = c)

/-- All pairs that avoid `c`: a complete graph on the other vertices, and `c` isolated. -/
def coStarGraph {k : ℕ} (c : Fin k) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel (fun a b => a ≠ c ∧ b ≠ c)

/-- Sections 2 and 3 of PROOF.md: the bound `6p² − 2p` for case 3 on `4p + 1 + r` vertices. -/
def Case3Bound : Prop :=
  OliverAb →
  ∀ p r : ℕ, p.Prime → p % 12 = 11 → 2 ≤ r → r + 3 ≤ p →
  ∀ P : SimpleGraph (Fin (4 * p + 1 + r)) → Prop,
    (∀ G H : SimpleGraph (Fin (4 * p + 1 + r)), G ≤ H → P G → P H) →
    (∀ (G : SimpleGraph (Fin (4 * p + 1 + r))) (σ : Fin (4 * p + 1 + r) ≃ Fin (4 * p + 1 + r)),
      P (G.map σ.toEmbedding) ↔ P G) →
    P (starGraph ⟨0, by omega⟩) → ¬ P (coStarGraph ⟨0, by omega⟩) →
    ∀ t : DTree (Pair (4 * p + 1 + r)),
      (∀ x : Pair (4 * p + 1 + r) → Bool, t.eval x = true ↔ P (graphOf x)) →
      6 * p ^ 2 - 2 * p ≤ t.depth

end Evasive
