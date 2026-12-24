import Mathlib

/-!
# The hypotheses of the claim can hold

Two edge-disjoint 5-cycles in `K₅` with all five vertices in common: the statement is not empty.
-/

namespace WinterSix

open SimpleGraph

/-- The 5-cycle 0-1-2-3-4-0 and the pentagram 0-2-4-1-3-0 in `K₅`: the hypotheses of the claim
can hold, with five common vertices. -/
def C5 : (⊤ : SimpleGraph (Fin 5)).Walk 0 0 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 1) <| .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 1 2) <|
  .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 2 3) <| .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 3 4) <|
  .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 4 0) .nil

def D5 : (⊤ : SimpleGraph (Fin 5)).Walk 0 0 :=
  .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 0 2) <| .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 2 4) <|
  .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 4 1) <| .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 1 3) <|
  .cons (by decide : (⊤ : SimpleGraph (Fin 5)).Adj 3 0) .nil

theorem sanity_C5_cycle : C5.IsCycle := by
  unfold C5; rw [Walk.cons_isCycle_iff]; exact ⟨by rw [Walk.isPath_def]; decide, by decide⟩
theorem sanity_D5_cycle : D5.IsCycle := by
  unfold D5; rw [Walk.cons_isCycle_iff]; exact ⟨by rw [Walk.isPath_def]; decide, by decide⟩
theorem sanity_lengths : C5.length = 4 + 1 ∧ D5.length = 4 + 1 := by decide
theorem sanity_disjoint : ∀ e ∈ C5.edges, e ∉ D5.edges := by decide
theorem sanity_common : {v | v ∈ C5.support ∧ v ∈ D5.support}.ncard = 5 := by
  rw [show {v | v ∈ C5.support ∧ v ∈ D5.support} = Set.univ by ext v; fin_cases v <;> decide]
  simp

end WinterSix
