import Mathlib

/-!
A short list that meets every one of many large sets, by counting all lists.
-/

namespace Rounds

open Finset

lemma hitting {α : Type*} [Fintype α] [DecidableEq α] (U : Finset (Finset α)) (t : ℕ)
    (h : ∑ S ∈ U, (Fintype.card α - #S) ^ t < Fintype.card α ^ t) :
    ∃ T : Finset α, #T ≤ t ∧ ∀ S ∈ U, ¬ Disjoint S T := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : (univ : Finset (Fin t → α)) ⊆ U.biUnion fun S => Fintype.piFinset fun _ => Sᶜ := by
    intro T _
    obtain ⟨S, hS, hd⟩ := hcon (univ.image T) (card_image_le.trans (by simp))
    refine mem_biUnion.mpr ⟨S, hS, Fintype.mem_piFinset.mpr fun i => mem_compl.mpr fun hi => ?_⟩
    exact disjoint_left.mp hd hi (mem_image_of_mem _ (mem_univ i))
  have h2 := (card_le_card h1).trans card_biUnion_le
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_piFinset, prod_const, card_compl] at h2
  omega

end Rounds
