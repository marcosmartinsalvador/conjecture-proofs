import conjectures.round_selection.Proof

/-! Small facts that would fail if a definition were wrong. -/

namespace Rounds

open Finset

/-- Two things, one round: one comparison is enough, for both places. -/
example (t : Fin 2) : SelectsInRounds 1 2 t 1 := by
  refine ⟨fun _ _ => ⊤, fun _ _ _ _ => rfl, fun σ τ h => congrArg (fun ρ => ρ.symm t) (eq_of_lt_iff fun x y => ?_), fun σ => ?_⟩
  · rcases eq_or_ne x y with rfl | hne
    · simp
    · exact h 0 x y hne
  · have h1 : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      simp
    simp only [Finset.univ_unique, Finset.sum_singleton, h1]; norm_num

/-- And it is needed, in any number of rounds. -/
example {k n : ℕ} (hn : 2 ≤ n) {t : Fin n} {m : ℝ} (h : SelectsInRounds k n t m) : 1 ≤ m := one_le hn h

/-- One thing costs nothing, in no round at all. -/
example (t : Fin 1) : SelectsInRounds 0 1 t 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun _ _ _ => Subsingleton.elim _ _, fun _ => by simp⟩

/-- More rounds never cost more. -/
example {k n : ℕ} {t : Fin n} {m : ℝ} (h : SelectsInRounds k n t m) : SelectsInRounds (k + 1) n t m := by
  obtain ⟨Q, h1, h2, h3⟩ := h
  refine ⟨fun i σ => if h : (i : ℕ) < k then Q ⟨i, h⟩ σ else ⊥, ?_, ?_, ?_⟩
  · intro i σ τ h
    by_cases hi : (i : ℕ) < k
    · simp only [hi, dite_true]
      refine h1 ⟨i, hi⟩ σ τ fun j hj => ?_
      have := h ⟨j, by omega⟩ hj
      simpa using this
    · simp only [hi, dite_false]
  · intro σ τ h
    refine h2 σ τ fun j => ?_
    have := h ⟨j, by omega⟩
    simpa using this
  · intro σ
    rw [Fin.sum_univ_castSucc]
    simpa using h3 σ

end Rounds
