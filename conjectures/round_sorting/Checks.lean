import conjectures.round_sorting.Proof

/-! Small facts that would fail if a definition were wrong. -/

namespace Rounds

open Finset

lemma eq_of_lt_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : ∀ x y, σ x < σ y ↔ τ x < τ y) : σ = τ := by
  have h1 : ∀ σ : Equiv.Perm (Fin n), ∀ x, #{z | σ z < σ x} = (σ x : ℕ) := by
    intro σ x
    calc #{z | σ z < σ x} = #(({z | σ z < σ x} : Finset (Fin n)).map σ.toEmbedding) := (card_map _).symm
      _ = #(Iio (σ x)) := by
          congr 1; ext z
          simp only [mem_map_equiv, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply, mem_Iio]
      _ = _ := Fin.card_Iio _
  ext x
  rw [← h1 σ x, ← h1 τ x]
  simp only [h]

/-- Two items, one round: one comparison is enough. -/
example : SortsInRounds 1 2 1 := by
  refine ⟨fun _ _ => ⊤, fun _ _ _ _ => rfl, fun σ τ h => eq_of_lt_iff fun x y => ?_, fun σ => ?_⟩
  · rcases eq_or_ne x y with rfl | hne
    · simp
    · exact h 0 x y hne
  · have h1 : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      simp
    simp only [Finset.univ_unique, Finset.sum_singleton, h1]; norm_num

/-- And it is needed, in any number of rounds. -/
example {k n : ℕ} (hn : 2 ≤ n) {m : ℝ} (h : SortsInRounds k n m) : 1 ≤ m := one_le hn h

/-- More rounds never cost more. -/
example {k n : ℕ} {m : ℝ} (h : SortsInRounds k n m) : SortsInRounds (k + 1) n m := by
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
