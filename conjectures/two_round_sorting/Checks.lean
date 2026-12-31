import conjectures.two_round_sorting.Proof

/-! Small facts that would fail if a definition were wrong. -/

namespace TwoRound

/-- Two items: one comparison is enough. -/
example : SortsInTwoRounds 2 1 := by
  refine ⟨⊤, fun _ => ⊥, fun _ _ _ => rfl, fun σ τ h _ => eq_of_lt_iff fun x y => ?_, fun σ => ?_⟩
  · rcases eq_or_ne x y with rfl | hne
    · simp
    · exact h x y hne
  · have h1 : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
      simp
    have h2 : (⊥ : SimpleGraph (Fin 2)).edgeSet.ncard = 0 := by simp
    rw [h1, h2]; norm_num

/-- And it is needed. -/
example {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (h : SortsInTwoRounds n m) : 1 ≤ m := one_le hn h

/-- One round alone cannot leave out a pair: if round two asks nothing, round one asks every pair. -/
example {n : ℕ} (G : SimpleGraph (Fin n)) (h : ∀ σ τ, SameAnswers G σ τ → σ = τ) (a b : Fin n) (hab : a ≠ b) :
    G.Adj a b := by
  -- `a` and `b` side by side in one block, everything else in later blocks
  by_contra hadj
  have h1 := must_ask (G := G) (H := fun _ => ⊥) (fun _ _ _ => rfl) (fun σ τ h1 _ => h σ τ h1)
    (b := fun x => if x = a ∨ x = b then 0 else 1) (sd := fun x => decide (x = b)) (k := 1) ⟨by
      intro x y _ hx hx' hy
      have hyb : y = b := by simpa using hy
      have hxb : x ≠ b := by simpa using hx'
      have hxa : x = a := by
        by_contra hne
        simp [hne, hxb] at hx
      rw [hxa, hyb]; exact hadj⟩
  obtain ⟨σ, hσ⟩ := h1
  have := hσ a b (by simp) (by simp) (by simpa using hab) (by simp)
  simp at this

end TwoRound
