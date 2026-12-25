import conjectures.infinite_chess_undecidable.Statement

namespace InfiniteChess

/-- White cannot win from a set of positions that Black can always return to. -/
theorem not_wins (S : Board → Prop)
    (h : ∀ b, S b → ∀ s t, Legal b true s t →
      ∃ u v, Legal (move b s t) false u v ∧ S (move (move b s t) u v)) :
    ∀ b, WhiteWins b → ¬ S b := by
  intro b hb
  induction hb with
  | intro b s t legal _ _ ih =>
    intro hS
    obtain ⟨u, v, h1, h2⟩ := h b hS s t legal
    exact ih u v h1 h2

/-- White wins by a chain of checks that leave Black one answer each. -/
theorem wins_step (b : Board) (s t u v : Square) (legal : Legal b true s t)
    (hl : Legal (move b s t) false u v)
    (only : ∀ u' v', Legal (move b s t) false u' v' → u' = u ∧ v' = v)
    (h : WhiteWins (move (move b s t) u v)) : WhiteWins b :=
  .intro b s t legal (Or.inr ⟨u, v, hl⟩) fun u' v' h' => by
    obtain ⟨rfl, rfl⟩ := only u' v' h'; exact h

theorem wins_mate (b : Board) (s t : Square) (legal : Legal b true s t)
    (hc : InCheck (move b s t) false) (none : ∀ u v, ¬ Legal (move b s t) false u v) : WhiteWins b :=
  .intro b s t legal (Or.inl hc) fun u v h => absurd h (none u v)

end InfiniteChess
