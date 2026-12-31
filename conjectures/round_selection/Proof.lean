import conjectures.round_selection.NumFin

/-!
For every fixed `k`, the fewest questions that find the middle one of `n` things in `k` rounds are of the order
`n ^ (1 + 1 / (2 ^ k - 1)) (log n) ^ (1 - 1 / (2 ^ k - 1))`.
-/

lemma Rounds.ex_cast (k : ℕ) : ((Rounds.ex k + 1 : ℕ) : ℝ) = 2 ^ (k + 1) - 1 := by
  have h : ((Rounds.ex k + 2 : ℕ) : ℝ) = ((2 * 2 ^ k : ℕ) : ℝ) := by rw [Rounds.ex_eq]
  push_cast at h ⊢
  rw [pow_succ]; linarith

theorem result : Claim := by
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨c, hc, h1⟩ := Rounds.lower k
  obtain ⟨C, _, h2⟩ := Rounds.upper k
  refine ⟨c, C, hc, fun n hn => ?_⟩
  have e : Rounds.size (Rounds.ex k + 1) n = (n : ℝ) ^ (1 + 1 / (2 ^ (k + 1) - 1) : ℝ) *
      (Real.log n) ^ (1 - 1 / (2 ^ (k + 1) - 1) : ℝ) := by rw [Rounds.size, Rounds.ex_cast]
  rw [← e]
  exact ⟨h2 n hn, fun t ht m hm => h1 n hn t ht m hm⟩
