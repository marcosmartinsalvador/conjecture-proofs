import conjectures.round_sorting.NumLow

/-!
For every fixed `k`, the fewest questions that sort `n` things in `k` rounds are of the order
`n ^ (1 + 1 / k) (log n) ^ (1 - 1 / k)`.
-/

theorem result : Claim := by
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨c, hc, h1⟩ := Rounds.lower k
  obtain ⟨C, _, h2⟩ := Rounds.upper k
  exact ⟨c, C, hc, fun n hn => ⟨h2 n hn, fun m hm => h1 n hn m hm⟩⟩
