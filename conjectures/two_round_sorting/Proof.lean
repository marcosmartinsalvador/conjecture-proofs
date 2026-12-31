import conjectures.two_round_sorting.NumUp

/-!
The fewest questions that sort `n` things in two rounds are of the order `n ^ (3 / 2) √(log n)`.
-/

theorem result : Claim := by
  obtain ⟨C, hC⟩ := TwoRound.upper
  exact ⟨1 / 65536, C, by norm_num, fun n hn => ⟨hC n hn, fun _ hm => TwoRound.lower hn hm⟩⟩
