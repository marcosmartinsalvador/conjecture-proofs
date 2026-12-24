import conjectures.simple_symmetric_venn.Elect
import conjectures.simple_symmetric_venn.Small

/-- Simple symmetric Venn diagrams exist for every prime number of curves. -/
theorem result : Claim := by
  intro n hp
  have key : ∃ m, 0 < m ∧ Nonempty (SymmVenn.Sweep n m) := by
    by_cases hn : 11 ≤ n
    · have : Fact n.Prime := ⟨hp⟩
      have : NeZero n := ⟨by omega⟩
      obtain ⟨E⟩ := SymmVenn.exists_pick hn
      exact SymmVenn.sweep_of_pick (by omega) (isUnit_iff_ne_zero.2 (neg_ne_zero.2 (SymmVenn.two_ne hn))) E
    · have : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7 := by
        have h2 := hp.two_le
        interval_cases n <;> first | omega | exact absurd hp (by norm_num)
      rcases this with rfl | rfl | rfl | rfl
      · exact SymmVenn.sweep_two
      · exact SymmVenn.sweep_three
      · exact SymmVenn.sweep_five
      · exact SymmVenn.sweep_seven
  obtain ⟨m, hm, ⟨W⟩⟩ := key
  exact W.diagram (Nat.mul_pos hp.pos hm)
