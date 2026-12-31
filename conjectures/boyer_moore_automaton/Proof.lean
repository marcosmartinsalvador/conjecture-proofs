import conjectures.boyer_moore_automaton.Round

namespace BoyerMoore

/-- For every `m ≥ 25` some pattern of `m` letters over two letters has at least
`2 ^ (⌊(m - 25) / 16⌋ + 1)` states. -/
theorem lower (m : ℕ) (hm : 25 ≤ m) :
    ∃ p : Fin m → Bool, 2 ^ ((m - 25) / 16 + 1) ≤ (States p).ncard := by
  obtain ⟨T, rfl⟩ : ∃ T, m = T + 8 := ⟨m - 8, by omega⟩
  exact ⟨pat ((T + 8 - 25) / 16) T, many (by omega)⟩

theorem upper {α : Type} (m : ℕ) (p : Fin m → α) : (States p).ncard ≤ 2 ^ m := by
  calc (States p).ncard ≤ (Set.univ : Set (Set (Fin m))).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = 2 ^ m := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fin]

end BoyerMoore

open BoyerMoore in
theorem result : Claim := by
  refine ⟨⟨2 ^ (1 / 32 : ℝ), Real.one_lt_rpow (by norm_num) (by norm_num), 48, fun m hm => ?_⟩,
    fun α m p => upper m p⟩
  obtain ⟨p, hp⟩ := lower m (by omega)
  refine ⟨p, ?_⟩
  have h1 : (1 : ℝ) ≤ 2 ^ (1 / 32 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
  calc ((2 : ℝ) ^ (1 / 32 : ℝ)) ^ m ≤ ((2 : ℝ) ^ (1 / 32 : ℝ)) ^ (32 * ((m - 25) / 16 + 1)) :=
        pow_le_pow_right₀ h1 (by omega)
    _ = 2 ^ ((m - 25) / 16 + 1) := by
        rw [pow_mul, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 32 : ℝ)) 32, ← Real.rpow_mul (by norm_num)]
        norm_num
    _ ≤ _ := by exact_mod_cast hp
