import conjectures.heawood_empire.T_merge_5_4_1_0
import conjectures.heawood_empire.T_mid_5_10_h2b_1_0
import conjectures.heawood_empire.T_mid_5_10_h8b_1_0

/-! Ordinary surfaces, `n = 12 s + 5`, `10` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_5_10 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 11 = 12 * s + 5) :
    Best2 m (12 * s + 5) := by
  obtain ⟨j, he⟩ := he
  have h : (11 ≤ s ∧ 8 ≤ m ∧ m + 13 ≤ 2 * s) ∨
      (9 ≤ s ∧ 18 ≤ m + 1 ∧ m + 1 ≤ 2 * s) ∨
      (12 ≤ s ∧ 2 ≤ m ∧ m + 21 ≤ 2 * s) := by omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact xmid_5_10_h8b_1_0_ok.best xmid_5_10_h8b_1_0_num (t := (s - 11) / 1)
      (by change s = 1 * ((s - 11) / 1) + 11; omega) (by change 0 ≤ (s - 11) / 1; omega)
      (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-20) ∧ ((8 : ℤ) + (-20) + (m : ℤ)) % 2 = 1; omega)
  · exact xmerge_5_4_1_0_ok.bestM xmerge_5_4_1_0_mg xmerge_5_4_1_0_mnum (t := (s - 9) / 1)
      (by change s = 1 * ((s - 9) / 1) + 9; omega) (by change 0 ≤ (s - 9) / 1; omega) (by omega)
      (by change (18 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 18 + 2 * s + (-17) ∧ ((18 : ℤ) + (-17) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
  · exact xmid_5_10_h2b_1_0_ok.best xmid_5_10_h2b_1_0_num (t := (s - 12) / 1)
      (by change s = 1 * ((s - 12) / 1) + 12; omega) (by change 0 ≤ (s - 12) / 1; omega)
      (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-22) ∧ ((2 : ℤ) + (-22) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
