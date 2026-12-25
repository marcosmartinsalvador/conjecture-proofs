import conjectures.heawood_empire.T_merge_10_3_2_0
import conjectures.heawood_empire.T_merge_10_3_2_1
import conjectures.heawood_empire.T_mid_10_9_h2b_1_0
import conjectures.heawood_empire.T_mid_10_9_h8_1_0

/-! Ordinary surfaces, `n = 12 s + 10`, `9` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_10_9 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 10 = 12 * s + 10) :
    Best2 m (12 * s + 10) := by
  obtain ⟨j, he⟩ := he
  have hT : s % 2 = 0 ∨ s % 2 = 1 := by omega
  rcases hT with hT | hT
  · have h : (11 ≤ s ∧ 2 ≤ m ∧ m + 20 ≤ 2 * s) ∨
        (8 ≤ s ∧ 14 ≤ m + 1 ∧ m ≤ 2 * s) ∨
        (12 ≤ s ∧ 8 ≤ m ∧ m + 16 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_10_9_h2b_1_0_ok.best xmid_10_9_h2b_1_0_num (t := (s - 11) / 1)
        (by change s = 1 * ((s - 11) / 1) + 11; omega) (by change 0 ≤ (s - 11) / 1; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-21) ∧ ((2 : ℤ) + (-21) + (m : ℤ)) % 2 = 1; omega)
    · exact xmerge_10_3_2_0_ok.bestM xmerge_10_3_2_0_mg xmerge_10_3_2_0_mnum (t := (s - 8) / 2)
        (by change s = 2 * ((s - 8) / 2) + 8; omega) (by change 0 ≤ (s - 8) / 2; omega) (by omega)
        (by change (14 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 14 + 2 * s + (-12) ∧ ((14 : ℤ) + (-12) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
    · exact xmid_10_9_h8_1_0_ok.best xmid_10_9_h8_1_0_num (t := (s - 12) / 1)
        (by change s = 1 * ((s - 12) / 1) + 12; omega) (by change 0 ≤ (s - 12) / 1; omega)
        (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-23) ∧ ((8 : ℤ) + (-23) + (m : ℤ)) % 2 = 1; omega)
  · have h : (11 ≤ s ∧ 2 ≤ m ∧ m + 20 ≤ 2 * s) ∨
        (9 ≤ s ∧ 16 ≤ m + 1 ∧ m ≤ 2 * s) ∨
        (12 ≤ s ∧ 8 ≤ m ∧ m + 16 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_10_9_h2b_1_0_ok.best xmid_10_9_h2b_1_0_num (t := (s - 11) / 1)
        (by change s = 1 * ((s - 11) / 1) + 11; omega) (by change 0 ≤ (s - 11) / 1; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-21) ∧ ((2 : ℤ) + (-21) + (m : ℤ)) % 2 = 1; omega)
    · exact xmerge_10_3_2_1_ok.bestM xmerge_10_3_2_1_mg xmerge_10_3_2_1_mnum (t := (s - 9) / 2)
        (by change s = 2 * ((s - 9) / 2) + 9; omega) (by change 0 ≤ (s - 9) / 2; omega) (by omega)
        (by change (16 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 16 + 2 * s + (-14) ∧ ((16 : ℤ) + (-14) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
    · exact xmid_10_9_h8_1_0_ok.best xmid_10_9_h8_1_0_num (t := (s - 12) / 1)
        (by change s = 1 * ((s - 12) / 1) + 12; omega) (by change 0 ≤ (s - 12) / 1; omega)
        (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-23) ∧ ((8 : ℤ) + (-23) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
