import conjectures.heawood_empire.T_mid_4_9_h2b_2_0
import conjectures.heawood_empire.T_mid_4_9_h2b_2_1
import conjectures.heawood_empire.T_mid_4_9_h8_1_0
import conjectures.heawood_empire.T_mid_4_9_h8b_2_0
import conjectures.heawood_empire.T_st_4_9_1_0

/-! Ordinary surfaces, `n = 12 s + 4`, `9` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_4_9 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 10 = 12 * s + 4) :
    Best2 m (12 * s + 4) := by
  obtain ⟨j, he⟩ := he
  have hT : s % 2 = 0 ∨ s % 2 = 1 := by omega
  rcases hT with hT | hT
  · have h : (8 ≤ s ∧ 14 ≤ m ∧ m + 1 ≤ 2 * s) ∨
        (12 ≤ s ∧ 2 ≤ m ∧ m + 21 ≤ 2 * s) ∨
        (12 ≤ s ∧ 8 ≤ m ∧ m + 13 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xst_4_9_1_0_ok.best xst_4_9_1_0_num (t := (s - 8) / 1)
        (by change s = 1 * ((s - 8) / 1) + 8; omega) (by change 0 ≤ (s - 8) / 1; omega)
        (by change (14 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 14 + 2 * s + (-14) ∧ ((14 : ℤ) + (-14) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_4_9_h2b_2_0_ok.best xmid_4_9_h2b_2_0_num (t := (s - 12) / 2)
        (by change s = 2 * ((s - 12) / 2) + 12; omega) (by change 0 ≤ (s - 12) / 2; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-22) ∧ ((2 : ℤ) + (-22) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_4_9_h8b_2_0_ok.best xmid_4_9_h8b_2_0_num (t := (s - 12) / 2)
        (by change s = 2 * ((s - 12) / 2) + 12; omega) (by change 0 ≤ (s - 12) / 2; omega)
        (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-20) ∧ ((8 : ℤ) + (-20) + (m : ℤ)) % 2 = 1; omega)
  · have h : (8 ≤ s ∧ 14 ≤ m ∧ m + 1 ≤ 2 * s) ∨
        (13 ≤ s ∧ 8 ≤ m ∧ m + 17 ≤ 2 * s) ∨
        (13 ≤ s ∧ 2 ≤ m ∧ m + 21 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xst_4_9_1_0_ok.best xst_4_9_1_0_num (t := (s - 8) / 1)
        (by change s = 1 * ((s - 8) / 1) + 8; omega) (by change 0 ≤ (s - 8) / 1; omega)
        (by change (14 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 14 + 2 * s + (-14) ∧ ((14 : ℤ) + (-14) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_4_9_h8_1_0_ok.best xmid_4_9_h8_1_0_num (t := (s - 13) / 1)
        (by change s = 1 * ((s - 13) / 1) + 13; omega) (by change 0 ≤ (s - 13) / 1; omega)
        (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-24) ∧ ((8 : ℤ) + (-24) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_4_9_h2b_2_1_ok.best xmid_4_9_h2b_2_1_num (t := (s - 13) / 2)
        (by change s = 2 * ((s - 13) / 2) + 13; omega) (by change 0 ≤ (s - 13) / 2; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-22) ∧ ((2 : ℤ) + (-22) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
