import conjectures.heawood_empire.T_merge_12_5_6_1
import conjectures.heawood_empire.T_merge_12_5_6_2
import conjectures.heawood_empire.T_merge_12_5_6_3
import conjectures.heawood_empire.T_merge_12_5_6_4
import conjectures.heawood_empire.T_merge_12_5_6_5
import conjectures.heawood_empire.T_mid_12_5_h2b_3_0
import conjectures.heawood_empire.T_mid_12_5_h2b_6_1
import conjectures.heawood_empire.T_mid_12_5_h2b_6_2
import conjectures.heawood_empire.T_mid_12_5_h2b_6_4
import conjectures.heawood_empire.T_mid_12_5_h2b_6_5
import conjectures.heawood_empire.T_st_12_5_6_0

/-! Ordinary surfaces, `n = 12 s + 12`, `5` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_12_5 {m s : ℕ} (hs : 19 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 6 = 12 * s + 12) :
    Best2 m (12 * s + 12) := by
  obtain ⟨j, he⟩ := he
  have hT : s % 6 = 0 ∨ s % 6 = 1 ∨ s % 6 = 2 ∨ s % 6 = 3 ∨ s % 6 = 4 ∨ s % 6 = 5 := by omega
  rcases hT with hT | hT | hT | hT | hT | hT
  · have h : (12 ≤ s ∧ 2 ≤ m ∧ m + 19 ≤ 2 * s) ∨
        (12 ≤ s ∧ 19 ≤ m ∧ m ≤ 2 * s + 1) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_12_5_h2b_3_0_ok.best xmid_12_5_h2b_3_0_num (t := (s - 12) / 3)
        (by change s = 3 * ((s - 12) / 3) + 12; omega) (by change 0 ≤ (s - 12) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-20) ∧ ((2 : ℤ) + (-20) + (m : ℤ)) % 2 = 1; omega)
    · exact xst_12_5_6_0_ok.best xst_12_5_6_0_num (t := (s - 12) / 6)
        (by change s = 6 * ((s - 12) / 6) + 12; omega) (by change 0 ≤ (s - 12) / 6; omega)
        (by change (19 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 19 + 2 * s + (-17) ∧ ((19 : ℤ) + (-17) + (m : ℤ)) % 2 = 1; omega)
  · have h : (13 ≤ s ∧ 16 ≤ m ∧ m ≤ 2 * s + 1) ∨
        (13 ≤ s ∧ 2 ≤ m ∧ m + 19 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmerge_12_5_6_1_ok.best xmerge_12_5_6_1_num (t := (s - 13) / 6)
        (by change s = 6 * ((s - 13) / 6) + 13; omega) (by change 0 ≤ (s - 13) / 6; omega)
        (by change (16 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 16 + 2 * s + (-14) ∧ ((16 : ℤ) + (-14) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_12_5_h2b_6_1_ok.best xmid_12_5_h2b_6_1_num (t := (s - 13) / 6)
        (by change s = 6 * ((s - 13) / 6) + 13; omega) (by change 0 ≤ (s - 13) / 6; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-20) ∧ ((2 : ℤ) + (-20) + (m : ℤ)) % 2 = 1; omega)
  · have h : (8 ≤ s ∧ 17 ≤ m ∧ m ≤ 2 * s + 1) ∨
        (14 ≤ s ∧ 2 ≤ m ∧ m + 19 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmerge_12_5_6_2_ok.best xmerge_12_5_6_2_num (t := (s - 8) / 6)
        (by change s = 6 * ((s - 8) / 6) + 8; omega) (by change 0 ≤ (s - 8) / 6; omega)
        (by change (17 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 17 + 2 * s + (-15) ∧ ((17 : ℤ) + (-15) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_12_5_h2b_6_2_ok.best xmid_12_5_h2b_6_2_num (t := (s - 14) / 6)
        (by change s = 6 * ((s - 14) / 6) + 14; omega) (by change 0 ≤ (s - 14) / 6; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-20) ∧ ((2 : ℤ) + (-20) + (m : ℤ)) % 2 = 1; omega)
  · have h : (12 ≤ s ∧ 2 ≤ m ∧ m + 19 ≤ 2 * s) ∨
        (9 ≤ s ∧ 18 ≤ m ∧ m ≤ 2 * s + 1) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_12_5_h2b_3_0_ok.best xmid_12_5_h2b_3_0_num (t := (s - 12) / 3)
        (by change s = 3 * ((s - 12) / 3) + 12; omega) (by change 0 ≤ (s - 12) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-20) ∧ ((2 : ℤ) + (-20) + (m : ℤ)) % 2 = 1; omega)
    · exact xmerge_12_5_6_3_ok.best xmerge_12_5_6_3_num (t := (s - 9) / 6)
        (by change s = 6 * ((s - 9) / 6) + 9; omega) (by change 0 ≤ (s - 9) / 6; omega)
        (by change (18 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 18 + 2 * s + (-16) ∧ ((18 : ℤ) + (-16) + (m : ℤ)) % 2 = 1; omega)
  · have h : (16 ≤ s ∧ 2 ≤ m ∧ m + 19 ≤ 2 * s) ∨
        (10 ≤ s ∧ 21 ≤ m ∧ m ≤ 2 * s + 1) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_12_5_h2b_6_4_ok.best xmid_12_5_h2b_6_4_num (t := (s - 16) / 6)
        (by change s = 6 * ((s - 16) / 6) + 16; omega) (by change 0 ≤ (s - 16) / 6; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-20) ∧ ((2 : ℤ) + (-20) + (m : ℤ)) % 2 = 1; omega)
    · exact xmerge_12_5_6_4_ok.best xmerge_12_5_6_4_num (t := (s - 10) / 6)
        (by change s = 6 * ((s - 10) / 6) + 10; omega) (by change 0 ≤ (s - 10) / 6; omega)
        (by change (21 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 21 + 2 * s + (-19) ∧ ((21 : ℤ) + (-19) + (m : ℤ)) % 2 = 1; omega)
  · have h : (11 ≤ s ∧ 17 ≤ m ∧ m ≤ 2 * s + 1) ∨
        (11 ≤ s ∧ 2 ≤ m ∧ m + 19 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmerge_12_5_6_5_ok.best xmerge_12_5_6_5_num (t := (s - 11) / 6)
        (by change s = 6 * ((s - 11) / 6) + 11; omega) (by change 0 ≤ (s - 11) / 6; omega)
        (by change (17 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 17 + 2 * s + (-15) ∧ ((17 : ℤ) + (-15) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_12_5_h2b_6_5_ok.best xmid_12_5_h2b_6_5_num (t := (s - 11) / 6)
        (by change s = 6 * ((s - 11) / 6) + 11; omega) (by change 0 ≤ (s - 11) / 6; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-20) ∧ ((2 : ℤ) + (-20) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
