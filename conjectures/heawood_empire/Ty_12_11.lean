import conjectures.heawood_empire.T_merge_12_5_6_0
import conjectures.heawood_empire.T_merge_12_5_6_1
import conjectures.heawood_empire.T_merge_12_5_6_2
import conjectures.heawood_empire.T_merge_12_5_6_3
import conjectures.heawood_empire.T_merge_12_5_6_4
import conjectures.heawood_empire.T_merge_12_5_6_5
import conjectures.heawood_empire.T_mid_12_11_h2_3_0
import conjectures.heawood_empire.T_mid_12_11_h2_3_1
import conjectures.heawood_empire.T_mid_12_11_h2_6_2
import conjectures.heawood_empire.T_mid_12_11_h2_6_5

/-! Ordinary surfaces, `n = 12 s + 12`, `11` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_12_11 {m s : ℕ} (hs : 19 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 12 = 12 * s + 12) :
    Best2 m (12 * s + 12) := by
  obtain ⟨j, he⟩ := he
  have hT : s % 6 = 0 ∨ s % 6 = 1 ∨ s % 6 = 2 ∨ s % 6 = 3 ∨ s % 6 = 4 ∨ s % 6 = 5 := by omega
  rcases hT with hT | hT | hT | hT | hT | hT
  · have h : (15 ≤ s ∧ 2 ≤ m ∧ m + 24 ≤ 2 * s) ∨
        (12 ≤ s ∧ 21 ≤ m + 1 ∧ m ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_12_11_h2_3_0_ok.best xmid_12_11_h2_3_0_num (t := (s - 15) / 3)
        (by change s = 3 * ((s - 15) / 3) + 15; omega) (by change 0 ≤ (s - 15) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-25) ∧ ((2 : ℤ) + (-25) + (m : ℤ)) % 2 = 1; omega)
    · exact xmerge_12_5_6_0_ok.bestM xmerge_12_5_6_0_mg xmerge_12_5_6_0_mnum (t := (s - 12) / 6)
        (by change s = 6 * ((s - 12) / 6) + 12; omega) (by change 0 ≤ (s - 12) / 6; omega) (by omega)
        (by change (21 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 21 + 2 * s + (-19) ∧ ((21 : ℤ) + (-19) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
  · have h : (13 ≤ s ∧ 16 ≤ m + 1 ∧ m ≤ 2 * s) ∨
        (13 ≤ s ∧ 2 ≤ m ∧ m + 24 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmerge_12_5_6_1_ok.bestM xmerge_12_5_6_1_mg xmerge_12_5_6_1_mnum (t := (s - 13) / 6)
        (by change s = 6 * ((s - 13) / 6) + 13; omega) (by change 0 ≤ (s - 13) / 6; omega) (by omega)
        (by change (16 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 16 + 2 * s + (-14) ∧ ((16 : ℤ) + (-14) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
    · exact xmid_12_11_h2_3_1_ok.best xmid_12_11_h2_3_1_num (t := (s - 13) / 3)
        (by change s = 3 * ((s - 13) / 3) + 13; omega) (by change 0 ≤ (s - 13) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-25) ∧ ((2 : ℤ) + (-25) + (m : ℤ)) % 2 = 1; omega)
  · have h : (8 ≤ s ∧ 17 ≤ m + 1 ∧ m ≤ 2 * s) ∨
        (14 ≤ s ∧ 2 ≤ m ∧ m + 24 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmerge_12_5_6_2_ok.bestM xmerge_12_5_6_2_mg xmerge_12_5_6_2_mnum (t := (s - 8) / 6)
        (by change s = 6 * ((s - 8) / 6) + 8; omega) (by change 0 ≤ (s - 8) / 6; omega) (by omega)
        (by change (17 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 17 + 2 * s + (-15) ∧ ((17 : ℤ) + (-15) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
    · exact xmid_12_11_h2_6_2_ok.best xmid_12_11_h2_6_2_num (t := (s - 14) / 6)
        (by change s = 6 * ((s - 14) / 6) + 14; omega) (by change 0 ≤ (s - 14) / 6; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-25) ∧ ((2 : ℤ) + (-25) + (m : ℤ)) % 2 = 1; omega)
  · have h : (9 ≤ s ∧ 18 ≤ m + 1 ∧ m ≤ 2 * s) ∨
        (15 ≤ s ∧ 2 ≤ m ∧ m + 24 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmerge_12_5_6_3_ok.bestM xmerge_12_5_6_3_mg xmerge_12_5_6_3_mnum (t := (s - 9) / 6)
        (by change s = 6 * ((s - 9) / 6) + 9; omega) (by change 0 ≤ (s - 9) / 6; omega) (by omega)
        (by change (18 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 18 + 2 * s + (-16) ∧ ((18 : ℤ) + (-16) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
    · exact xmid_12_11_h2_3_0_ok.best xmid_12_11_h2_3_0_num (t := (s - 15) / 3)
        (by change s = 3 * ((s - 15) / 3) + 15; omega) (by change 0 ≤ (s - 15) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-25) ∧ ((2 : ℤ) + (-25) + (m : ℤ)) % 2 = 1; omega)
  · have h : (13 ≤ s ∧ 2 ≤ m ∧ m + 24 ≤ 2 * s) ∨
        (10 ≤ s ∧ 21 ≤ m + 1 ∧ m ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_12_11_h2_3_1_ok.best xmid_12_11_h2_3_1_num (t := (s - 13) / 3)
        (by change s = 3 * ((s - 13) / 3) + 13; omega) (by change 0 ≤ (s - 13) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-25) ∧ ((2 : ℤ) + (-25) + (m : ℤ)) % 2 = 1; omega)
    · exact xmerge_12_5_6_4_ok.bestM xmerge_12_5_6_4_mg xmerge_12_5_6_4_mnum (t := (s - 10) / 6)
        (by change s = 6 * ((s - 10) / 6) + 10; omega) (by change 0 ≤ (s - 10) / 6; omega) (by omega)
        (by change (21 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 21 + 2 * s + (-19) ∧ ((21 : ℤ) + (-19) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
  · have h : (11 ≤ s ∧ 17 ≤ m + 1 ∧ m ≤ 2 * s) ∨
        (17 ≤ s ∧ 2 ≤ m ∧ m + 24 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmerge_12_5_6_5_ok.bestM xmerge_12_5_6_5_mg xmerge_12_5_6_5_mnum (t := (s - 11) / 6)
        (by change s = 6 * ((s - 11) / 6) + 11; omega) (by change 0 ≤ (s - 11) / 6; omega) (by omega)
        (by change (17 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 17 + 2 * s + (-15) ∧ ((17 : ℤ) + (-15) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
    · exact xmid_12_11_h2_6_5_ok.best xmid_12_11_h2_6_5_num (t := (s - 17) / 6)
        (by change s = 6 * ((s - 17) / 6) + 17; omega) (by change 0 ≤ (s - 17) / 6; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-25) ∧ ((2 : ℤ) + (-25) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
