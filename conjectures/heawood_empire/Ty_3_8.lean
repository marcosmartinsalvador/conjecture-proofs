import conjectures.heawood_empire.T_hi_3_8_3_0
import conjectures.heawood_empire.T_hi_3_8_3_1
import conjectures.heawood_empire.T_hi_3_8_3_2
import conjectures.heawood_empire.T_mid_3_8_h2b_3_0
import conjectures.heawood_empire.T_mid_3_8_h2b_3_1
import conjectures.heawood_empire.T_mid_3_8_h2b_3_2
import conjectures.heawood_empire.T_mid_3_8_h8_1_0
import conjectures.heawood_empire.T_mid_3_8_h8b_3_0
import conjectures.heawood_empire.T_mid_3_8_h8b_3_2

/-! Ordinary surfaces, `n = 12 s + 3`, `8` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_3_8 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 9 = 12 * s + 3) :
    Best2 m (12 * s + 3) := by
  obtain ⟨j, he⟩ := he
  have hT : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hT with hT | hT | hT
  · have h : (9 ≤ s ∧ 17 ≤ m ∧ m + 1 ≤ 2 * s) ∨
        (12 ≤ s ∧ 2 ≤ m ∧ m + 21 ≤ 2 * s) ∨
        (12 ≤ s ∧ 8 ≤ m ∧ m + 13 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xhi_3_8_3_0_ok.best xhi_3_8_3_0_num (t := (s - 9) / 3)
        (by change s = 3 * ((s - 9) / 3) + 9; omega) (by change 0 ≤ (s - 9) / 3; omega)
        (by change (17 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 17 + 2 * s + (-17) ∧ ((17 : ℤ) + (-17) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_3_8_h2b_3_0_ok.best xmid_3_8_h2b_3_0_num (t := (s - 12) / 3)
        (by change s = 3 * ((s - 12) / 3) + 12; omega) (by change 0 ≤ (s - 12) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-22) ∧ ((2 : ℤ) + (-22) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_3_8_h8b_3_0_ok.best xmid_3_8_h8b_3_0_num (t := (s - 12) / 3)
        (by change s = 3 * ((s - 12) / 3) + 12; omega) (by change 0 ≤ (s - 12) / 3; omega)
        (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-20) ∧ ((8 : ℤ) + (-20) + (m : ℤ)) % 2 = 1; omega)
  · have h : (13 ≤ s ∧ 8 ≤ m ∧ m + 17 ≤ 2 * s) ∨
        (10 ≤ s ∧ 15 ≤ m ∧ m + 1 ≤ 2 * s) ∨
        (13 ≤ s ∧ 2 ≤ m ∧ m + 21 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_3_8_h8_1_0_ok.best xmid_3_8_h8_1_0_num (t := (s - 13) / 1)
        (by change s = 1 * ((s - 13) / 1) + 13; omega) (by change 0 ≤ (s - 13) / 1; omega)
        (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-24) ∧ ((8 : ℤ) + (-24) + (m : ℤ)) % 2 = 1; omega)
    · exact xhi_3_8_3_1_ok.best xhi_3_8_3_1_num (t := (s - 10) / 3)
        (by change s = 3 * ((s - 10) / 3) + 10; omega) (by change 0 ≤ (s - 10) / 3; omega)
        (by change (15 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 15 + 2 * s + (-15) ∧ ((15 : ℤ) + (-15) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_3_8_h2b_3_1_ok.best xmid_3_8_h2b_3_1_num (t := (s - 13) / 3)
        (by change s = 3 * ((s - 13) / 3) + 13; omega) (by change 0 ≤ (s - 13) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-22) ∧ ((2 : ℤ) + (-22) + (m : ℤ)) % 2 = 1; omega)
  · have h : (8 ≤ s ∧ 15 ≤ m ∧ m + 1 ≤ 2 * s) ∨
        (14 ≤ s ∧ 2 ≤ m ∧ m + 21 ≤ 2 * s) ∨
        (11 ≤ s ∧ 8 ≤ m ∧ m + 13 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xhi_3_8_3_2_ok.best xhi_3_8_3_2_num (t := (s - 8) / 3)
        (by change s = 3 * ((s - 8) / 3) + 8; omega) (by change 0 ≤ (s - 8) / 3; omega)
        (by change (15 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 15 + 2 * s + (-15) ∧ ((15 : ℤ) + (-15) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_3_8_h2b_3_2_ok.best xmid_3_8_h2b_3_2_num (t := (s - 14) / 3)
        (by change s = 3 * ((s - 14) / 3) + 14; omega) (by change 0 ≤ (s - 14) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-22) ∧ ((2 : ℤ) + (-22) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_3_8_h8b_3_2_ok.best xmid_3_8_h8b_3_2_num (t := (s - 11) / 3)
        (by change s = 3 * ((s - 11) / 3) + 11; omega) (by change 0 ≤ (s - 11) / 3; omega)
        (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-20) ∧ ((8 : ℤ) + (-20) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
