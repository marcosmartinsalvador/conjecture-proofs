import conjectures.heawood_empire.T_hi_9_8_3_0
import conjectures.heawood_empire.T_hi_9_8_3_1
import conjectures.heawood_empire.T_hi_9_8_3_2
import conjectures.heawood_empire.T_mid_9_8_h2b_3_0
import conjectures.heawood_empire.T_mid_9_8_h2b_3_1
import conjectures.heawood_empire.T_mid_9_8_h2b_3_2
import conjectures.heawood_empire.T_mid_9_8_h8b_3_0
import conjectures.heawood_empire.T_mid_9_8_h8b_3_2

/-! Ordinary surfaces, `n = 12 s + 9`, `8` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_9_8 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 9 = 12 * s + 9) :
    Best2 m (12 * s + 9) := by
  obtain ⟨j, he⟩ := he
  have hT : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hT with hT | hT | hT
  · have h : (12 ≤ s ∧ 19 ≤ m ∧ m ≤ 2 * s) ∨
        (12 ≤ s ∧ 2 ≤ m ∧ m + 20 ≤ 2 * s) ∨
        (12 ≤ s ∧ 8 ≤ m ∧ m + 12 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xhi_9_8_3_0_ok.best xhi_9_8_3_0_num (t := (s - 12) / 3)
        (by change s = 3 * ((s - 12) / 3) + 12; omega) (by change 0 ≤ (s - 12) / 3; omega)
        (by change (19 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 19 + 2 * s + (-18) ∧ ((19 : ℤ) + (-18) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_9_8_h2b_3_0_ok.best xmid_9_8_h2b_3_0_num (t := (s - 12) / 3)
        (by change s = 3 * ((s - 12) / 3) + 12; omega) (by change 0 ≤ (s - 12) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-21) ∧ ((2 : ℤ) + (-21) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_9_8_h8b_3_0_ok.best xmid_9_8_h8b_3_0_num (t := (s - 12) / 3)
        (by change s = 3 * ((s - 12) / 3) + 12; omega) (by change 0 ≤ (s - 12) / 3; omega)
        (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-19) ∧ ((8 : ℤ) + (-19) + (m : ℤ)) % 2 = 1; omega)
  · have h : (7 ≤ s ∧ 13 ≤ m ∧ m ≤ 2 * s) ∨
        (13 ≤ s ∧ 2 ≤ m ∧ m + 20 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xhi_9_8_3_1_ok.best xhi_9_8_3_1_num (t := (s - 7) / 3)
        (by change s = 3 * ((s - 7) / 3) + 7; omega) (by change 0 ≤ (s - 7) / 3; omega)
        (by change (13 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 13 + 2 * s + (-12) ∧ ((13 : ℤ) + (-12) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_9_8_h2b_3_1_ok.best xmid_9_8_h2b_3_1_num (t := (s - 13) / 3)
        (by change s = 3 * ((s - 13) / 3) + 13; omega) (by change 0 ≤ (s - 13) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-21) ∧ ((2 : ℤ) + (-21) + (m : ℤ)) % 2 = 1; omega)
  · have h : (8 ≤ s ∧ 12 ≤ m ∧ m ≤ 2 * s) ∨
        (11 ≤ s ∧ 2 ≤ m ∧ m + 20 ≤ 2 * s) ∨
        (11 ≤ s ∧ 8 ≤ m ∧ m + 12 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xhi_9_8_3_2_ok.best xhi_9_8_3_2_num (t := (s - 8) / 3)
        (by change s = 3 * ((s - 8) / 3) + 8; omega) (by change 0 ≤ (s - 8) / 3; omega)
        (by change (12 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 12 + 2 * s + (-11) ∧ ((12 : ℤ) + (-11) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_9_8_h2b_3_2_ok.best xmid_9_8_h2b_3_2_num (t := (s - 11) / 3)
        (by change s = 3 * ((s - 11) / 3) + 11; omega) (by change 0 ≤ (s - 11) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-21) ∧ ((2 : ℤ) + (-21) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_9_8_h8b_3_2_ok.best xmid_9_8_h8b_3_2_num (t := (s - 11) / 3)
        (by change s = 3 * ((s - 11) / 3) + 11; omega) (by change 0 ≤ (s - 11) / 3; omega)
        (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-19) ∧ ((8 : ℤ) + (-19) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
