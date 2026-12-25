import conjectures.heawood_empire.T_hi_6_11w_3_2
import conjectures.heawood_empire.T_hi_6_5_3_0
import conjectures.heawood_empire.T_hi_6_5_3_1
import conjectures.heawood_empire.T_mid_6_5_h2b_3_0
import conjectures.heawood_empire.T_mid_6_5_h2b_3_1
import conjectures.heawood_empire.T_mid_6_5_h2b_3_2

/-! Ordinary surfaces, `n = 12 s + 6`, `5` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_6_5 {m s : ℕ} (hs : 20 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 6 = 12 * s + 6) :
    Best2 m (12 * s + 6) := by
  obtain ⟨j, he⟩ := he
  have hT : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hT with hT | hT | hT
  · have h : (12 ≤ s ∧ 19 ≤ m ∧ m ≤ 2 * s) ∨
        (12 ≤ s ∧ 2 ≤ m ∧ m + 20 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xhi_6_5_3_0_ok.best xhi_6_5_3_0_num (t := (s - 12) / 3)
        (by change s = 3 * ((s - 12) / 3) + 12; omega) (by change 0 ≤ (s - 12) / 3; omega)
        (by change (19 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 19 + 2 * s + (-18) ∧ ((19 : ℤ) + (-18) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_6_5_h2b_3_0_ok.best xmid_6_5_h2b_3_0_num (t := (s - 12) / 3)
        (by change s = 3 * ((s - 12) / 3) + 12; omega) (by change 0 ≤ (s - 12) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-21) ∧ ((2 : ℤ) + (-21) + (m : ℤ)) % 2 = 1; omega)
  · have h : (10 ≤ s ∧ 19 ≤ m ∧ m ≤ 2 * s) ∨
        (13 ≤ s ∧ 2 ≤ m ∧ m + 20 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xhi_6_5_3_1_ok.best xhi_6_5_3_1_num (t := (s - 10) / 3)
        (by change s = 3 * ((s - 10) / 3) + 10; omega) (by change 0 ≤ (s - 10) / 3; omega)
        (by change (19 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 19 + 2 * s + (-18) ∧ ((19 : ℤ) + (-18) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_6_5_h2b_3_1_ok.best xmid_6_5_h2b_3_1_num (t := (s - 13) / 3)
        (by change s = 3 * ((s - 13) / 3) + 13; omega) (by change 0 ≤ (s - 13) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-21) ∧ ((2 : ℤ) + (-21) + (m : ℤ)) % 2 = 1; omega)
  · have h : (8 ≤ s ∧ 16 ≤ m ∧ m ≤ 2 * s) ∨
        (11 ≤ s ∧ 2 ≤ m ∧ m + 20 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xhi_6_11w_3_2_ok.best xhi_6_11w_3_2_num (t := (s - 8) / 3)
        (by change s = 3 * ((s - 8) / 3) + 8; omega) (by change 0 ≤ (s - 8) / 3; omega)
        (by change (16 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 16 + 2 * s + (-15) ∧ ((16 : ℤ) + (-15) + (m : ℤ)) % 2 = 1; omega)
    · exact xmid_6_5_h2b_3_2_ok.best xmid_6_5_h2b_3_2_num (t := (s - 11) / 3)
        (by change s = 3 * ((s - 11) / 3) + 11; omega) (by change 0 ≤ (s - 11) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-21) ∧ ((2 : ℤ) + (-21) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
