import conjectures.heawood_empire.T_hi_6_11_6_1
import conjectures.heawood_empire.T_hi_6_11w_3_2
import conjectures.heawood_empire.T_hi_6_11w_6_3
import conjectures.heawood_empire.T_hi_6_11z_6_0
import conjectures.heawood_empire.T_hi_6_11z_6_4
import conjectures.heawood_empire.T_mid_6_11_h2_3_0
import conjectures.heawood_empire.T_mid_6_11_h2_3_1
import conjectures.heawood_empire.T_mid_6_11_h2_3_2

/-! Ordinary surfaces, `n = 12 s + 6`, `11` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_6_11 {m s : ℕ} (hs : 20 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 12 = 12 * s + 6)
    (hx0 : ¬ (s = 21 ∧ m = 19))
    (hx1 : ¬ (s = 22 ∧ m = 21)) :
    Best2 m (12 * s + 6) := by
  obtain ⟨j, he⟩ := he
  have hT : s % 6 = 0 ∨ s % 6 = 1 ∨ s % 6 = 2 ∨ s % 6 = 3 ∨ s % 6 = 4 ∨ s % 6 = 5 := by omega
  rcases hT with hT | hT | hT | hT | hT | hT
  · have h : (15 ≤ s ∧ 2 ≤ m ∧ m + 25 ≤ 2 * s) ∨
        (12 ≤ s ∧ 23 ≤ m + 1 ∧ m + 1 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_6_11_h2_3_0_ok.best xmid_6_11_h2_3_0_num (t := (s - 15) / 3)
        (by change s = 3 * ((s - 15) / 3) + 15; omega) (by change 0 ≤ (s - 15) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-26) ∧ ((2 : ℤ) + (-26) + (m : ℤ)) % 2 = 1; omega)
    · exact xhi_6_11z_6_0_ok.bestM xhi_6_11z_6_0_mg xhi_6_11z_6_0_mnum (t := (s - 12) / 6)
        (by change s = 6 * ((s - 12) / 6) + 12; omega) (by change 0 ≤ (s - 12) / 6; omega) (by omega)
        (by change (23 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 23 + 2 * s + (-22) ∧ ((23 : ℤ) + (-22) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
  · have h : (16 ≤ s ∧ 2 ≤ m ∧ m + 25 ≤ 2 * s) ∨
        (13 ≤ s ∧ 24 ≤ m + 1 ∧ m + 1 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_6_11_h2_3_1_ok.best xmid_6_11_h2_3_1_num (t := (s - 16) / 3)
        (by change s = 3 * ((s - 16) / 3) + 16; omega) (by change 0 ≤ (s - 16) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-26) ∧ ((2 : ℤ) + (-26) + (m : ℤ)) % 2 = 1; omega)
    · exact xhi_6_11_6_1_ok.bestM xhi_6_11_6_1_mg xhi_6_11_6_1_mnum (t := (s - 13) / 6)
        (by change s = 6 * ((s - 13) / 6) + 13; omega) (by change 0 ≤ (s - 13) / 6; omega) (by omega)
        (by change (24 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 24 + 2 * s + (-23) ∧ ((24 : ℤ) + (-23) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
  · have h : (8 ≤ s ∧ 16 ≤ m + 1 ∧ m + 1 ≤ 2 * s) ∨
        (14 ≤ s ∧ 2 ≤ m ∧ m + 25 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xhi_6_11w_3_2_ok.bestM xhi_6_11w_3_2_mg xhi_6_11w_3_2_mnum (t := (s - 8) / 3)
        (by change s = 3 * ((s - 8) / 3) + 8; omega) (by change 0 ≤ (s - 8) / 3; omega) (by omega)
        (by change (16 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 16 + 2 * s + (-15) ∧ ((16 : ℤ) + (-15) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
    · exact xmid_6_11_h2_3_2_ok.best xmid_6_11_h2_3_2_num (t := (s - 14) / 3)
        (by change s = 3 * ((s - 14) / 3) + 14; omega) (by change 0 ≤ (s - 14) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-26) ∧ ((2 : ℤ) + (-26) + (m : ℤ)) % 2 = 1; omega)
  · have h : (15 ≤ s ∧ 2 ≤ m ∧ m + 25 ≤ 2 * s) ∨
        (15 ≤ s ∧ 21 ≤ m + 1 ∧ m + 1 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_6_11_h2_3_0_ok.best xmid_6_11_h2_3_0_num (t := (s - 15) / 3)
        (by change s = 3 * ((s - 15) / 3) + 15; omega) (by change 0 ≤ (s - 15) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-26) ∧ ((2 : ℤ) + (-26) + (m : ℤ)) % 2 = 1; omega)
    · exact xhi_6_11w_6_3_ok.bestM xhi_6_11w_6_3_mg xhi_6_11w_6_3_mnum (t := (s - 15) / 6)
        (by change s = 6 * ((s - 15) / 6) + 15; omega) (by change 0 ≤ (s - 15) / 6; omega) (by omega)
        (by change (21 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 21 + 2 * s + (-20) ∧ ((21 : ℤ) + (-20) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
  · have h : (16 ≤ s ∧ 2 ≤ m ∧ m + 25 ≤ 2 * s) ∨
        (16 ≤ s ∧ 23 ≤ m + 1 ∧ m + 1 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_6_11_h2_3_1_ok.best xmid_6_11_h2_3_1_num (t := (s - 16) / 3)
        (by change s = 3 * ((s - 16) / 3) + 16; omega) (by change 0 ≤ (s - 16) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-26) ∧ ((2 : ℤ) + (-26) + (m : ℤ)) % 2 = 1; omega)
    · exact xhi_6_11z_6_4_ok.bestM xhi_6_11z_6_4_mg xhi_6_11z_6_4_mnum (t := (s - 16) / 6)
        (by change s = 6 * ((s - 16) / 6) + 16; omega) (by change 0 ≤ (s - 16) / 6; omega) (by omega)
        (by change (23 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 23 + 2 * s + (-22) ∧ ((23 : ℤ) + (-22) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
  · have h : (8 ≤ s ∧ 16 ≤ m + 1 ∧ m + 1 ≤ 2 * s) ∨
        (14 ≤ s ∧ 2 ≤ m ∧ m + 25 ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xhi_6_11w_3_2_ok.bestM xhi_6_11w_3_2_mg xhi_6_11w_3_2_mnum (t := (s - 8) / 3)
        (by change s = 3 * ((s - 8) / 3) + 8; omega) (by change 0 ≤ (s - 8) / 3; omega) (by omega)
        (by change (16 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 16 + 2 * s + (-15) ∧ ((16 : ℤ) + (-15) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
    · exact xmid_6_11_h2_3_2_ok.best xmid_6_11_h2_3_2_num (t := (s - 14) / 3)
        (by change s = 3 * ((s - 14) / 3) + 14; omega) (by change 0 ≤ (s - 14) / 3; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-26) ∧ ((2 : ℤ) + (-26) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
