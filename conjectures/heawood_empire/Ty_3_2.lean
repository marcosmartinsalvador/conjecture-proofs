import conjectures.heawood_empire.T_hi_3_2_3_0
import conjectures.heawood_empire.T_hi_3_2_3_1
import conjectures.heawood_empire.T_hi_3_2_3_2
import conjectures.heawood_empire.T_lo_3_2_1_0
import conjectures.heawood_empire.T_mid_3_2_h8c_1_0

/-! Ordinary surfaces, `n = 12 s + 3`, `2` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_3_2 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 3 = 12 * s + 3) :
    Best2 m (12 * s + 3) := by
  obtain ⟨j, he⟩ := he
  have hT : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hT with hT | hT | hT
  · have h : (8 ≤ s ∧ 8 ≤ m ∧ m + 8 ≤ 2 * s) ∨
        (10 ≤ s ∧ 2 ≤ m ∧ m + 18 ≤ 2 * s) ∨
        (9 ≤ s ∧ 15 ≤ m ∧ m ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xmid_3_2_h8c_1_0_ok.best xmid_3_2_h8c_1_0_num (t := (s - 8) / 1)
        (by change s = 1 * ((s - 8) / 1) + 8; omega) (by change 0 ≤ (s - 8) / 1; omega)
        (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-15) ∧ ((8 : ℤ) + (-15) + (m : ℤ)) % 2 = 1; omega)
    · exact xlo_3_2_1_0_ok.best xlo_3_2_1_0_num (t := (s - 10) / 1)
        (by change s = 1 * ((s - 10) / 1) + 10; omega) (by change 0 ≤ (s - 10) / 1; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-19) ∧ ((2 : ℤ) + (-19) + (m : ℤ)) % 2 = 1; omega)
    · exact xhi_3_2_3_0_ok.best xhi_3_2_3_0_num (t := (s - 9) / 3)
        (by change s = 3 * ((s - 9) / 3) + 9; omega) (by change 0 ≤ (s - 9) / 3; omega)
        (by change (15 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 15 + 2 * s + (-14) ∧ ((15 : ℤ) + (-14) + (m : ℤ)) % 2 = 1; omega)
  · have h : (10 ≤ s ∧ 2 ≤ m ∧ m + 18 ≤ 2 * s) ∨
        (7 ≤ s ∧ 13 ≤ m ∧ m ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xlo_3_2_1_0_ok.best xlo_3_2_1_0_num (t := (s - 10) / 1)
        (by change s = 1 * ((s - 10) / 1) + 10; omega) (by change 0 ≤ (s - 10) / 1; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-19) ∧ ((2 : ℤ) + (-19) + (m : ℤ)) % 2 = 1; omega)
    · exact xhi_3_2_3_1_ok.best xhi_3_2_3_1_num (t := (s - 7) / 3)
        (by change s = 3 * ((s - 7) / 3) + 7; omega) (by change 0 ≤ (s - 7) / 3; omega)
        (by change (13 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 13 + 2 * s + (-12) ∧ ((13 : ℤ) + (-12) + (m : ℤ)) % 2 = 1; omega)
  · have h : (10 ≤ s ∧ 2 ≤ m ∧ m + 18 ≤ 2 * s) ∨
        (8 ≤ s ∧ 12 ≤ m ∧ m ≤ 2 * s) := by omega
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact xlo_3_2_1_0_ok.best xlo_3_2_1_0_num (t := (s - 10) / 1)
        (by change s = 1 * ((s - 10) / 1) + 10; omega) (by change 0 ≤ (s - 10) / 1; omega)
        (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-19) ∧ ((2 : ℤ) + (-19) + (m : ℤ)) % 2 = 1; omega)
    · exact xhi_3_2_3_2_ok.best xhi_3_2_3_2_num (t := (s - 8) / 3)
        (by change s = 3 * ((s - 8) / 3) + 8; omega) (by change 0 ≤ (s - 8) / 3; omega)
        (by change (12 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 12 + 2 * s + (-11) ∧ ((12 : ℤ) + (-11) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
