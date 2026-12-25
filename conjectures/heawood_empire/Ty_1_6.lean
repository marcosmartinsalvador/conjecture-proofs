import conjectures.heawood_empire.T_hi_1_6_1_0
import conjectures.heawood_empire.T_lo_1_6_1_0
import conjectures.heawood_empire.T_mid_1_6_h8c_1_0

/-! Ordinary surfaces, `n = 12 s + 1`, `6` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_1_6 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 7 = 12 * s + 1) :
    Best2 m (12 * s + 1) := by
  obtain ⟨j, he⟩ := he
  have h : (7 ≤ s ∧ 13 ≤ m ∧ m + 1 ≤ 2 * s) ∨
      (11 ≤ s ∧ 2 ≤ m ∧ m + 19 ≤ 2 * s) ∨
      (9 ≤ s ∧ 8 ≤ m ∧ m + 9 ≤ 2 * s) := by omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact xhi_1_6_1_0_ok.best xhi_1_6_1_0_num (t := (s - 7) / 1)
      (by change s = 1 * ((s - 7) / 1) + 7; omega) (by change 0 ≤ (s - 7) / 1; omega)
      (by change (13 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 13 + 2 * s + (-13) ∧ ((13 : ℤ) + (-13) + (m : ℤ)) % 2 = 1; omega)
  · exact xlo_1_6_1_0_ok.best xlo_1_6_1_0_num (t := (s - 11) / 1)
      (by change s = 1 * ((s - 11) / 1) + 11; omega) (by change 0 ≤ (s - 11) / 1; omega)
      (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-20) ∧ ((2 : ℤ) + (-20) + (m : ℤ)) % 2 = 1; omega)
  · exact xmid_1_6_h8c_1_0_ok.best xmid_1_6_h8c_1_0_num (t := (s - 9) / 1)
      (by change s = 1 * ((s - 9) / 1) + 9; omega) (by change 0 ≤ (s - 9) / 1; omega)
      (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-16) ∧ ((8 : ℤ) + (-16) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
