import conjectures.heawood_empire.T_hi_2_1_1_0
import conjectures.heawood_empire.T_lo_2_1_1_0
import conjectures.heawood_empire.T_mid_2_1_h8c_1_0

/-! Ordinary surfaces, `n = 12 s + 2`, `1` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_2_1 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 2 = 12 * s + 2) :
    Best2 m (12 * s + 2) := by
  obtain ⟨j, he⟩ := he
  have h : (7 ≤ s ∧ 13 ≤ m ∧ m ≤ 2 * s) ∨
      (10 ≤ s ∧ 2 ≤ m ∧ m + 18 ≤ 2 * s) ∨
      (8 ≤ s ∧ 8 ≤ m ∧ m + 8 ≤ 2 * s) := by omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact xhi_2_1_1_0_ok.best xhi_2_1_1_0_num (t := (s - 7) / 1)
      (by change s = 1 * ((s - 7) / 1) + 7; omega) (by change 0 ≤ (s - 7) / 1; omega)
      (by change (13 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 13 + 2 * s + (-12) ∧ ((13 : ℤ) + (-12) + (m : ℤ)) % 2 = 1; omega)
  · exact xlo_2_1_1_0_ok.best xlo_2_1_1_0_num (t := (s - 10) / 1)
      (by change s = 1 * ((s - 10) / 1) + 10; omega) (by change 0 ≤ (s - 10) / 1; omega)
      (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-19) ∧ ((2 : ℤ) + (-19) + (m : ℤ)) % 2 = 1; omega)
  · exact xmid_2_1_h8c_1_0_ok.best xmid_2_1_h8c_1_0_num (t := (s - 8) / 1)
      (by change s = 1 * ((s - 8) / 1) + 8; omega) (by change 0 ≤ (s - 8) / 1; omega)
      (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-15) ∧ ((8 : ℤ) + (-15) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
