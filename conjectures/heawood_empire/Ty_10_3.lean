import conjectures.heawood_empire.T_hi_10_3_1_0
import conjectures.heawood_empire.T_lo_10_3_1_0
import conjectures.heawood_empire.T_mid_10_3_h8c_1_0

/-! Ordinary surfaces, `n = 12 s + 10`, `3` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_10_3 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 4 = 12 * s + 10) :
    Best2 m (12 * s + 10) := by
  obtain ⟨j, he⟩ := he
  have h : (8 ≤ s ∧ 16 ≤ m ∧ m ≤ 2 * s + 1) ∨
      (10 ≤ s ∧ 2 ≤ m ∧ m + 17 ≤ 2 * s) ∨
      (8 ≤ s ∧ 8 ≤ m ∧ m + 7 ≤ 2 * s) := by omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact xhi_10_3_1_0_ok.best xhi_10_3_1_0_num (t := (s - 8) / 1)
      (by change s = 1 * ((s - 8) / 1) + 8; omega) (by change 0 ≤ (s - 8) / 1; omega)
      (by change (16 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 16 + 2 * s + (-14) ∧ ((16 : ℤ) + (-14) + (m : ℤ)) % 2 = 1; omega)
  · exact xlo_10_3_1_0_ok.best xlo_10_3_1_0_num (t := (s - 10) / 1)
      (by change s = 1 * ((s - 10) / 1) + 10; omega) (by change 0 ≤ (s - 10) / 1; omega)
      (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-18) ∧ ((2 : ℤ) + (-18) + (m : ℤ)) % 2 = 1; omega)
  · exact xmid_10_3_h8c_1_0_ok.best xmid_10_3_h8c_1_0_num (t := (s - 8) / 1)
      (by change s = 1 * ((s - 8) / 1) + 8; omega) (by change 0 ≤ (s - 8) / 1; omega)
      (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-14) ∧ ((8 : ℤ) + (-14) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
