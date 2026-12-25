import conjectures.heawood_empire.T_merge_8_1_1_0
import conjectures.heawood_empire.T_mid_8_7_h2b_1_0
import conjectures.heawood_empire.T_mid_8_7_h8b_1_0

/-! Ordinary surfaces, `n = 12 s + 8`, `7` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_8_7 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 8 = 12 * s + 8) :
    Best2 m (12 * s + 8) := by
  obtain ⟨j, he⟩ := he
  have h : (10 ≤ s ∧ 8 ≤ m ∧ m + 12 ≤ 2 * s) ∨
      (6 ≤ s ∧ 13 ≤ m + 1 ∧ m ≤ 2 * s) ∨
      (11 ≤ s ∧ 2 ≤ m ∧ m + 20 ≤ 2 * s) := by omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact xmid_8_7_h8b_1_0_ok.best xmid_8_7_h8b_1_0_num (t := (s - 10) / 1)
      (by change s = 1 * ((s - 10) / 1) + 10; omega) (by change 0 ≤ (s - 10) / 1; omega)
      (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-19) ∧ ((8 : ℤ) + (-19) + (m : ℤ)) % 2 = 1; omega)
  · exact xmerge_8_1_1_0_ok.bestM xmerge_8_1_1_0_mg xmerge_8_1_1_0_mnum (t := (s - 6) / 1)
      (by change s = 1 * ((s - 6) / 1) + 6; omega) (by change 0 ≤ (s - 6) / 1; omega) (by omega)
      (by change (13 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 13 + 2 * s + (-11) ∧ ((13 : ℤ) + (-11) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
  · exact xmid_8_7_h2b_1_0_ok.best xmid_8_7_h2b_1_0_num (t := (s - 11) / 1)
      (by change s = 1 * ((s - 11) / 1) + 11; omega) (by change 0 ≤ (s - 11) / 1; omega)
      (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-21) ∧ ((2 : ℤ) + (-21) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
