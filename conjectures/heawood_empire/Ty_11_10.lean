import conjectures.heawood_empire.T_merge_11_4_1_0
import conjectures.heawood_empire.T_mid_11_10_h2b_1_0
import conjectures.heawood_empire.T_mid_11_10_h8b_1_0

/-! Ordinary surfaces, `n = 12 s + 11`, `10` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_11_10 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 11 = 12 * s + 11) :
    Best2 m (12 * s + 11) := by
  obtain ⟨j, he⟩ := he
  have h : (10 ≤ s ∧ 8 ≤ m ∧ m + 12 ≤ 2 * s) ∨
      (9 ≤ s ∧ 18 ≤ m + 1 ∧ m ≤ 2 * s) ∨
      (11 ≤ s ∧ 2 ≤ m ∧ m + 20 ≤ 2 * s) := by omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact xmid_11_10_h8b_1_0_ok.best xmid_11_10_h8b_1_0_num (t := (s - 10) / 1)
      (by change s = 1 * ((s - 10) / 1) + 10; omega) (by change 0 ≤ (s - 10) / 1; omega)
      (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-19) ∧ ((8 : ℤ) + (-19) + (m : ℤ)) % 2 = 1; omega)
  · exact xmerge_11_4_1_0_ok.bestM xmerge_11_4_1_0_mg xmerge_11_4_1_0_mnum (t := (s - 9) / 1)
      (by change s = 1 * ((s - 9) / 1) + 9; omega) (by change 0 ≤ (s - 9) / 1; omega) (by omega)
      (by change (18 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ∧ ((m + 1 : ℕ) : ℤ) + 1 ≤ 18 + 2 * s + (-16) ∧ ((18 : ℤ) + (-16) + ((m + 1 : ℕ) : ℤ)) % 2 = 1; omega)
  · exact xmid_11_10_h2b_1_0_ok.best xmid_11_10_h2b_1_0_num (t := (s - 11) / 1)
      (by change s = 1 * ((s - 11) / 1) + 11; omega) (by change 0 ≤ (s - 11) / 1; omega)
      (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-21) ∧ ((2 : ℤ) + (-21) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
