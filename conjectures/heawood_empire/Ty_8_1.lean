import conjectures.heawood_empire.T_lo_8_1_1_0
import conjectures.heawood_empire.T_merge_8_1_1_0

/-! Ordinary surfaces, `n = 12 s + 8`, `1` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_8_1 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 2 = 12 * s + 8) :
    Best2 m (12 * s + 8) := by
  obtain ⟨j, he⟩ := he
  have h : (6 ≤ s ∧ 13 ≤ m ∧ m ≤ 2 * s + 1) ∨
      (10 ≤ s ∧ 2 ≤ m ∧ m + 17 ≤ 2 * s) := by omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact xmerge_8_1_1_0_ok.best xmerge_8_1_1_0_num (t := (s - 6) / 1)
      (by change s = 1 * ((s - 6) / 1) + 6; omega) (by change 0 ≤ (s - 6) / 1; omega)
      (by change (13 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 13 + 2 * s + (-11) ∧ ((13 : ℤ) + (-11) + (m : ℤ)) % 2 = 1; omega)
  · exact xlo_8_1_1_0_ok.best xlo_8_1_1_0_num (t := (s - 10) / 1)
      (by change s = 1 * ((s - 10) / 1) + 10; omega) (by change 0 ≤ (s - 10) / 1; omega)
      (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-18) ∧ ((2 : ℤ) + (-18) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
