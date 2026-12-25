import conjectures.heawood_empire.T_hi_4_3_1_0
import conjectures.heawood_empire.T_lo_4_3_1_0

/-! Ordinary surfaces, `n = 12 s + 4`, `3` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_4_3 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 4 = 12 * s + 4) :
    Best2 m (12 * s + 4) := by
  obtain ⟨j, he⟩ := he
  have h : (4 ≤ s ∧ 8 ≤ m ∧ m ≤ 2 * s) ∨
      (10 ≤ s ∧ 2 ≤ m ∧ m + 18 ≤ 2 * s) := by omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact xhi_4_3_1_0_ok.best xhi_4_3_1_0_num (t := (s - 4) / 1)
      (by change s = 1 * ((s - 4) / 1) + 4; omega) (by change 0 ≤ (s - 4) / 1; omega)
      (by change (8 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 8 + 2 * s + (-7) ∧ ((8 : ℤ) + (-7) + (m : ℤ)) % 2 = 1; omega)
  · exact xlo_4_3_1_0_ok.best xlo_4_3_1_0_num (t := (s - 10) / 1)
      (by change s = 1 * ((s - 10) / 1) + 10; omega) (by change 0 ≤ (s - 10) / 1; omega)
      (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-19) ∧ ((2 : ℤ) + (-19) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
