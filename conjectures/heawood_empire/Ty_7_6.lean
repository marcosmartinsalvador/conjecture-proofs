import conjectures.heawood_empire.T_hi_7_6_1_0
import conjectures.heawood_empire.T_lo_7_6_1_0

/-! Ordinary surfaces, `n = 12 s + 7`, `6` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_7_6 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 7 = 12 * s + 7) :
    Best2 m (12 * s + 7) := by
  obtain ⟨j, he⟩ := he
  have h : (6 ≤ s ∧ 12 ≤ m ∧ m ≤ 2 * s) ∨
      (10 ≤ s ∧ 2 ≤ m ∧ m + 18 ≤ 2 * s) := by omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact xhi_7_6_1_0_ok.best xhi_7_6_1_0_num (t := (s - 6) / 1)
      (by change s = 1 * ((s - 6) / 1) + 6; omega) (by change 0 ≤ (s - 6) / 1; omega)
      (by change (12 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 12 + 2 * s + (-11) ∧ ((12 : ℤ) + (-11) + (m : ℤ)) % 2 = 1; omega)
  · exact xlo_7_6_1_0_ok.best xlo_7_6_1_0_num (t := (s - 10) / 1)
      (by change s = 1 * ((s - 10) / 1) + 10; omega) (by change 0 ≤ (s - 10) / 1; omega)
      (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-19) ∧ ((2 : ℤ) + (-19) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
