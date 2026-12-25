import conjectures.heawood_empire.T_e0_7_h2_1_1_0
import conjectures.heawood_empire.T_e0_7_hi_1_0

/-! Ordinary surfaces, `n = 12 s + 7`, `0` steps left out: every `m`. -/

namespace HeawoodEmpire.Head

theorem ty_7_0 {m s : ℕ} (hs : 14 ≤ s) (hm : 2 ≤ m) (he : ∃ j, 6 * m + 12 * j + 1 = 12 * s + 7) :
    Best2 m (12 * s + 7) := by
  obtain ⟨j, he⟩ := he
  have h : (5 ≤ s ∧ 2 ≤ m ∧ m + 7 ≤ 2 * s) ∨
      (5 ≤ s ∧ 10 ≤ m ∧ m ≤ 2 * s + 1) := by omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact xe0_7_h2_1_1_0_ok.best xe0_7_h2_1_1_0_num (t := (s - 5) / 1)
      (by change s = 1 * ((s - 5) / 1) + 5; omega) (by change 0 ≤ (s - 5) / 1; omega)
      (by change (2 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 2 + 2 * s + (-8) ∧ ((2 : ℤ) + (-8) + (m : ℤ)) % 2 = 1; omega)
  · exact xe0_7_hi_1_0_ok.best xe0_7_hi_1_0_num (t := (s - 5) / 1)
      (by change s = 1 * ((s - 5) / 1) + 5; omega) (by change 0 ≤ (s - 5) / 1; omega)
      (by change (10 : ℤ) ≤ (m : ℤ) ∧ (m : ℤ) + 1 ≤ 10 + 2 * s + (-8) ∧ ((10 : ℤ) + (-8) + (m : ℤ)) % 2 = 1; omega)

end HeawoodEmpire.Head
