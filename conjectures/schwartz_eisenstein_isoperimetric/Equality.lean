import conjectures.schwartz_eisenstein_isoperimetric.Main
import conjectures.schwartz_eisenstein_isoperimetric.Statement

/-!
# Equality case of the Corollary (`f² = 9 N` forces `β = u · n` and `f = 3n`)
-/

namespace Schwartz

/-- `hnorm` as an integer. -/
theorem equality_hnorm_int (z : Pt) :
    (hnorm z : ℤ) = max (max |z.1| |z.2|) |z.1 + z.2| := by
  simp [hnorm, Nat.cast_max]

/-- If `N(β) = h(β)²` then `β` lies on one of the three axes. -/
theorem equality_axis (x y : ℤ) (H : ℤ) (hH : H = max (max |x| |y|) |x + y|)
    (hN : x ^ 2 + x * y + y ^ 2 = H ^ 2) : x = 0 ∨ y = 0 ∨ x + y = 0 := by
  have h3 : H = |x| ∨ H = |y| ∨ H = |x + y| := by
    rcases le_total (max |x| |y|) |x + y| with h | h
    · right; right; rw [hH, max_eq_right h]
    · rw [hH, max_eq_left h]
      rcases le_total |x| |y| with h' | h'
      · right; left; rw [max_eq_right h']
      · left; rw [max_eq_left h']
  rcases h3 with h | h | h
  · have : H ^ 2 = x ^ 2 := by rw [h, sq_abs]
    have : y * (x + y) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · right; left; exact h1
    · right; right; exact h1
  · have : H ^ 2 = y ^ 2 := by rw [h, sq_abs]
    have : x * (x + y) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; exact h1
    · right; right; exact h1
  · have : H ^ 2 = (x + y) ^ 2 := by rw [h, sq_abs]
    have : x * y = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h1 | h1
    · left; exact h1
    · right; left; exact h1

theorem equality_unit (x y : ℤ) (hne : (x, y) ≠ (0, 0))
    (hax : x = 0 ∨ y = 0 ∨ x + y = 0) :
    IsUnitMultiple (x, y) (hnorm ((x, y) : Pt)) := by
  have hH := equality_hnorm_int ((x, y) : Pt)
  simp only [abs_eq_max_neg] at hH
  have hne' : ¬ (x = 0 ∧ y = 0) := fun ⟨a, b⟩ => hne (by rw [a, b])
  unfold IsUnitMultiple
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
    rcases lt_trichotomy y 0 with hy | hy | hy
  all_goals first
    | (exfalso; omega)
    | (refine ⟨(1, 0), by decide, ?_⟩; ext <;> simp [emul] <;> omega)
    | (refine ⟨(-1, 0), by decide, ?_⟩; ext <;> simp [emul] <;> omega)
    | (refine ⟨(0, 1), by decide, ?_⟩; ext <;> simp [emul] <;> omega)
    | (refine ⟨(0, -1), by decide, ?_⟩; ext <;> simp [emul] <;> omega)
    | (refine ⟨(1, -1), by decide, ?_⟩; ext <;> simp [emul] <;> omega)
    | (refine ⟨(-1, 1), by decide, ?_⟩; ext <;> simp [emul] <;> omega)

theorem equality_claim : EqualityClaim := by
  intro β hβ c hc hf
  obtain ⟨hb, -⟩ := claim_holds β hβ c hc
  have hle := normSq_le_hnorm_sq β
  set f : ℕ := foldCount β c with hfdef
  set h : ℕ := hnorm β with hhdef
  have hb' : (3 * h : ℤ) ≤ f := by exact_mod_cast hb
  have hh0 : (0 : ℤ) ≤ h := by positivity
  have hfeq : (f : ℤ) = 3 * h := by nlinarith
  have hN : normSq β = (h : ℤ) ^ 2 := by nlinarith
  have hf3 : f = 3 * h := by exact_mod_cast hfeq
  obtain ⟨x, y⟩ := β
  have hax : x = 0 ∨ y = 0 ∨ x + y = 0 :=
    equality_axis x y h (by rw [hhdef]; exact equality_hnorm_int (x, y)) (by
      rw [← hN]; rfl)
  have hne : ((x, y) : Pt) ≠ (0, 0) := hβ
  have h1 : 1 ≤ h := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · exfalso
      have : normSq ((x, y) : Pt) = 0 := by rw [hN, h0]; simp
      exact hβ ((normSq_eq_zero _).1 this)
    · exact h0
  exact ⟨h, h1, equality_unit x y hne hax, hf3⟩

end Schwartz
