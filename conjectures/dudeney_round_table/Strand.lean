import Mathlib

/-! Counting to three, for two linked blocks. A block has two values: `p` for its odd number, `q` for its even one. -/

namespace DudeneyRoundTable

section
variable {Y : Type} (p q : ℕ → Y) (H : ℕ → ℤ)

/-- The strand that is exchanged has the value `I` in block `b`. -/
def On (b : ℕ) (I : Y) : Prop :=
  ((0 - H b) % 3 = 1 → p b = I) ∧ ((1 - H b) % 3 = 1 → p b = I) ∧ ((2 - H b) % 3 = 1 → q b = I)

/-- One step up from `b` to `b'`, for the two other strands. -/
def Up (b b' : ℕ) : Prop :=
  (H b' - H b) % 3 = 1 ∧ (H b % 3 ≠ 2 → p b' = p b) ∧ (H b % 3 ≠ 0 → q b' = p b) ∧ (H b % 3 ≠ 1 → p b' = q b)

theorem exists_on (b : ℕ) : ∃ x, On p q H b x := by
  have hm : H b % 3 = 0 ∨ H b % 3 = 1 ∨ H b % 3 = 2 := by omega
  rcases hm with hm | hm | hm
  · exact ⟨p b, fun h => absurd h (by omega), fun _ => rfl, fun h => absurd h (by omega)⟩
  · exact ⟨q b, fun h => absurd h (by omega), fun h => absurd h (by omega), fun _ => rfl⟩
  · exact ⟨p b, fun _ => rfl, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

variable {p q H}

theorem inner {b b' : ℕ} (h : Up p q H b b' ∨ Up p q H b' b) {x y : Y} (hx : On p q H b x) (hy : On p q H b' y) :
    ((H b % 3 = 1 ∨ H b' % 3 = 1) → q b = x ∧ q b' = y) ∧
    (H b % 3 ≠ 1 → H b' % 3 ≠ 1 → q b' = x ∧ q b = y) ∧
    (p b = x ∨ p b = y) ∧ (q b = x ∨ q b = y) ∧ (p b' = x ∨ p b' = y) ∧ (q b' = x ∨ q b' = y) := by
  obtain ⟨i1, i2, i3⟩ := hx
  obtain ⟨j1, j2, j3⟩ := hy
  have hm : H b % 3 = 0 ∨ H b % 3 = 1 ∨ H b % 3 = 2 := by omega
  rcases h with ⟨st, l1, l2, l3⟩ | ⟨st, l1, l2, l3⟩ <;> rcases hm with hm | hm | hm
  · have hm' : H b' % 3 = 1 := by omega
    have := l1 (by omega); have := l3 (by omega); have := i2 (by omega); have := j3 (by omega)
    refine ⟨fun _ => ?_, fun _ h => absurd hm' h, ?_⟩ <;> simp_all
  · have hm' : H b' % 3 = 2 := by omega
    have := l1 (by omega); have := l2 (by omega); have := i3 (by omega); have := j1 (by omega)
    refine ⟨fun _ => ?_, fun h => absurd hm h, ?_⟩ <;> simp_all
  · have hm' : H b' % 3 = 0 := by omega
    have := l2 (by omega); have := l3 (by omega); have := i1 (by omega); have := j2 (by omega)
    refine ⟨fun h => absurd h (by omega), fun _ _ => ?_, ?_⟩ <;> simp_all
  · have hm' : H b' % 3 = 2 := by omega
    have := l2 (by omega); have := l3 (by omega); have := i2 (by omega); have := j1 (by omega)
    refine ⟨fun h => absurd h (by omega), fun _ _ => ?_, ?_⟩ <;> simp_all
  · have hm' : H b' % 3 = 0 := by omega
    have := l1 (by omega); have := l3 (by omega); have := i3 (by omega); have := j2 (by omega)
    refine ⟨fun _ => ?_, fun h => absurd hm h, ?_⟩ <;> simp_all
  · have hm' : H b' % 3 = 1 := by omega
    have := l1 (by omega); have := l2 (by omega); have := i1 (by omega); have := j3 (by omega)
    refine ⟨fun _ => ?_, fun _ h => absurd hm' h, ?_⟩ <;> simp_all

/-- If also the two even numbers agree, then everything in the two blocks agrees. -/
theorem pair {b b' : ℕ} (h : Up p q H b b' ∨ Up p q H b' b) {x : Y} (hx : On p q H b x) (hq : q b' = q b) :
    p b = x ∧ q b = x ∧ p b' = x ∧ q b' = x := by
  obtain ⟨y, hy⟩ := exists_on p q H b'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := inner h hx hy
  have : x = y := by
    by_cases hU : H b % 3 = 1 ∨ H b' % 3 = 1
    · obtain ⟨a, b⟩ := h1 hU; rw [← a, ← b, hq]
    · obtain ⟨a, b⟩ := h2 (fun h => hU (Or.inl h)) (fun h => hU (Or.inr h)); rw [← a, ← b, hq]
  subst this
  simp_all

end
end DudeneyRoundTable
