import Mathlib.Tactic

namespace GrzesikOne

/-- The weight function of the proof: `f i = ⌊(k + 2 - i) / 2⌋`, and `0` when `i` is larger. -/
def f (k i : ℕ) : ℕ := (k + 2 - i) / 2

/-- The pointwise inequality `Φ ≥ 0`. -/
theorem phi_nonneg (k a b c e : ℕ) (P Q : Prop) [Decidable P] [Decidable Q]
    (hc : 1 ≤ c)
    (hab : a ≤ b + 1) (hca : c ≤ a + 1)
    (ha1 : a = 1 → c = 2 ∧ 2 ≤ b)
    (he1 : e = 1 → c = 2 ∧ 2 ≤ b ∧ ¬ P ∧ ¬ Q)
    (hP : P → 2 ≤ a ∧ k + 2 ≤ b ∧ ¬ Q)
    (hQ : Q → k + 1 ≤ b ∧ 2 ≤ c) :
    (if Q then (f k c : ℤ) else 0) + (f k (b + 2) : ℤ) + (if e = 1 then (f k 2 : ℤ) else 0)
      + (if P then (f k (a + 1) : ℤ) else 0) + (if a = 1 ∧ 2 ≤ b ∧ b ≤ k then (1 : ℤ) else 0)
    ≤ (if 2 ≤ c then (f k c : ℤ) else 0) + (if c = 1 then (f k (a + 1) : ℤ) else 0)
      + (if e = 1 then (f k b : ℤ) else 0) := by
  unfold f
  by_cases h1 : e = 1
  · obtain ⟨hc2, hb2, hP', hQ'⟩ := he1 h1
    subst hc2
    simp only [h1, hP', hQ', ite_true, ite_false]
    split_ifs <;> omega
  · by_cases hp : P
    · obtain ⟨h2, h3, h4⟩ := hP hp
      simp only [h1, hp, h4, ite_true, ite_false]
      split_ifs <;> omega
    · by_cases hq : Q
      · obtain ⟨h2, h3⟩ := hQ hq
        simp only [h1, hp, hq, ite_true, ite_false]
        split_ifs <;> omega
      · simp only [h1, hp, hq, ite_false]
        split_ifs <;> omega

/-- One pair of points, one step apart from the weights. -/
theorem level (k a : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) :
    (if 2 ≤ a then (f k a : ℤ) else 0) + (if a = 1 then (f k 3 : ℤ) else 0)
      = f k (a + 2) + (if 2 ≤ a ∧ a ≤ k then (1 : ℤ) else 0) := by
  unfold f
  split_ifs <;> omega

theorem f23 (k : ℕ) (hk : 1 ≤ k) : f k 2 + f k 3 = k - 1 := by
  unfold f; omega

end GrzesikOne
