import conjectures.tight_triples_lift.Range
import conjectures.tight_triples_lift.Double
import conjectures.tight_triples_lift.Seven

/-!
# The two multipliers and the family of orders they give

Doubling for `m = 5` and sevenfold for `t = 5` use the decompositions of orders 10 and 35
from the finite range. The family: strip a factor two from an even order above 64, a factor
seven from an odd one.
-/

namespace TightLift

private lemma proof_tight_congr {a b : ℕ} (e : a = b) [NeZero a] [NeZero b] (hT : Tight a) :
    Tight b := by
  subst e
  exact hT

theorem double_all (m : ℕ) (h : 5 ≤ m) (hT : @Tight m ⟨by omega⟩) :
    @Tight (2 * m) ⟨by omega⟩ := by
  rcases Nat.eq_or_lt_of_le h with h5 | h6
  · subst h5
    exact range_tight 10 (by omega) (by omega) (by omega)
  · exact @tight_double m (by omega) ⟨by omega⟩ ⟨by omega⟩ hT

theorem seven_all (t : ℕ) (h : 5 ≤ t) (ht : Odd t) (hT : @Tight t ⟨by omega⟩) :
    @Tight (7 * t) ⟨by omega⟩ := by
  rcases Nat.eq_or_lt_of_le h with h5 | h6
  · subst h5
    exact range_tight 35 (by omega) (by omega) (by omega)
  · have h7 : 7 ≤ t := by
      obtain ⟨k, rfl⟩ := ht
      omega
    exact @tight_seven t ht h7 ⟨by omega⟩ ⟨by omega⟩ hT

theorem family (n : ℕ) (h : 5 ≤ n) (h3 : ¬ 3 ∣ n)
    (hf : ∃ a b r : ℕ, n = 2 ^ a * 7 ^ b * r ∧ r ≤ 61) : @Tight n ⟨by omega⟩ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  obtain ⟨a, b, r, hn, hr⟩ := hf
  by_cases hle : n ≤ 64
  · exact range_tight n h hle h3
  have hodd7 : Odd (7 ^ b) := Odd.pow (by decide)
  rcases Nat.even_or_odd n with ⟨n', hn'⟩ | hodd
  · -- even: `n = 2 * n'`
    have hn2 : n = 2 * n' := by omega
    have h3' : ¬ 3 ∣ n' := fun hd => h3 (hn2 ▸ Dvd.dvd.mul_left hd 2)
    have hf' : ∃ a b r : ℕ, n' = 2 ^ a * 7 ^ b * r ∧ r ≤ 61 := by
      rcases a with _ | a
      · have hev : Even (2 ^ 0 * 7 ^ b * r) := hn ▸ ⟨n', hn'⟩
        rw [pow_zero, one_mul, Nat.even_mul] at hev
        rcases hev with hev | ⟨r', hr'⟩
        · exact absurd hev (Nat.not_even_iff_odd.mpr hodd7)
        · refine ⟨0, b, r', ?_, by omega⟩
          have : 2 * n' = 2 * (7 ^ b * r') := by
            rw [← hn2, hn, hr']; ring
          rw [pow_zero, one_mul]; omega
      · refine ⟨a, b, r, ?_, hr⟩
        have : 2 * n' = 2 * (2 ^ a * 7 ^ b * r) := by
          rw [← hn2, hn]; ring
        omega
    have ih' := ih n' (by omega) (by omega) h3' hf'
    have := double_all n' (by omega) ih'
    subst hn2
    exact this
  · -- odd: `n = 7 * n'`
    have ha : a = 0 := by
      rcases a with _ | a
      · rfl
      · exfalso
        have : Even n := hn ▸ ⟨2 ^ a * 7 ^ b * r, by ring⟩
        exact (Nat.not_even_iff_odd.mpr hodd) this
    subst ha
    rcases b with _ | b
    · simp at hn; omega
    · set n' := 7 ^ b * r with hn'def
      have hn7 : n = 7 * n' := by rw [hn, hn'def]; ring
      have hoddn' : Odd n' := by
        rw [hn7, Nat.odd_mul] at hodd; exact hodd.2
      have h3' : ¬ 3 ∣ n' := fun hd => h3 (hn7 ▸ Dvd.dvd.mul_left hd 7)
      have hf' : ∃ a b r : ℕ, n' = 2 ^ a * 7 ^ b * r ∧ r ≤ 61 :=
        ⟨0, b, r, by rw [pow_zero, one_mul], hr⟩
      have ih' := ih n' (by omega) (by omega) h3' hf'
      have := seven_all n' (by omega) hoddn' ih'
      exact @proof_tight_congr (7 * n') n hn7.symm ⟨by omega⟩ ⟨by omega⟩ this

end TightLift

theorem result : Claim :=
  ⟨TightLift.double_all, TightLift.seven_all, TightLift.family⟩
