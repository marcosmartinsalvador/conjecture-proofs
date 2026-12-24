import Mathlib.RingTheory.Binomial
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

/-! Consecutive rows of the Pascal matrix modulo two, on its first columns, are independent. -/

namespace NormalityMeasure

open Finset

/-- Finite differences: `k` consecutive zeros of a binomial sum with `k` terms kill it. -/
lemma pascal_inj : ∀ (k : ℕ) (c : ℤ) (δ : ℕ → ZMod 2),
    (∀ s < k, ∑ j ∈ range k, δ j * ((Ring.choose (c + s + j) j : ℤ) : ZMod 2) = 0) →
    ∀ j < k, δ j = 0 := by
  intro k
  induction k with
  | zero => intro c δ _ j hj; omega
  | succ k ih =>
    intro c δ h
    have h1 : ∀ j < k, δ (j + 1) = 0 := by
      apply ih (c + 1) (fun j => δ (j + 1))
      intro s hs
      have a := h s (by omega)
      have b := h (s + 1) (by omega)
      rw [sum_range_succ'] at a b
      have e : ∑ j ∈ range k, δ (j + 1) * ((Ring.choose (c + 1 + s + j) j : ℤ) : ZMod 2)
          = (∑ j ∈ range k, δ (j + 1) * ((Ring.choose (c + (s + 1 : ℕ) + (j + 1 : ℕ)) (j + 1) : ℤ) : ZMod 2))
          - ∑ j ∈ range k, δ (j + 1) * ((Ring.choose (c + s + (j + 1 : ℕ)) (j + 1) : ℤ) : ZMod 2) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        have : (c + (s + 1 : ℕ) + (j + 1 : ℕ) : ℤ) = (c + 1 + s + j) + 1 := by push_cast; ring
        rw [this, Ring.choose_succ_succ]
        have : (c + s + (j + 1 : ℕ) : ℤ) = c + 1 + s + j := by push_cast; ring
        rw [this]; push_cast; ring
      rw [e]
      simp only [Ring.choose_zero_right, Int.cast_one, mul_one] at a b
      linear_combination b - a
    intro j hj
    rcases j with _ | j
    · have a := h 0 (by omega)
      rw [sum_range_succ'] at a
      rw [sum_eq_zero (fun j hj => by rw [h1 j (mem_range.1 hj), zero_mul])] at a
      simpa using a
    · exact h1 j (by omega)

/-- In the lower right half of the Pascal matrix of order `2 ^ a` all entries are even. -/
lemma choose_even {a i j : ℕ} (hi : i < 2 ^ a) (hj : j < 2 ^ a) (h : 2 ^ a ≤ i + j) :
    ((Nat.choose (i + j) j : ℕ) : ZMod 2) = 0 := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h
  rw [hs, Nat.add_choose_eq, Nat.cast_sum]
  refine sum_eq_zero fun p hp => ?_
  have hp' := mem_antidiagonal.1 hp
  rcases Nat.eq_zero_or_pos p.1 with h0 | h0
  · rw [Nat.choose_eq_zero_of_lt (n := s) (k := p.2) (by omega)]; simp
  · have : 2 ∣ (2 ^ a).choose p.1 := Nat.Prime.dvd_choose_pow Nat.prime_two (by omega) (by omega)
    rw [Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).2 this, zero_mul]

/-- The `j`-th binary digit of `n`, modulo two. -/
def bit (n j : ℕ) : ZMod 2 := if n.testBit j then 1 else 0

lemma bit_inj {n n' j : ℕ} (h : bit n j - bit n' j = 0) : n.testBit j = n'.testBit j := by
  unfold bit at h
  cases h1 : n.testBit j <;> cases h2 : n'.testBit j <;> simp_all

/-- Digit `i` of word `n` in the block of order `m`. -/
def dig (m n i : ℕ) : ZMod 2 := ∑ j ∈ range m, bit n j * ((Nat.choose (i + j) j : ℕ) : ZMod 2)

end NormalityMeasure
