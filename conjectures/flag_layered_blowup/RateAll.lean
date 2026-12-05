import Mathlib
import conjectures.flag_layered_blowup.Statement
import conjectures.flag_layered_blowup.Transport
import conjectures.flag_layered_blowup.Cone
import conjectures.flag_layered_blowup.RateThree

namespace FlagRate

open Finset FlagBlow

/-! Corollary 5 of `PROOF.md`: from rank `r` to rank `r + 1` with one more vertex, so the
rate holds for every `r ≥ 3`; and from the rate, the failure for every `r ≥ 3`. -/

/-- `(a + 2)^4 ≤ 8 a^4 + 128`: the difference is `(a - 2)^2 (7 a^2 + 20 a + 28)`. -/
lemma add_two_pow_four_le (a : ℕ) : (a + 2) ^ 4 ≤ 8 * a ^ 4 + 128 := by
  have h : ((a : ℤ) + 2) ^ 4 ≤ 8 * (a : ℤ) ^ 4 + 128 := by
    nlinarith [mul_nonneg (sq_nonneg ((a : ℤ) - 2))
      (by positivity : (0 : ℤ) ≤ 7 * (a : ℤ) ^ 2 + 20 * (a : ℤ) + 28)]
  exact_mod_cast h

/-- The arithmetic of one step up in rank. -/
lemma rate_step_arith {k N C : ℕ} (h : (2 * k - N) ^ 4 ≤ C * k ^ 3) :
    (2 * (k + 1) - N) ^ 4 ≤ (16 * C + 256) * (k + 1) ^ 3 := by
  have h1 : 2 * (k + 1) - N ≤ (2 * k - N) + 2 := by omega
  have h2 : (2 * (k + 1) - N) ^ 4 ≤ ((2 * k - N) + 2) ^ 4 := Nat.pow_le_pow_left h1 4
  have h3 := add_two_pow_four_le (2 * k - N)
  have h4 : k ^ 3 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ k) 3
  have h5 : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos k)
  have h6 : C * k ^ 3 ≤ C * (k + 1) ^ 3 := Nat.mul_le_mul_left C h4
  calc (2 * (k + 1) - N) ^ 4 ≤ 8 * (2 * k - N) ^ 4 + 128 := le_trans h2 h3
    _ ≤ 8 * (C * k ^ 3) + 128 := by omega
    _ ≤ 8 * (C * (k + 1) ^ 3) + 128 * (k + 1) ^ 3 := by nlinarith
    _ ≤ (16 * C + 256) * (k + 1) ^ 3 := by nlinarith

/-- The arithmetic of the failure: from `(2m - N)^4 ≤ C m^3` with `m = C k^4 + 1`. -/
lemma fails_arith {k N C : ℕ} (hk : 0 < k)
    (h : (2 * (C * k ^ 4 + 1) - N) ^ 4 ≤ C * (C * k ^ 4 + 1) ^ 3) :
    2 * k * (C * k ^ 4 + 1) < k * N + (C * k ^ 4 + 1) := by
  set m := C * k ^ 4 + 1 with hm
  set d := 2 * m - N with hd
  have hm0 : 0 < m := by omega
  have hm3 : 0 < m ^ 3 := by positivity
  have hk4 : C * k ^ 4 < m := by omega
  have key : (k * d) ^ 4 < m ^ 4 := by
    calc (k * d) ^ 4 = k ^ 4 * d ^ 4 := by ring
      _ ≤ k ^ 4 * (C * m ^ 3) := Nat.mul_le_mul_left _ h
      _ = (C * k ^ 4) * m ^ 3 := by ring
      _ < m * m ^ 3 := Nat.mul_lt_mul_of_pos_right hk4 hm3
      _ = m ^ 4 := by ring
  have hkd : k * d < m := lt_of_pow_lt_pow_left₀ 4 (Nat.zero_le _) key
  rcases le_or_gt N (2 * m) with hN | hN
  · have : k * d = 2 * k * m - k * N := by
      rw [hd, Nat.mul_sub]; ring_nf
    have hle : k * N ≤ 2 * k * m := by nlinarith
    omega
  · have : 2 * k * m ≤ k * N := by nlinarith
    omega

/-- One step up in rank. For `m = 0` use the empty family; for `m ≥ 1` cone a family on
`Fin (m - 1)`. Since `(a + 2)^4 ≤ 8 a^4 + 128`, the constant `16 C + 256` is enough. -/
theorem rate_succ {r C : ℕ}
    (h : ∀ m : ℕ, ∃ (N : ℕ) (L : Fin N → Set (Finset (Fin m))),
      IsOneLayered r L ∧ IsFlag L ∧ (2 * m - N) ^ 4 ≤ C * m ^ 3) :
    ∀ m : ℕ, ∃ (N : ℕ) (L : Fin N → Set (Finset (Fin m))),
      IsOneLayered (r + 1) L ∧ IsFlag L ∧ (2 * m - N) ^ 4 ≤ (16 * C + 256) * m ^ 3 := by
  intro m
  cases m with
  | zero =>
    obtain ⟨L, h1, h2⟩ := empty_family (r + 1) 0
    exact ⟨0, L, h1, h2, by simp⟩
  | succ k =>
    obtain ⟨N, L, h1, h2, h3⟩ := h k
    obtain ⟨L', h1', h2'⟩ := cone h1 h2
    exact ⟨N, L', h1', h2', rate_step_arith h3⟩

/-- The rate for every `r ≥ 3`, by induction from `rate_three`. -/
theorem rate_all : RateClaim := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact rate_three
  | succ n hn ih =>
    obtain ⟨C, hC⟩ := ih
    exact ⟨16 * C + 256, rate_succ hC⟩

/-- From the rate: take `m = C * k^4 + 1`; then `(2m - N)^4 ≤ C m^3 < m^4 / k^4`. -/
theorem fails_every_r : FailsEveryR := by
  intro r hr k hk
  obtain ⟨C, hC⟩ := rate_all r hr
  obtain ⟨N, L, h1, h2, h3⟩ := hC (C * k ^ 4 + 1)
  exact ⟨C * k ^ 4 + 1, N, L, h1, h2, fails_arith hk h3⟩

end FlagRate
