import Mathlib
import conjectures.flag_layered_blowup.Statement
import conjectures.flag_layered_blowup.Transport
import conjectures.flag_layered_blowup.Triple

namespace FlagRate

open Finset FlagBlow

/-! Theorem 3 of `PROOF.md`, the rate for triples: `Φ(m, 3) ≥ 2m - O(m^(3/4))` for every `m`.

Route: `FlagLayeredBlowup.family B K s` gives `s * (2 * (B * K))` layers on
`(B * K + 2 * B + K) * (s + (2 * B - 1))` vertices. For `m ≥ 256` take
`B = Nat.sqrt (Nat.sqrt m)` (so `B^4 ≤ m < (B+1)^4` and `B ≥ 4`), `s = B^2` and `K` the
largest `k ≤ m` whose family fits in `m` vertices (`Nat.findGreatest`), then `pad` to
`Fin m`. Maximality of `K` gives `(2m - N) * B ≤ 32 m`, and with `m ≤ 16 B^4` this gives
`(2m - N)^4 ≤ 2^24 m^3`. For `m < 256` use `empty_family`. -/

/-- `B = ⌊√⌊√m⌋⌋` satisfies `B^4 ≤ m < (B+1)^4`. -/
lemma fourth_root_bounds (m : ℕ) :
    (Nat.sqrt (Nat.sqrt m)) ^ 4 ≤ m ∧ m < (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 := by
  have h1 : (Nat.sqrt m) ^ 2 ≤ m := Nat.sqrt_le' m
  have h2 : m < (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
  have h3 : (Nat.sqrt (Nat.sqrt m)) ^ 2 ≤ Nat.sqrt m := Nat.sqrt_le' _
  have h4 : Nat.sqrt m < (Nat.sqrt (Nat.sqrt m) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  constructor
  · calc (Nat.sqrt (Nat.sqrt m)) ^ 4 = ((Nat.sqrt (Nat.sqrt m)) ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt m) ^ 2 := Nat.pow_le_pow_left h3 2
      _ ≤ m := h1
  · calc m < (Nat.sqrt m + 1) ^ 2 := h2
      _ ≤ ((Nat.sqrt (Nat.sqrt m) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h4 2
      _ = (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 := by ring

lemma fourth_root_ge (m : ℕ) (hm : 256 ≤ m) : 4 ≤ Nat.sqrt (Nat.sqrt m) := by
  rw [Nat.le_sqrt, Nat.le_sqrt]
  omega

/-- The deficit bound over `ℤ`: maximality of `K` gives `2 m B ≤ 2 B^4 K + 32 m`. -/
lemma deficit_mul (B K m : ℤ) (hB : 1 ≤ B) (hK : 0 ≤ K) (h4 : B ^ 4 ≤ m)
    (hfit : (B * K + 2 * B + K) * (B ^ 2 + (2 * B - 1)) ≤ m)
    (hnext : m < (B * (K + 1) + 2 * B + (K + 1)) * (B ^ 2 + (2 * B - 1))) :
    2 * m * B ≤ 2 * B ^ 4 * K + 32 * m := by
  have hD : 0 ≤ B ^ 2 + 2 * B - 1 := by nlinarith
  have e0 : (B * (K + 1) + 2 * B + (K + 1)) * (B ^ 2 + (2 * B - 1)) =
      ((B + 1) * K + 3 * B + 1) * (B ^ 2 + 2 * B - 1) := by ring
  have e1 : m + 1 ≤ ((B + 1) * K + 3 * B + 1) * (B ^ 2 + 2 * B - 1) := by
    rw [← e0]; omega
  have e2 : 2 * B * (m + 1) ≤ 2 * B * (((B + 1) * K + 3 * B + 1) * (B ^ 2 + 2 * B - 1)) :=
    mul_le_mul_of_nonneg_left e1 (by linarith)
  have e3a : 2 * B * (3 * B ^ 2 + B - 1) ≤ 8 * ((B + 1) * (B ^ 2 + 2 * B - 1)) := by
    nlinarith [sq_nonneg B, mul_pos (by linarith : (0:ℤ) < B) (by nlinarith : (0:ℤ) < B ^ 2)]
  have e3 : K * (2 * B * (3 * B ^ 2 + B - 1)) ≤ K * (8 * ((B + 1) * (B ^ 2 + 2 * B - 1))) :=
    mul_le_mul_of_nonneg_left e3a hK
  have e4 : (B + 1) * K * (B ^ 2 + 2 * B - 1) + 2 * B * (B ^ 2 + 2 * B - 1) ≤ m := by
    have : (B * K + 2 * B + K) * (B ^ 2 + (2 * B - 1)) =
        (B + 1) * K * (B ^ 2 + 2 * B - 1) + 2 * B * (B ^ 2 + 2 * B - 1) := by ring
    rw [← this]; exact hfit
  have e5 : 2 * B * ((3 * B + 1) * (B ^ 2 + 2 * B - 1)) ≤ 24 * B ^ 4 := by
    nlinarith [sq_nonneg B, mul_pos (by linarith : (0:ℤ) < B) (by nlinarith : (0:ℤ) < B ^ 2),
      pow_pos (by linarith : (0:ℤ) < B) 3, pow_pos (by linarith : (0:ℤ) < B) 4]
  have e6 : 0 ≤ 2 * B * (B ^ 2 + 2 * B - 1) := mul_nonneg (by linarith) hD
  nlinarith [e2, e3, e4, e5, e6]

/-- The arithmetic of the rate, over `ℕ`. -/
lemma rate_arith (B K m : ℕ) (hB : 4 ≤ B) (h4 : B ^ 4 ≤ m) (h4' : m < (B + 1) ^ 4)
    (hfit : (B * K + 2 * B + K) * (B ^ 2 + (2 * B - 1)) ≤ m)
    (hnext : m < (B * (K + 1) + 2 * B + (K + 1)) * (B ^ 2 + (2 * B - 1))) :
    (2 * m - B ^ 2 * (2 * (B * K))) ^ 4 ≤ 2 ^ 24 * m ^ 3 := by
  have hcast : ((2 * B - 1 : ℕ) : ℤ) = 2 * (B : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hz := deficit_mul (B : ℤ) (K : ℤ) (m : ℤ) (by exact_mod_cast (by omega : 1 ≤ B))
    (by positivity) (by exact_mod_cast h4)
    (by rw [← hcast]; exact_mod_cast hfit) (by rw [← hcast]; exact_mod_cast hnext)
  have hlin : 2 * m * B ≤ B ^ 2 * (2 * (B * K)) * B + 32 * m := by
    have : (2 * m * B : ℤ) ≤ (B : ℤ) ^ 2 * (2 * ((B : ℤ) * K)) * B + 32 * m := by
      nlinarith [hz]
    exact_mod_cast this
  have hdB : (2 * m - B ^ 2 * (2 * (B * K))) * B ≤ 32 * m := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_iff_le_add'.mpr hlin
  have hm16 : m ≤ 16 * B ^ 4 := by
    have : (B + 1) ^ 4 ≤ (2 * B) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have : (2 * B) ^ 4 = 16 * B ^ 4 := by ring
    omega
  have hm0 : 0 < m := by
    have : 0 < B ^ 4 := by positivity
    omega
  set d := 2 * m - B ^ 2 * (2 * (B * K))
  have key : d ^ 4 * m ≤ 2 ^ 24 * m ^ 3 * m :=
    calc d ^ 4 * m ≤ d ^ 4 * (16 * B ^ 4) := Nat.mul_le_mul_left _ hm16
      _ = 16 * (d * B) ^ 4 := by ring
      _ ≤ 16 * (32 * m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdB 4)
      _ = 2 ^ 24 * m ^ 3 * m := by ring
  exact le_of_mul_le_mul_right key hm0

theorem rate_three : ∃ C : ℕ, ∀ m : ℕ, ∃ (N : ℕ) (L : Fin N → Set (Finset (Fin m))),
    IsOneLayered 3 L ∧ IsFlag L ∧ (2 * m - N) ^ 4 ≤ C * m ^ 3 := by
  refine ⟨2 ^ 24, fun m => ?_⟩
  by_cases hm : m < 256
  · obtain ⟨L, h1, h2⟩ := empty_family 3 m
    refine ⟨0, L, h1, h2, ?_⟩
    rw [Nat.sub_zero]
    calc (2 * m) ^ 4 = (16 * m) * m ^ 3 := by ring
      _ ≤ 2 ^ 24 * m ^ 3 := Nat.mul_le_mul_right _ (by omega)
  · rw [not_lt] at hm
    obtain ⟨h4, h4'⟩ := fourth_root_bounds m
    have hB := fourth_root_ge m hm
    set B := Nat.sqrt (Nat.sqrt m) with hBdef
    have hP0 : (B * 0 + 2 * B + 0) * (B ^ 2 + (2 * B - 1)) ≤ m := by
      have : (B * 0 + 2 * B + 0) * (B ^ 2 + (2 * B - 1)) ≤ B ^ 4 := by
        have h2B : 2 * B - 1 ≤ 2 * B := Nat.sub_le _ _
        calc (B * 0 + 2 * B + 0) * (B ^ 2 + (2 * B - 1)) ≤ (2 * B) * (B ^ 2 + 2 * B) := by
              simp only [mul_zero, zero_add, add_zero]
              exact Nat.mul_le_mul_left _ (by omega)
          _ ≤ B ^ 4 := by nlinarith
      omega
    set K := Nat.findGreatest (fun k => (B * k + 2 * B + k) * (B ^ 2 + (2 * B - 1)) ≤ m) m
      with hKdef
    have hK : (B * K + 2 * B + K) * (B ^ 2 + (2 * B - 1)) ≤ m :=
      Nat.findGreatest_spec (P := fun k => (B * k + 2 * B + k) * (B ^ 2 + (2 * B - 1)) ≤ m)
        (Nat.zero_le m) hP0
    have hKm : K + 1 ≤ m := by
      have h1 : 1 ≤ B ^ 2 + (2 * B - 1) := by
        have : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
      have : K + 1 ≤ (B * K + 2 * B + K) * (B ^ 2 + (2 * B - 1)) := by
        calc K + 1 ≤ (B * K + 2 * B + K) * 1 := by omega
          _ ≤ _ := Nat.mul_le_mul_left _ h1
      omega
    have hK1 : ¬ ((B * (K + 1) + 2 * B + (K + 1)) * (B ^ 2 + (2 * B - 1)) ≤ m) :=
      Nat.findGreatest_is_greatest
        (P := fun k => (B * k + 2 * B + k) * (B ^ 2 + (2 * B - 1)) ≤ m)
        (Nat.lt_succ_self K) hKm
    obtain ⟨L, h1, h2⟩ := FlagLayeredBlowup.family B K (B ^ 2) (by omega) (by positivity)
    obtain ⟨L', h1', h2'⟩ := pad hK (by norm_num) h1 h2
    exact ⟨_, L', h1', h2', rate_arith B K m hB h4 h4' hK (not_le.mp hK1)⟩

end FlagRate
