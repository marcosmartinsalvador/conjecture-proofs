import Mathlib

/-!
The sum of `1/n + 1/(n+r) + ... + 1/(n+(q-1)r)`: its value up to a very small error, also in whole numbers.
-/

namespace MeirMoser

open Finset

theorem sum_pow_one (q : ℕ) (a : ℝ) : ∑ t ∈ range q, ((t : ℝ) - a) = q * (q - 1) / 2 - a * q := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_pow_two (q : ℕ) (a : ℝ) : ∑ t ∈ range q, ((t : ℝ) - a) ^ 2 = q * (q - 1) * (2 * q - 1) / 6 - a * (q * (q - 1)) + a ^ 2 * q := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_pow_three (q : ℕ) (a : ℝ) : ∑ t ∈ range q, ((t : ℝ) - a) ^ 3 =
    (q * (q - 1) / 2) ^ 2 - 3 * a * (q * (q - 1) * (2 * q - 1) / 6) + 3 * a ^ 2 * (q * (q - 1) / 2) - a ^ 3 * q := by
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih]; push_cast; ring

/-- `m` is twice the middle of the labels. -/
theorem sum_run {n q r : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) {m : ℝ} (hm : m = 2 * n + (q - 1) * r) :
    0 ≤ ∑ t ∈ range q, 1 / ((n + t * r : ℕ) : ℝ) - (2 * q / m + 2 * q * r ^ 2 * (q ^ 2 - 1) / (3 * m ^ 3)) ∧
      ∑ t ∈ range q, 1 / ((n + t * r : ℕ) : ℝ) - (2 * q / m + 2 * q * r ^ 2 * (q ^ 2 - 1) / (3 * m ^ 3)) ≤ q * (q * r) ^ 4 / (m ^ 4 * n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hm0 : 0 < m := by rw [hm]; nlinarith [mul_nonneg (sub_nonneg.2 hq1) hr0]
  set c := m / 2 with hc
  have hc0 : 0 < c := by positivity
  set a : ℝ := ((q : ℝ) - 1) / 2 with ha
  have hcn : c = n + a * r := by rw [hc, hm, ha]; ring
  have e1 : ∀ t : ℕ, 1 / ((n + t * r : ℕ) : ℝ) = 1 / c - r / c ^ 2 * (t - a) + r ^ 2 / c ^ 3 * (t - a) ^ 2 - r ^ 3 / c ^ 4 * (t - a) ^ 3 +
      ((t - a) * r) ^ 4 / (c ^ 4 * (n + t * r)) := fun t => by
    have h1 : (0 : ℝ) < n + t * r := by positivity
    have h2 : (n : ℝ) + t * r = c + (t - a) * r := by rw [hcn]; ring
    push_cast
    rw [h2] at h1 ⊢
    field_simp
    ring
  have e2 : ∑ t ∈ range q, 1 / ((n + t * r : ℕ) : ℝ) - (2 * q / m + 2 * q * r ^ 2 * (q ^ 2 - 1) / (3 * m ^ 3)) =
      ∑ t ∈ range q, (((t : ℝ) - a) * r) ^ 4 / (c ^ 4 * (n + t * r)) := by
    rw [sum_congr rfl fun t _ => e1 t, sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      sum_pow_one, sum_pow_two, sum_pow_three, sum_const, card_range, nsmul_eq_mul]
    have h1 : (q : ℝ) * (q - 1) / 2 - a * q = 0 := by rw [ha]; ring
    have h2 : (q : ℝ) * (q - 1) * (2 * q - 1) / 6 - a * (q * (q - 1)) + a ^ 2 * q = q * (q ^ 2 - 1) / 12 := by rw [ha]; ring
    have h3 : ((q : ℝ) * (q - 1) / 2) ^ 2 - 3 * a * (q * (q - 1) * (2 * q - 1) / 6) + 3 * a ^ 2 * (q * (q - 1) / 2) - a ^ 3 * q = 0 := by rw [ha]; ring
    have h4 : m = 2 * c := by rw [hc]; ring
    rw [h1, h2, h3, h4]
    have h5 : (q : ℝ) * (1 / c) - r / c ^ 2 * 0 + r ^ 2 / c ^ 3 * (q * (q ^ 2 - 1) / 12) - r ^ 3 / c ^ 4 * 0 =
        2 * q / (2 * c) + 2 * q * r ^ 2 * (q ^ 2 - 1) / (3 * (2 * c) ^ 3) := by field_simp; ring
    rw [h5]; ring
  rw [e2]
  refine ⟨sum_nonneg fun t _ => by positivity, ?_⟩
  have h6 : ∀ t ∈ range q, (((t : ℝ) - a) * r) ^ 4 / (c ^ 4 * (n + t * r)) ≤ (q * r) ^ 4 / (m ^ 4 * n) := fun t ht => by
    have t1 : (t : ℝ) + 1 ≤ q := by exact_mod_cast mem_range.1 ht
    have t0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h7 : (((t : ℝ) - a) * r) ^ 4 ≤ (q * r / 2) ^ 4 := by
      have : |((t : ℝ) - a) * r| ≤ q * r / 2 := by
        rw [abs_mul, abs_of_nonneg hr0, mul_div_right_comm]
        refine mul_le_mul_of_nonneg_right ?_ hr0
        rw [abs_le]; constructor <;> rw [ha] <;> linarith
      rw [← Even.pow_abs (by decide : Even 4)]
      gcongr
    have h8 : (q * r : ℝ) ^ 4 / (m ^ 4 * n) = (q * r / 2) ^ 4 / (c ^ 4 * n) := by rw [hc]; field_simp
    rw [h8]
    have : (0 : ℝ) ≤ t * r := by positivity
    gcongr
    linarith
  refine (sum_le_sum h6).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; ring

/-- The sum in units of `1 / U`, in whole numbers. -/
def apU (U n q r : ℕ) : ℕ :=
  let m := 2 * n + (q - 1) * r
  let t := 2 * q * U / m
  t + t * (r * r * (q * q - 1)) / (3 * m * m)

/-- The sum in units of `2^-96`, in whole numbers. -/
def ap (n q r : ℕ) : ℕ := apU (2 ^ 96) n q r

theorem div_near (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ a / b ∧ (a : ℝ) / b ≤ (a / b : ℕ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h : a < b * (a / b + 1) := Nat.lt_mul_div_succ a hb
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have : (a : ℝ) < b * ((a / b : ℕ) + 1) := by exact_mod_cast h
  linarith

theorem apU_near (U : ℕ) {n q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) (h : q * r * 8192 ≤ n) :
    -1 ≤ U * ∑ t ∈ range q, 1 / ((n + t * r : ℕ) : ℝ) - apU U n q r ∧ U * ∑ t ∈ range q, 1 / ((n + t * r : ℕ) : ℝ) - apU U n q r ≤ U * (1 / 2 ^ 69) + 3 := by
  have hqr : 1 ≤ q * r := Nat.mul_pos hq hr
  have hn : 1 ≤ n := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * n + (q - 1) * r := ⟨_, rfl⟩
  have hm' : (m : ℝ) = 2 * n + (q - 1) * r := by rw [hm]; push_cast [Nat.cast_sub hq]; ring
  obtain ⟨s1, s2⟩ := sum_run (r := r) hn hq hm'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hmn : 2 * n ≤ m := by omega
  have hmn' : 2 * (n : ℝ) ≤ m := by exact_mod_cast hmn
  have hm0 : (0 : ℝ) < m := by linarith
  have h' : (q : ℝ) * r * 8192 ≤ n := by exact_mod_cast h
  -- the remainder
  have r1 : (q : ℝ) * (q * r) ^ 4 / (m ^ 4 * n) ≤ 1 / 2 ^ 69 := by
    have a1 : (q : ℝ) * 8192 ≤ n := by nlinarith
    have a2 : (q * r * 16384 : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 := by gcongr; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc (q : ℝ) * (q * r) ^ 4 * 2 ^ 69 = (q * r * 16384 : ℝ) ^ 4 * (q * 8192) := by ring
      _ ≤ _ := by gcongr
  -- the two divisions
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 2 * q * U / m := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = t * (r * r * (q * q - 1)) / (3 * m * m) := ⟨_, rfl⟩
  have hap : apU U n q r = t + u := by rw [hu, ht, hm]; rfl
  have hmpos : 0 < m := by omega
  obtain ⟨t1, t2⟩ := div_near (2 * q * U) m hmpos
  obtain ⟨u1, u2⟩ := div_near (t * (r * r * (q * q - 1))) (3 * m * m) (by positivity)
  rw [← ht] at t1 t2
  rw [← hu] at u1 u2
  have hqq : 1 ≤ q * q := Nat.mul_pos hq hq
  push_cast [Nat.cast_sub hqq] at t1 t2 u1 u2
  set ρ : ℝ := r ^ 2 * (q ^ 2 - 1) / (3 * m ^ 2) with hρ
  have e3 : (t : ℝ) * (r * r * (q * q - 1)) / (3 * m * m) = t * ρ := by rw [hρ]; ring
  rw [e3] at u1 u2
  have hq2 : (0 : ℝ) ≤ q ^ 2 - 1 := by nlinarith
  have ρ0 : 0 ≤ ρ := by positivity
  have ρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    have : (q * r : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr; nlinarith
    nlinarith [sq_nonneg (r : ℝ), sq_nonneg (m : ℝ)]
  have e4 : (U : ℝ) * (2 * q / m + 2 * q * r ^ 2 * (q ^ 2 - 1) / (3 * m ^ 3)) = 2 * q * U / m + 2 * q * U / m * ρ := by
    rw [hρ]; field_simp
  set z : ℝ := 2 * q * U / m with hz
  set S := ∑ t ∈ range q, 1 / ((n + t * r : ℕ) : ℝ) with hS
  have f1 : (U : ℝ) * S - (z + z * ρ) ≤ U * (1 / 2 ^ 69) := by
    have := s2.trans r1
    have h9 : (U : ℝ) * (S - (2 * q / m + 2 * q * r ^ 2 * (q ^ 2 - 1) / (3 * m ^ 3))) ≤ U * (1 / 2 ^ 69) :=
      mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    rw [mul_sub, e4] at h9
    exact h9
  have f2 : 0 ≤ (U : ℝ) * S - (z + z * ρ) := by
    have h9 : 0 ≤ (U : ℝ) * (S - (2 * q / m + 2 * q * r ^ 2 * (q ^ 2 - 1) / (3 * m ^ 3))) := mul_nonneg (Nat.cast_nonneg _) s1
    rwa [mul_sub, e4] at h9
  have g1 : (t : ℝ) * ρ ≤ z * ρ := mul_le_mul_of_nonneg_right t1 ρ0
  have g2 : z * ρ ≤ t * ρ + 1 := by nlinarith
  rw [hap]
  push_cast
  constructor <;> linarith

theorem ap_near {n q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) (h : q * r * 8192 ≤ n) :
    |2 ^ 96 * ∑ t ∈ range q, 1 / ((n + t * r : ℕ) : ℝ) - ap n q r| ≤ 2 ^ 28 := by
  obtain ⟨h1, h2⟩ := apU_near (2 ^ 96) hq hr h
  rw [Nat.cast_pow, Nat.cast_ofNat] at h1 h2
  rw [abs_le, ap]
  constructor
  · exact le_trans (by norm_num) h1
  · exact h2.trans (by norm_num)

end MeirMoser
