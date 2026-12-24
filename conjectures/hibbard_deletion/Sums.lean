import conjectures.hibbard_deletion.Grid
import Mathlib.Algebra.Order.Ring.Pow

/-! Sums of powers, and the chance of a gap. -/

namespace HD

open Finset Function

/-- `∑ (z / M) ^ k` over the grid, read from the top. -/
noncomputable def pw (M k : ℕ) : ℝ := ∑ z ∈ range (M + 1), (1 - (z : ℝ) / M) ^ k

lemma pw_eq {M : ℕ} (hM : 0 < M) (k : ℕ) :
    pw M k = ∑ i ∈ range (M + 1), ((i : ℝ) / M) ^ k := by
  rw [pw, ← sum_range_reflect]
  refine sum_congr rfl fun z hz => ?_
  rw [mem_range] at hz
  have hM' : (M : ℝ) ≠ 0 := by positivity
  congr 1
  rw [show M + 1 - 1 - z = M - z by omega, Nat.cast_sub (by omega)]
  field_simp
  ring

lemma succ_pow_sub (i k : ℕ) :
    ((k : ℝ) + 1) * (i : ℝ) ^ k ≤ ((i : ℝ) + 1) ^ (k + 1) - (i : ℝ) ^ (k + 1) ∧
    ((i : ℝ) + 1) ^ (k + 1) - (i : ℝ) ^ (k + 1) ≤ ((k : ℝ) + 1) * ((i : ℝ) + 1) ^ k := by
  have hi : (0 : ℝ) ≤ i := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : ((i : ℝ) + 1) ^ (k + 1 + 1) - (i : ℝ) ^ (k + 1 + 1) =
        (i + 1) * (((i : ℝ) + 1) ^ (k + 1) - (i : ℝ) ^ (k + 1)) + (i : ℝ) ^ (k + 1) := by ring
    have e2 : ((i : ℝ) + 1) ^ (k + 1 + 1) - (i : ℝ) ^ (k + 1 + 1) =
        i * (((i : ℝ) + 1) ^ (k + 1) - (i : ℝ) ^ (k + 1)) + ((i : ℝ) + 1) ^ (k + 1) := by ring
    push_cast
    constructor
    · rw [e2]
      have h3 := mul_le_mul_of_nonneg_left h1 hi
      have h4 : (i : ℝ) ^ (k + 1) ≤ ((i : ℝ) + 1) ^ (k + 1) := by gcongr; linarith
      calc ((k : ℝ) + 1 + 1) * (i : ℝ) ^ (k + 1)
          = i * (((k : ℝ) + 1) * (i : ℝ) ^ k) + (i : ℝ) ^ (k + 1) := by ring
        _ ≤ _ := by linarith
    · rw [e]
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ i + 1)
      have h4 : (i : ℝ) ^ (k + 1) ≤ ((i : ℝ) + 1) ^ (k + 1) := by gcongr; linarith
      calc _ ≤ ((i : ℝ) + 1) * (((k : ℝ) + 1) * ((i : ℝ) + 1) ^ k) + ((i : ℝ) + 1) ^ (k + 1) := by
            linarith
        _ = _ := by ring

lemma sum_pow_le (N k : ℕ) :
    ((k : ℝ) + 1) * ∑ i ∈ range N, (i : ℝ) ^ k ≤ (N : ℝ) ^ (k + 1) := by
  have h := sum_range_sub (fun i : ℕ => (i : ℝ) ^ (k + 1)) N
  rw [mul_sum]
  calc _ ≤ ∑ i ∈ range N, (((i + 1 : ℕ) : ℝ) ^ (k + 1) - (i : ℝ) ^ (k + 1)) :=
        sum_le_sum fun i _ => by push_cast; exact (succ_pow_sub i k).1
    _ = (N : ℝ) ^ (k + 1) := by rw [h]; simp

lemma le_sum_pow (N k : ℕ) :
    (N : ℝ) ^ (k + 1) ≤ ((k : ℝ) + 1) * ∑ i ∈ range (N + 1), (i : ℝ) ^ k := by
  have h := sum_range_sub (fun i : ℕ => (i : ℝ) ^ (k + 1)) N
  have h2 : ∑ i ∈ range N, ((i : ℝ) + 1) ^ k ≤ ∑ i ∈ range (N + 1), (i : ℝ) ^ k := by
    rw [sum_range_succ' _ N]
    push_cast
    have : (0 : ℝ) ≤ (0 : ℝ) ^ k := by positivity
    linarith
  calc (N : ℝ) ^ (k + 1) = ∑ i ∈ range N, (((i + 1 : ℕ) : ℝ) ^ (k + 1) - (i : ℝ) ^ (k + 1)) := by
        rw [h]; simp
    _ ≤ ∑ i ∈ range N, ((k : ℝ) + 1) * ((i : ℝ) + 1) ^ k :=
        sum_le_sum fun i _ => by push_cast; exact (succ_pow_sub i k).2
    _ = ((k : ℝ) + 1) * ∑ i ∈ range N, ((i : ℝ) + 1) ^ k := by rw [mul_sum]
    _ ≤ _ := by gcongr

lemma le_pw {M : ℕ} (hM : 0 < M) (k : ℕ) : (M : ℝ) / (k + 1) ≤ pw M k := by
  have h := le_sum_pow M k
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [pw_eq hM]
  simp only [div_pow]
  rw [← sum_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (M : ℝ) * M ^ k = M ^ (k + 1) := by ring
    _ ≤ _ := by linarith

/-- The same sum without its first term. -/
lemma pw_le' {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ∑ z ∈ range M, (1 - ((z + 1 : ℕ) : ℝ) / M) ^ k ≤ (M : ℝ) / (k + 1) := by
  have h := sum_pow_le M k
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : ∑ z ∈ range M, (1 - ((z + 1 : ℕ) : ℝ) / M) ^ k = ∑ i ∈ range M, ((i : ℝ) / M) ^ k := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun z hz => ?_
    rw [mem_range] at hz
    congr 1
    rw [show M - 1 - z + 1 = M - z by omega, Nat.cast_sub hz.le]
    field_simp
    ring
  rw [e]
  simp only [div_pow]
  rw [← sum_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ (M : ℝ) ^ (k + 1) := by linarith
    _ = _ := by ring

lemma pw_le {M : ℕ} (hM : 0 < M) (k : ℕ) : pw M k ≤ (M : ℝ) / (k + 1) + 1 := by
  rw [pw, sum_range_succ']
  have := pw_le' hM k
  simp only [Nat.cast_zero, zero_div, sub_zero, one_pow]
  linarith

/-- `∑ (z / M) (1 - z / M) ^ k`. -/
lemma pw1_le {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ∑ z ∈ range (M + 1), ((z : ℝ) / M) * (1 - (z : ℝ) / M) ^ k ≤
      (M : ℝ) / ((k + 1) * (k + 2)) + 1 := by
  have e : ∑ z ∈ range (M + 1), ((z : ℝ) / M) * (1 - (z : ℝ) / M) ^ k = pw M k - pw M (k + 1) := by
    rw [pw, pw, ← sum_sub_distrib]
    exact sum_congr rfl fun z _ => by ring
  have h1 := pw_le hM k
  have h2 := le_pw hM (k + 1)
  have h3 : (M : ℝ) / (k + 1) - M / ((k + 1 : ℕ) + 1) = M / ((k + 1) * (k + 2)) := by
    push_cast
    field_simp
    ring
  rw [e]
  linarith

/-- `prod (a - b_l) ≥ a ^ m - a ^ (m - 1) ∑ b_l`. -/
lemma prod_sub_ge {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 ≤ a) (b : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ b i) (h1 : ∀ i ∈ s, b i ≤ a) :
    a ^ s.card - a ^ (s.card - 1) * ∑ i ∈ s, b i ≤ ∏ i ∈ s, (a - b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have ih := ih (fun i h => h0 i (mem_insert_of_mem h)) fun i h => h1 i (mem_insert_of_mem h)
    have hb := h0 i (mem_insert_self i s)
    have hb' := h1 i (mem_insert_self i s)
    have hs : 0 ≤ ∑ i ∈ s, b i := sum_nonneg fun i h => h0 i (mem_insert_of_mem h)
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi, Nat.add_sub_cancel]
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨m, hm⟩ : ∃ m, s.card = m + 1 := ⟨s.card - 1, by have := hne.card_pos; omega⟩
      rw [hm] at ih ⊢
      rw [Nat.add_sub_cancel] at ih
      have h2 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hb')
      refine le_trans ?_ h2
      have h3 : 0 ≤ b i * (a ^ m * ∑ i ∈ s, b i) := by positivity
      have e : (a - b i) * (a ^ (m + 1) - a ^ m * ∑ i ∈ s, b i) -
          (a ^ (m + 1 + 1) - a ^ (m + 1) * (b i + ∑ x ∈ s, b x)) =
          b i * (a ^ m * ∑ i ∈ s, b i) := by ring
      linarith

end HD
