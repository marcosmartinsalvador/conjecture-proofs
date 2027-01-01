import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# The segments of a job

A job is cut into segments at every time scale. A segment of scale `n + 1` has at most
`64 ^ (n + 1 - i)` operations of class `i`, and the number of segments is small.
-/

namespace JobShop

open Finset

variable {N : ℕ} (c : Fin N → ℕ)

/-- The number of operations of class `i` up to and including `k`. -/
def cnt (i : ℕ) (k : Fin N) : ℕ := (univ.filter fun k' => k' ≤ k ∧ c k' = i).card

/-- The number of the segment of `k` at scale `n + 1`. -/
def idx (n : ℕ) (k : Fin N) : ℕ := ∑ i ∈ range (n - 17), cnt c i k / 64 ^ (n + 1 - i)

theorem cnt_mono (i : ℕ) {k k' : Fin N} (h : k ≤ k') : cnt c i k ≤ cnt c i k' := by
  refine card_le_card fun l hl => ?_
  rw [mem_filter] at hl ⊢
  exact ⟨hl.1, hl.2.1.trans h, hl.2.2⟩

theorem cnt_lt {i : ℕ} {k k' : Fin N} (h : k < k') (hk' : c k' = i) : cnt c i k < cnt c i k' := by
  refine card_lt_card ⟨fun l hl => ?_, fun hsub => ?_⟩
  · rw [mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2.1.trans h.le, hl.2.2⟩
  · have h1 := hsub (mem_filter.2 ⟨mem_univ k', le_rfl, hk'⟩)
    exact absurd (mem_filter.1 h1).2.1 (not_le.2 h)

theorem idx_mono (n : ℕ) {k k' : Fin N} (h : k ≤ k') : idx c n k ≤ idx c n k' :=
  sum_le_sum fun i _ => Nat.div_le_div_right (cnt_mono c i h)

/-- In one segment all the rounded counts agree. -/
theorem idx_eq {n : ℕ} {k k' : Fin N} (h : idx c n k = idx c n k') {i : ℕ} (hi : i + 18 ≤ n) :
    cnt c i k / 64 ^ (n + 1 - i) = cnt c i k' / 64 ^ (n + 1 - i) := by
  wlog hkk : k ≤ k' generalizing k k'
  · exact (this h.symm (le_of_not_ge hkk)).symm
  exact (sum_eq_sum_iff_of_le fun i _ => Nat.div_le_div_right (cnt_mono c i hkk)).1 h i
    (mem_range.2 (by omega))

/-- A segment has few operations of each class. -/
theorem seg_card (n v i : ℕ) (hi : i + 18 ≤ n) :
    (univ.filter fun k => idx c n k = v ∧ c k = i).card ≤ 64 ^ (n + 1 - i) := by
  rcases (univ.filter fun k => idx c n k = v ∧ c k = i).eq_empty_or_nonempty with he | ⟨k₀, hk₀⟩
  · rw [he]; simp
  rw [mem_filter] at hk₀
  set P := 64 ^ (n + 1 - i) with hP
  have hP0 : 0 < P := by positivity
  set q := cnt c i k₀ / P with hq
  have h1 : (univ.filter fun k => idx c n k = v ∧ c k = i).card ≤ (Ico (q * P) (q * P + P)).card := by
    refine card_le_card_of_injOn (cnt c i) (fun k hk => ?_) (fun k hk k' hk' h => ?_)
    · rw [mem_coe, mem_filter] at hk
      have h2 : cnt c i k / P = q := idx_eq c (hk.2.1.trans hk₀.2.1.symm) hi
      rw [mem_coe, mem_Ico, ← h2]
      exact ⟨Nat.div_mul_le_self _ _, by
        have := Nat.lt_div_mul_add hP0 (a := cnt c i k); exact this⟩
    · rw [mem_coe, mem_filter] at hk hk'
      rcases lt_trichotomy k k' with h3 | h3 | h3
      · exact absurd h (cnt_lt c h3 hk'.2.2).ne
      · exact h3
      · exact absurd h (cnt_lt c h3 hk.2.2).ne'
  rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at h1

theorem sum_half (i S : ℕ) :
    ∑ n ∈ range S, (if i + 18 ≤ n then (1 / 2 : ℝ) ^ (n - i) else 0) ≤ 1 - (1 / 2) ^ (S - 1 - i) := by
  induction S with
  | zero => simp
  | succ S ih =>
    rw [sum_range_succ]
    split_ifs with h
    · obtain ⟨k, rfl⟩ : ∃ k, S = i + 1 + k := ⟨S - i - 1, by omega⟩
      rw [show i + 1 + k - 1 - i = k by omega] at ih
      rw [show i + 1 + k - i = k + 1 by omega, show i + 1 + k + 1 - 1 - i = k + 1 by omega]
      rw [pow_succ]; linarith
    · have h2 : (1 / 2 : ℝ) ^ (S + 1 - 1 - i) ≤ (1 / 2 : ℝ) ^ (S - 1 - i) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith

/-- The room left for the shifts is small. -/
theorem room (S : ℕ) (k : Fin N) :
    ∑ n ∈ range S, 64 * 32 ^ n * idx c n k ≤ ∑ k', 32 ^ c k' := by
  have h1 : ∀ n ∈ range S, ((64 * 32 ^ n * idx c n k : ℕ) : ℝ) ≤
      ∑ i ∈ range S, (cnt c i k : ℝ) * 32 ^ i * (if i + 18 ≤ n then (1 / 2 : ℝ) ^ (n - i) else 0) := by
    intro n hn
    rw [mem_range] at hn
    unfold idx
    push_cast
    rw [mul_sum]
    refine le_trans (sum_le_sum fun i hi => ?_)
      (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (show n - 17 ≤ S by omega)) ?_)
    · rw [mem_range] at hi
      rw [ite_eq_left (by omega)]
      have h2 : ((cnt c i k / 64 ^ (n + 1 - i) : ℕ) : ℝ) ≤ cnt c i k / 64 ^ (n + 1 - i) := by
        have := @Nat.cast_div_le ℝ _ _ _ (cnt c i k) (64 ^ (n + 1 - i))
        push_cast at this; exact this
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
      obtain ⟨p, rfl⟩ : ∃ p, n = i + p := ⟨n - i, by omega⟩
      rw [show i + p + 1 - i = p + 1 by omega, show i + p - i = p by omega, pow_succ, pow_add,
        show (64 : ℝ) ^ p = 32 ^ p * 2 ^ p by rw [← mul_pow]; norm_num, one_div, inv_pow]
      field_simp
    · intro i _ _
      split_ifs <;> positivity
  have h3 : ((∑ n ∈ range S, 64 * 32 ^ n * idx c n k : ℕ) : ℝ) ≤ ((∑ i ∈ range S, cnt c i k * 32 ^ i : ℕ) : ℝ) := by
    push_cast
    push_cast at h1
    refine (sum_le_sum h1).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    have h4 := sum_half i S
    have h5 : (0 : ℝ) < (1 / 2) ^ (S - 1 - i) := by positivity
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have h6 : ∑ n ∈ range S, 64 * 32 ^ n * idx c n k ≤ ∑ i ∈ range S, cnt c i k * 32 ^ i := by
    exact_mod_cast h3
  refine h6.trans ?_
  have h7 : ∀ i ∈ range S, cnt c i k * 32 ^ i ≤ ∑ k' ∈ univ.filter (c · = i), 32 ^ c k' := by
    intro i _
    rw [sum_congr rfl (fun k' hk' => by rw [(mem_filter.1 hk').2] :
      ∀ k' ∈ univ.filter (c · = i), 32 ^ c k' = 32 ^ i), sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (card_le_card fun l hl => ?_)
    rw [mem_filter] at hl ⊢; exact ⟨hl.1, hl.2.2⟩
  exact (sum_le_sum h7).trans
    (sum_fiberwise_le_sum_of_sum_fiber_nonneg (fun _ _ => Nat.zero_le _))

end JobShop
