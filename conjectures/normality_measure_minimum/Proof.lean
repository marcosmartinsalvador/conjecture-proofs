import conjectures.normality_measure_minimum.Upper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The smallest normality measure of a binary sequence of length `N` has order `log N`. -/

namespace NormalityMeasure

open Finset

lemma T_le (E : List Bool) (M : ℕ) (X : List Bool) : T E M X ≤ M :=
  (card_filter_le _ _).trans (card_range M).le

lemma bddAbove_differences (E : List Bool) : BddAbove (differences E) := by
  refine ⟨E.length + 1, ?_⟩
  rintro d ⟨k, M, X, -, -, -, -, h, rfl⟩
  have a : (T E M X : ℝ) ≤ M := by exact_mod_cast T_le E M X
  have b : (M : ℝ) ≤ E.length + 1 := by exact_mod_cast (by omega : M ≤ E.length + 1)
  have c : (M : ℝ) / 2 ^ k ≤ M := div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  have c' : (0 : ℝ) ≤ (M : ℝ) / 2 ^ k := by positivity
  have t : (0 : ℝ) ≤ T E M X := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

lemma le_measure {E : List Bool} {M : ℕ} (X : List Bool) (h1 : 1 ≤ X.length)
    (h2 : 2 ^ X.length ≤ E.length) (h3 : 1 ≤ M) (h4 : M + X.length ≤ E.length + 1) :
    |(T E M X : ℝ) - M / 2 ^ X.length| ≤ normalityMeasure E :=
  le_csSup (bddAbove_differences E) ⟨_, M, X, h1, h2, rfl, h3, h4, rfl⟩

/-- A run of `k` zeros moves the count of zeros by `k / 2`, so some prefix is off by `k / 4`. -/
lemma lower {E : List Bool} {k : ℕ} (hk : 1 ≤ k) (hE : 2 ^ (2 * k) ≤ E.length) :
    (k : ℝ) / 4 ≤ normalityMeasure E := by
  have k2 : k < 2 ^ k := Nat.lt_two_pow_self
  have sq : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← pow_add]; congr 1; omega
  have big : 2 * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ (by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk)
  set M := E.length + 1 - k with hM
  by_cases h : ∃ n < M, List.replicate k false <+: E.drop n
  · obtain ⟨n, hn, hp⟩ := h
    have zero : ∀ j < k, [false] <+: E.drop (n + j) := by
      intro j hj
      have := hp.drop j
      rw [List.drop_drop, List.drop_replicate] at this
      refine List.IsPrefix.trans ?_ this
      obtain ⟨t, ht⟩ : ∃ t, k - j = t + 1 := ⟨k - j - 1, by omega⟩
      rw [ht, List.replicate_succ]
      exact ⟨_, rfl⟩
    have jump : ∀ j ≤ k, T E (n + j) [false] = T E n [false] + j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro hj
        have a := ih (by omega)
        unfold T at a ⊢
        rw [← Nat.add_assoc, range_add_one, filter_insert, ite_eq_left (zero j (by omega)),
          card_insert_of_notMem (by simp), a]; omega
    have small : 2 ^ [false].length ≤ E.length := by simp; omega
    have b := le_measure (E := E) (M := n + k) [false] (by simp) small (by omega) (by simp; omega)
    have a : |(T E n [false] : ℝ) - n / 2 ^ [false].length| ≤ normalityMeasure E := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        have : T E 0 [false] = 0 := by simp [T]
        rw [this]
        simpa using (abs_nonneg _).trans b
      · exact le_measure [false] (by simp) small h0 (by simp; omega)
    rw [jump k le_rfl] at b
    simp only [List.length_singleton, pow_one] at a b
    push_cast at b
    rw [abs_le] at a b
    linarith [a.1, b.2]
  · push Not at h
    have t : T E M (List.replicate k false) = 0 := by
      unfold T
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun n hn => h n (mem_range.1 hn)
    have b := le_measure (E := E) (M := M) (List.replicate k false) (by simpa using hk)
      (by simp; omega) (by omega) (by simp; omega)
    rw [t] at b
    simp only [List.length_replicate, Nat.cast_zero, zero_sub, abs_neg] at b
    refine le_trans ?_ ((le_abs_self _).trans b)
    rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    have : k * 2 ^ k ≤ M * 4 := by
      have : k * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ k2.le
      omega
    exact_mod_cast this

end NormalityMeasure

open NormalityMeasure in
theorem result : Claim := by
  refine ⟨1 / 32, 12, by norm_num, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 16] with N hN
  set l := Nat.log 2 N with hl
  have l4 : 4 ≤ l := by
    have : Nat.log 2 16 ≤ Nat.log 2 N := Nat.log_mono_right hN
    have e : Nat.log 2 16 = 4 := by simpa using Nat.log_pow (by norm_num : 1 < 2) 4
    omega
  have lo : 2 ^ l ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hi : N < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have L1 := Real.log_two_gt_d9
  have L2 := Real.log_two_lt_d9
  have N0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have logLo : (l : ℝ) * Real.log 2 ≤ Real.log N := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast lo)
  have logHi : Real.log N ≤ ((l : ℝ) + 1) * Real.log 2 := by
    have : Real.log N ≤ Real.log ((2 : ℝ) ^ (l + 1)) :=
      Real.log_le_log N0 (by exact_mod_cast hi.le)
    rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at this
  have l4' : (4 : ℝ) ≤ l := by exact_mod_cast l4
  constructor
  · intro E hE
    have b := lower (E := E) (k := l / 2) (by omega)
      (by rw [hE]; exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans lo)
    refine le_trans ?_ b
    have h : (l : ℝ) ≤ 2 * (l / 2 : ℕ) + 1 := by exact_mod_cast (by omega : l ≤ 2 * (l / 2) + 1)
    nlinarith
  · set a := Nat.log 2 l with ha
    have m1 : 2 ^ a ≤ l := Nat.pow_log_le_self 2 (by omega)
    have m2 : l < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) l
    refine ⟨seq (2 ^ (a + 1)) N, seq_length _ _, ?_⟩
    refine (seq_measure rfl (hi.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))).trans ?_
    have : ((2 ^ (a + 1) : ℕ) : ℝ) ≤ 2 * l := by
      exact_mod_cast (by rw [pow_succ]; omega : 2 ^ (a + 1) ≤ 2 * l)
    nlinarith
