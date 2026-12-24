import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Adding up the losses over all coordinates. -/

namespace UCV
open Finset Real

/-- 1 if `t` is at least `-ln a`, else 0 -/
noncomputable def ind (a t : ℝ) : ℝ := if exp (-t) ≤ a then 1 else 0

lemma ind_nonneg (a t : ℝ) : 0 ≤ ind a t := by unfold ind; split_ifs <;> norm_num

/-- the loss of a coordinate of small entropy -/
lemma small_loss {a ρ : ℝ} (ha : 0 < a) (ha6 : a < exp (-6))
    (h2 : ∀ K : ℝ, 0 < K → K < 1 → ρ ≤ a ^ 2 / K + 2 * a * (K + log 2 / log K⁻¹)) :
    ρ ≤ a * (4 / log a⁻¹) := by
  set s := log a⁻¹ with hs
  have hs6 : 6 < s := by
    have : log a < -6 := by rw [log_lt_iff_lt_exp ha]; exact ha6
    rw [hs, log_inv]; linarith
  have hae : a = exp (-(s / 2)) * exp (-(s / 2)) := by
    rw [← exp_add, hs, log_inv]
    rw [show -(-log a / 2) + -(-log a / 2) = log a by ring, exp_log ha]
  set K := exp (-(s / 2)) with hK
  have hK0 : 0 < K := exp_pos _
  have hK1 : K < 1 := by rw [hK, exp_lt_one_iff]; linarith
  have hl : log K⁻¹ = s / 2 := by rw [log_inv, hK, log_exp]; ring
  have h := h2 K hK0 hK1
  rw [hl] at h
  have e1 : a ^ 2 / K = a * K := by rw [hae]; field_simp
  rw [e1] at h
  have hKs : K * s ≤ 0.4091 := by
    have hx : exp 3 * (s / 2 - 2) ≤ exp (s / 2) := by
      have h3 := add_one_le_exp (s / 2 - 3)
      have : exp (s / 2) = exp 3 * exp (s / 2 - 3) := by rw [← exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    have h20 : (20 : ℝ) ≤ exp 3 := by
      have h1 := exp_one_gt_d9
      have : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [this]
      calc (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
        _ ≤ exp 1 ^ 3 := by gcongr
    have hKi : K * exp (s / 2) = 1 := by rw [hK, ← exp_add]; simp
    have h5 : s ≤ 0.4091 * exp (s / 2) := by nlinarith
    calc K * s ≤ K * (0.4091 * exp (s / 2)) := by gcongr
      _ = 0.4091 * (K * exp (s / 2)) := by ring
      _ = 0.4091 := by rw [hKi]; ring
  have hl2 := log_two_lt_d9
  have hs0 : 0 < s := by linarith
  refine h.trans ?_
  have e2 : a * K + 2 * a * (K + log 2 / (s / 2)) = a * ((3 * (K * s) + 4 * log 2) / s) := by
    field_simp; ring
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ ha.le
  exact div_le_div_of_nonneg_right (by linarith) hs0.le

/-- the weights used to add up -/
noncomputable def wt (a : ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ range K, (1 / 2) ^ (k + 1) * ind a (6 * 2 ^ (k + 1)) + (1 / 2) ^ K

lemma wt_ge {a : ℝ} (ha : 0 < a) (ha6 : a < exp (-6)) (K : ℕ) : 6 / log a⁻¹ ≤ wt a K := by
  have hs6 : 6 < log a⁻¹ := by
    have : log a < -6 := by rw [log_lt_iff_lt_exp ha]; exact ha6
    rw [log_inv]; linarith
  have hs0 : 0 < log a⁻¹ := by linarith
  induction K with
  | zero => simp only [wt, range_zero, sum_empty, pow_zero, zero_add]
            exact (div_le_one hs0).2 hs6.le
  | succ K ih =>
    by_cases hc : exp (-(6 * 2 ^ (K + 1))) ≤ a
    · have : wt a (K + 1) = wt a K := by
        unfold wt; rw [sum_range_succ]
        have : ind a (6 * 2 ^ (K + 1)) = 1 := by unfold ind; simp only [hc, ite_true]
        rw [this]; ring
      rw [this]; exact ih
    · have h1 : (1 / 2 : ℝ) ^ (K + 1) ≤ wt a (K + 1) := by
        unfold wt
        refine le_add_of_nonneg_left (sum_nonneg fun k _ => ?_)
        exact mul_nonneg (by positivity) (ind_nonneg _ _)
      refine le_trans ?_ h1
      have h2 : (6 : ℝ) * 2 ^ (K + 1) < log a⁻¹ := by
        have h3 := log_lt_log ha (not_le.1 hc)
        rw [log_exp] at h3; rw [log_inv]; linarith
      have e : (1 / 2 : ℝ) ^ (K + 1) = 1 / 2 ^ (K + 1) := by rw [div_pow, one_pow]
      rw [e, div_le_div_iff₀ hs0 (by positivity)]
      linarith

lemma loss_le {a ρ : ℝ} (ha : 0 ≤ a) (h1 : ρ ≤ a)
    (h2 : ∀ K : ℝ, 0 < K → K < 1 → ρ ≤ a ^ 2 / K + 2 * a * (K + log 2 / log K⁻¹)) (K : ℕ) :
    ρ ≤ a * ind a 6 + 2 / 3 * (a * wt a K) := by
  have hw : 0 ≤ wt a K := by
    unfold wt
    exact add_nonneg (sum_nonneg fun k _ => mul_nonneg (by positivity) (ind_nonneg _ _))
      (by positivity)
  rcases ha.eq_or_lt with rfl | ha0
  · simpa using h1
  by_cases hc : exp (-6) ≤ a
  · have : ind a 6 = 1 := by unfold ind; simp only [hc, ite_true]
    rw [this]; have : 0 ≤ a * wt a K := by positivity
    linarith
  · have h3 := small_loss ha0 (not_le.1 hc) h2
    have h4 := wt_ge ha0 (not_le.1 hc) K
    have h5 : a * (4 / log a⁻¹) = 2 / 3 * (a * (6 / log a⁻¹)) := by ring
    have h6 := mul_le_mul_of_nonneg_left h4 ha
    have h7 : 0 ≤ a * ind a 6 := mul_nonneg ha (ind_nonneg _ _)
    linarith

/-- the sum of the losses -/
theorem sum_loss_lt (n : ℕ) (a ρ : ℕ → ℝ) (L d : ℝ) (hd : 1 ≤ d)
    (ha : ∀ i ∈ range n, 0 ≤ a i) (hsum : ∑ i ∈ range n, a i = L)
    (h1 : ∀ i ∈ range n, ρ i ≤ a i)
    (h2 : ∀ i ∈ range n, ∀ K : ℝ, 0 < K → K < 1 →
      ρ i ≤ a i ^ 2 / K + 2 * a i * (K + log 2 / log K⁻¹))
    (hS : ∀ S ⊆ range n, ∀ M : ℝ, d ≤ M → (S.card : ℝ) ≤ M →
      ∑ i ∈ S, a i ≤ d * (1 + log (M / d)))
    (hL : 3 * d ≤ L) :
    ∑ i ∈ range n, ρ i < 10 * (d * (1 + log (L / d))) := by
  have hd0 : 0 < d := by linarith
  have hL0 : 0 < L := by linarith
  set ℓ := 1 + log (L / d) with hℓ
  -- the entropy carried by the coordinates of large entropy
  have hG : ∀ t : ℝ, 0 ≤ t → ∑ i ∈ range n, a i * ind (a i) t ≤ d * (ℓ + t) := by
    intro t ht
    have e : ∑ i ∈ range n, a i * ind (a i) t =
        ∑ i ∈ (range n).filter (fun i => exp (-t) ≤ a i), a i := by
      rw [sum_filter]; refine sum_congr rfl fun i _ => ?_
      unfold ind; split_ifs <;> simp
    rw [e]
    have hM : d ≤ L * exp t := by
      have := one_le_exp ht
      nlinarith
    have hcard : (((range n).filter (fun i => exp (-t) ≤ a i)).card : ℝ) ≤ L * exp t := by
      have h3 : (((range n).filter (fun i => exp (-t) ≤ a i)).card : ℝ) * exp (-t) ≤ L := by
        rw [← nsmul_eq_mul, ← sum_const, ← hsum]
        refine le_trans (sum_le_sum fun i hi => (mem_filter.1 hi).2) ?_
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => ha i hi
      have := exp_pos t
      calc (((range n).filter (fun i => exp (-t) ≤ a i)).card : ℝ)
          = ((range n).filter (fun i => exp (-t) ≤ a i)).card * exp (-t) * exp t := by
            rw [mul_assoc, ← exp_add]; simp
        _ ≤ L * exp t := by gcongr
    refine (hS _ (filter_subset _ _) _ hM hcard).trans (le_of_eq ?_)
    rw [show L * exp t / d = L / d * exp t by ring, log_mul (by positivity) (exp_pos t).ne',
      log_exp, hℓ]
    ring
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (x := L / d) (y := (2 : ℝ))
    ((one_le_div hd0).2 (by linarith)) (by norm_num)
  set K := m + 1 with hK
  have hKL : (1 / 2 : ℝ) ^ K * L ≤ d := by
    have h3 : L < 2 ^ K * d := (div_lt_iff₀ hd0).1 hm2
    rw [div_pow, one_pow, one_div, inv_mul_le_iff₀ (by positivity)]
    exact h3.le
  have hKl : (K : ℝ) ≤ 3 / 2 * (ℓ - 1) + 1 := by
    have h3 := log_le_log (by positivity) hm1
    rw [log_pow] at h3
    have h4 := log_two_gt_d9
    have h5 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have : (K : ℝ) = m + 1 := by rw [hK]; push_cast; ring
    rw [this, hℓ]; nlinarith
  have hℓ2 : 2.05 < ℓ := by
    have h3 : exp 1.05 < 3 := by
      have h4 : exp 1.05 = exp 1 * exp 0.05 := by rw [← exp_add]; norm_num
      have h5 : exp (0.05 : ℝ) ≤ 1 / (1 - 0.05) := by
        have := one_sub_le_exp_neg (0.05 : ℝ)
        rw [exp_neg] at this
        rw [le_div_iff₀ (by norm_num)]
        have h6 := exp_pos (0.05 : ℝ)
        calc exp 0.05 * (1 - 0.05) ≤ exp 0.05 * (exp 0.05)⁻¹ := by gcongr
          _ = 1 := by field_simp
      have h7 := exp_one_lt_d9
      rw [h4]
      calc exp 1 * exp 0.05 ≤ 2.7182818286 * (1 / (1 - 0.05)) := by gcongr
        _ < 3 := by norm_num
    have h4 : 3 ≤ L / d := (le_div_iff₀ hd0).2 hL
    have h5 : 1.05 < log (L / d) := by
      rw [lt_log_iff_exp_lt (by positivity)]; linarith
    rw [hℓ]; linarith
  have hsumle : ∑ i ∈ range n, ρ i ≤ ∑ i ∈ range n, a i * ind (a i) 6 +
      2 / 3 * (∑ k ∈ range K, (1 / 2) ^ (k + 1) * (∑ i ∈ range n, a i * ind (a i) (6 * 2 ^ (k + 1)))
        + (1 / 2) ^ K * L) := by
    refine (sum_le_sum fun i hi => loss_le (ha i hi) (h1 i hi) (h2 i hi) K).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum]
    congr 2
    unfold wt
    simp only [mul_add, sum_add_distrib, mul_sum]
    rw [sum_comm, ← hsum, mul_sum]
    congr 1
    · refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring
    · refine sum_congr rfl fun i _ => by ring
  have hgeo : ∀ K : ℕ, ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
    intro K
    have : ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2) ^ K := by
      induction K with
      | zero => simp
      | succ K ih => rw [sum_range_succ, ih]; ring
    rw [this]; have : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
    linarith
  have hmid : ∑ k ∈ range K,
      (1 / 2 : ℝ) ^ (k + 1) * (∑ i ∈ range n, a i * ind (a i) (6 * 2 ^ (k + 1))) ≤
        d * ℓ + 6 * d * K := by
    calc _ ≤ ∑ k ∈ range K, ((1 / 2 : ℝ) ^ (k + 1) * (d * ℓ) + 6 * d) := by
          refine sum_le_sum fun k _ => ?_
          have h3 := mul_le_mul_of_nonneg_left (hG (6 * 2 ^ (k + 1)) (by positivity))
            (show (0 : ℝ) ≤ (1 / 2) ^ (k + 1) by positivity)
          refine h3.trans (le_of_eq ?_)
          have h4 : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
          calc (1 / 2 : ℝ) ^ (k + 1) * (d * (ℓ + 6 * 2 ^ (k + 1)))
              = (1 / 2 : ℝ) ^ (k + 1) * (d * ℓ) + 6 * d * ((1 / 2) ^ (k + 1) * 2 ^ (k + 1)) := by
                ring
            _ = _ := by rw [h4]; ring
      _ = (∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1)) * (d * ℓ) + 6 * d * K := by
          rw [sum_add_distrib, ← sum_mul]; simp; ring
      _ ≤ _ := by
          have : 0 < d * ℓ := mul_pos hd0 (by linarith)
          nlinarith [hgeo K]
  have h6 := hG 6 (by norm_num)
  have h7 : d * (K : ℝ) ≤ d * (3 / 2 * (ℓ - 1) + 1) := mul_le_mul_of_nonneg_left hKl hd0.le
  have h8 : d * 2.05 < d * ℓ := mul_lt_mul_of_pos_left hℓ2 hd0
  nlinarith

end UCV
