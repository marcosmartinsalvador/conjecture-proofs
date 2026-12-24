import conjectures.union_closed_loglog.Total
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The bound on the sum of the squares of the average roots: `O(q log (q + 1))` when there is no matching of size `q + 1`. -/

namespace UCL
open Finset Real

variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
/-- the `θ`-quantile -/
lemma exists_quantile {A : Finset ι} (hA : A.Nonempty) (f : ι → ℝ) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1 / 2)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 / 2 ∧ θ * A.card ≤ (A.filter fun x => s ≤ f x).card ∧
      ((A.filter fun x => s < f x).card : ℝ) ≤ θ * A.card := by
  classical
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  set T := A.filter fun y => θ * A.card ≤ (A.filter fun x => f y ≤ f x).card with hT
  have hTn : T.Nonempty := by
    obtain ⟨y, hy, hmin⟩ := exists_min_image A f hA
    refine ⟨y, mem_filter.2 ⟨hy, ?_⟩⟩
    rw [filter_true_of_mem hmin]; nlinarith
  obtain ⟨y, hy, hmax⟩ := exists_max_image T f hTn
  refine ⟨f y, h0 y, h1 y, (mem_filter.1 hy).2, ?_⟩
  by_contra hcon
  push Not at hcon
  have hne : (A.filter fun x => f y < f x).Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < (A.filter fun x => f y < f x).card := lt_trans (by positivity) hcon
    exact_mod_cast this
  obtain ⟨z, hz, hmin⟩ := exists_min_image _ f hne
  obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
  have h3 : z ∈ T := by
    refine mem_filter.2 ⟨hz1, hcon.le.trans ?_⟩
    exact_mod_cast card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, hmin x hx⟩
  linarith [hmax z h3]

lemma sum_weights (N : ℕ) : ∑ k ∈ range N, (2 / 3 : ℝ) ^ k * (k + 3) = 15 - (2 / 3) ^ N * (3 * N + 15) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

lemma sum_geo34 (N : ℕ) : ∑ k ∈ range N, (3 / 4 : ℝ) ^ k = 4 - 4 * (3 / 4) ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; ring

theorem hits_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ι : Type) [DecidableEq ι] (A : Finset ι) (X : ι → ℕ → Bool) (n q : ℕ),
    1 ≤ q → A.Nonempty →
    (∀ (s : Fin (q + 1) → ℕ) (y : Fin (q + 1) → ι), (∀ j, s j < n) → (∀ j, y j ∈ A) →
      ¬ ∀ j k, (X (y j) (s k) = true ↔ j = k)) →
    ∑ i ∈ range n, (cw A X i) ^ 2 ≤ K * (q * log (q + 1)) := by
  refine ⟨16800, by norm_num, fun ι _ A X n q hq hA hM => ?_⟩
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : log 2 ≤ log ((q : ℝ) + 1) := log_le_log (by norm_num) (by linarith)
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hθ : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ (k + 1) := fun k => by positivity
  have hθ1 : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  have hex := fun (i k : ℕ) => exists_quantile hA (w A X i) (w_nonneg' i) (w_le_half i) (hθ k) (hθ1 k)
  choose t ht0 ht2 htA htB using hex
  obtain ⟨N, hN⟩ : ∃ N, N = A.card := ⟨_, rfl⟩
  -- the average root
  have hc : ∀ i, cw A X i ≤ ∑ k ∈ range (N + 1), (1 / 2 : ℝ) ^ k * √(t i k) := by
    intro i
    have h1 : ∀ x ∈ A, √(w A X i x) ≤ √(t i 0) + ∑ k ∈ range N, if t i k < w A X i x then √(t i (k + 1)) else 0 := by
      intro x hx
      have h2 : ∃ k, w A X i x ≤ t i k := by
        refine ⟨N, ?_⟩
        by_contra hcon
        have h3 : 0 < (A.filter fun x => t i N < w A X i x).card :=
          card_pos.2 ⟨x, mem_filter.2 ⟨hx, not_le.1 hcon⟩⟩
        have h4 : (1 : ℝ) ≤ (A.filter fun x => t i N < w A X i x).card := by exact_mod_cast h3
        have h5 := htB i N
        have h6 : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
        have h7 : (1 / 2 : ℝ) ^ (N + 1) * 2 ^ N = 1 / 2 := by
          rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
        rw [← hN] at h5
        have := mul_lt_mul_of_pos_left h6 (hθ N)
        linarith
      have h3 : ∀ k ∈ range N, 0 ≤ if t i k < w A X i x then √(t i (k + 1)) else 0 := fun k _ => by
        split_ifs <;> positivity
      classical
      rcases Nat.eq_zero_or_pos (Nat.find h2) with h4 | h4
      · have h5 := Nat.find_spec h2
        rw [h4] at h5
        have := sqrt_le_sqrt h5
        linarith [sum_nonneg h3]
      · obtain ⟨j, hj⟩ : ∃ j, Nat.find h2 = j + 1 := ⟨Nat.find h2 - 1, by omega⟩
        have h5 := Nat.find_spec h2
        rw [hj] at h5
        have h6 : t i j < w A X i x := not_le.1 (Nat.find_min h2 (by omega))
        have h7 : j < N := by
          by_contra hcon
          have h8 : 0 < (A.filter fun x => t i j < w A X i x).card :=
            card_pos.2 ⟨x, mem_filter.2 ⟨hx, h6⟩⟩
          have h9 : (1 : ℝ) ≤ (A.filter fun x => t i j < w A X i x).card := by exact_mod_cast h8
          have h10 := htB i j
          have h11 : (N : ℝ) < 2 ^ j := by
            exact_mod_cast lt_of_le_of_lt (not_lt.1 hcon) Nat.lt_two_pow_self
          have h12 : (1 / 2 : ℝ) ^ (j + 1) * 2 ^ j = 1 / 2 := by
            rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
          rw [← hN] at h10
          have := mul_lt_mul_of_pos_left h11 (hθ j)
          linarith
        have h8 := single_le_sum h3 (mem_range.2 h7)
        rw [ite_eq_left h6] at h8
        have := sqrt_le_sqrt h5
        linarith [sqrt_nonneg (t i 0)]
    unfold cw
    rw [div_le_iff₀ hA0]
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm, sum_range_succ', pow_zero, one_mul, add_mul,
      add_comm, mul_comm (A.card : ℝ)]
    refine add_le_add ?_ le_rfl
    rw [sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right (htB i k) (sqrt_nonneg (t i (k + 1)))
    linarith
  -- one threshold
  have hm : ∀ k : ℕ, ∑ i ∈ range n, t i k ≤ 280 * (q * log (q + 1)) * (2 ^ k * (k + 3)) := by
    intro k
    have e : ∑ i ∈ range n, t i k = ∑ i ∈ (range n).filter (fun i => 0 < t i k), t i k := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · exact le_antisymm (not_lt.1 h) (ht0 i k)
    rw [e]
    refine (total_le (S := (range n).filter (fun i => 0 < t i k)) (t := fun i => t i k) hq hA hM (hθ k) (hθ1 k)
      (fun i hi => mem_range.1 (mem_filter.1 hi).1) (fun i hi => (mem_filter.1 hi).2) (fun i _ => ht2 i k)
      (fun i _ => htA i k)).trans ?_
    have e1 : (q : ℝ) / (1 / 2) ^ (k + 1) = 2 * (q * 2 ^ k) := by
      rw [one_div, inv_pow, div_inv_eq_mul, pow_succ]; ring
    have e2 : log (2 / (1 / 2 : ℝ) ^ (k + 1)) = (k + 2) * log 2 := by
      rw [one_div, inv_pow, div_inv_eq_mul, ← pow_succ', log_pow]; push_cast; ring
    rw [e1, e2]
    have e3 : log ((q : ℝ) + 1) + (k + 2) * log 2 ≤ (k + 3) * log (q + 1) := by
      have : ((k : ℝ) + 2) * log 2 ≤ (k + 2) * log (q + 1) := mul_le_mul_of_nonneg_left hlq (by positivity)
      linarith
    calc _ ≤ 140 * (2 * (q * 2 ^ k) * ((k + 3) * log ((q : ℝ) + 1))) := by gcongr
      _ = _ := by ring
  -- adding up
  have hsq : ∀ i, (cw A X i) ^ 2 ≤ 4 * ∑ k ∈ range (N + 1), (1 / 3 : ℝ) ^ k * t i k := by
    intro i
    have h1 : 0 ≤ cw A X i := by unfold cw; positivity
    refine (pow_le_pow_left₀ h1 (hc i) 2).trans ?_
    refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (range (N + 1)) (f := fun k => (3 / 4 : ℝ) ^ k)
      (g := fun k => (1 / 3 : ℝ) ^ k * t i k) (fun k _ => by positivity)
      (fun k _ => mul_nonneg (by positivity) (ht0 i k)) (fun k _ => ?_)).trans ?_
    · refine le_of_eq ?_; rw [mul_pow, sq_sqrt (ht0 i k), ← mul_assoc, ← mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    · refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun k _ => mul_nonneg (by positivity) (ht0 i k))
      rw [sum_geo34]
      have : (0 : ℝ) ≤ (3 / 4) ^ (N + 1) := by positivity
      linarith
  have hZ : 0 ≤ (q : ℝ) * log (q + 1) := mul_nonneg (by linarith) (by linarith)
  calc ∑ i ∈ range n, (cw A X i) ^ 2 ≤ ∑ i ∈ range n, 4 * ∑ k ∈ range (N + 1), (1 / 3 : ℝ) ^ k * t i k :=
        sum_le_sum fun i _ => hsq i
    _ = 4 * ∑ k ∈ range (N + 1), (1 / 3 : ℝ) ^ k * ∑ i ∈ range n, t i k := by
        rw [← mul_sum, sum_comm]; simp only [mul_sum]
    _ ≤ 4 * ∑ k ∈ range (N + 1), (1 / 3 : ℝ) ^ k * (280 * (q * log (q + 1)) * (2 ^ k * (k + 3))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_left (hm k) (by positivity)
    _ = 1120 * (q * log (q + 1)) * ∑ k ∈ range (N + 1), (2 / 3 : ℝ) ^ k * (k + 3) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        have : (2 / 3 : ℝ) ^ k = (1 / 3) ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
        rw [this]; ring
    _ ≤ 1120 * (q * log (q + 1)) * 15 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sum_weights]
        have : (0 : ℝ) ≤ (2 / 3) ^ (N + 1) * (3 * ((N + 1 : ℕ) : ℝ) + 15) := by positivity
        linarith
    _ = _ := by ring

end UCL
