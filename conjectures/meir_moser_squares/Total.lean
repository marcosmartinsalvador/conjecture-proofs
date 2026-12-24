import conjectures.meir_moser_squares.Sums
import conjectures.meir_moser_squares.Stage

/-!
**All stages together** add at most `0.8426 + 0.1065` to the load of a bin, and only `0.1065` to a bin below `267000`.
-/

namespace MeirMoser

open Finset

theorem win_zero {q q' K : ℕ} (hq : 2 ^ 15 ≤ q) (hqq : q < q') (hK1 : 20 ≤ K) (hK : K ≤ 267000) : win q q' K = 0 := by
  have hb : 60.2 / 2 ^ 48 ≤ b (K - 3) := by
    refine le_trans ?_ (b_anti (show 1 ≤ K - 3 by omega) (show K - 3 ≤ 266997 by omega))
    norm_num [b]
  have key : ∀ k : ℕ, 2 ^ 15 ≤ k → ¬ b (K - 3) < 245760 / ((k : ℝ) - 19) ^ 4 := fun k hk h => by
    have hk' : (32768 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (32749 : ℝ) ^ 4 ≤ ((k : ℝ) - 19) ^ 4 := by gcongr; linarith
    have h2 : 245760 / ((k : ℝ) - 19) ^ 4 ≤ 245760 / (32749 : ℝ) ^ 4 := by gcongr
    have h3 : (245760 : ℝ) / 32749 ^ 4 < 60.2 / 2 ^ 48 := by norm_num
    linarith
  have hg : ∀ k : ℕ, 2 ^ 15 ≤ k → gk k K = 0 := fun k hk => by
    unfold gk; exact ite_eq_right fun h => key k hk h.2
  unfold win
  rw [ite_eq_right fun h => key q hq h.2, sum_eq_zero fun k hk => hg k (hq.trans (mem_Ico.1 hk).1), hg q hq]
  rw [hg (q' - 1) (by omega)]; norm_num

theorem sum_stages (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range n, ∑ k ∈ Ico (q i) (q (i + 1)), f k = ∑ k ∈ Ico (q 0) (q n), f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_Ico_consecutive _ (q_mono (Nat.zero_le n)) (q_mono (Nat.le_succ n))]

theorem q_shift (i : ℕ) : (q (i + 1) : ℝ) ≤ 1.0000306 * ((q (i + 1) - 1 : ℕ) : ℝ) := by
  have := q_ge (i + 1)
  have h : (32768 : ℝ) ≤ q (i + 1) := by exact_mod_cast this
  rw [Nat.cast_sub (by omega)]; push_cast; linarith

/-- The window, with `s ^ 4 = (K - 19) ^ 3`. -/
theorem gk_le' {k K : ℕ} {s : ℝ} (hk : 2 ^ 15 ≤ k) (hK : 267000 ≤ K) (hs : 0 < s) (hs4 : s ^ 4 = ((K : ℝ) - 19) ^ 3) :
    ((K : ℝ) - 4) / 48 * gk k K ≤ if 9 * s ^ 4 < (k : ℝ) ^ 4 ∧ (k : ℝ) ^ 4 ≤ 60.16 * s ^ 4 then 1.01064 * (k : ℝ) ^ 3 / s ^ 4 else 0 := by
  have h := gk_le hk (show 266000 ≤ K by omega)
  rw [← hs4] at h
  refine h.trans ?_
  split_ifs with hc
  · have hK' : (267000 : ℝ) ≤ K := by exact_mod_cast hK
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (K : ℝ) - 19 := ⟨_, rfl⟩
    rw [← hY] at hs4 ⊢
    have hY1 : 266981 ≤ Y := by linarith
    have hY0 : 0 < Y := by linarith
    have hk0 : (0 : ℝ) < k := by have : (32768 : ℝ) ≤ k := by exact_mod_cast hk
                                 linarith
    have h1 : 27 * 516 * Y ^ 4 ≤ (k : ℝ) ^ 6 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h2 : (9 * s ^ 4) ^ 3 ≤ ((k : ℝ) ^ 4) ^ 3 := pow_le_pow_left₀ (by positivity) hc.1.le 3
      rw [hs4] at h2
      have h3 : (27 * 516 * Y ^ 4) ^ 2 = 729 * 266256 * Y ^ 8 := by ring
      have h4 : 266256 * Y ^ 8 ≤ Y * Y ^ 8 := by gcongr; linarith
      calc _ = 729 * 266256 * Y ^ 8 := h3
        _ ≤ 729 * (Y * Y ^ 8) := by linarith
        _ = (9 * Y ^ 3) ^ 3 := by ring
        _ ≤ _ := h2
        _ = _ := by ring
    have h5 : 85.5 * (Y / (k : ℝ) ^ 3) ≤ 0.00614 * ((k : ℝ) ^ 3 / s ^ 4) := by
      rw [hs4, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc _ ≤ 1.0045 * ((k : ℝ) ^ 3 / s ^ 4) + 0.00614 * ((k : ℝ) ^ 3 / s ^ 4) := by linarith
      _ = _ := by ring
  · exact le_rfl

theorem fourth_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) : a ≤ b := le_of_pow_le_pow_left₀ (by norm_num) hb h

/-- All windows for one late bin. -/
theorem win_sum {K : ℕ} (hK : 267000 ≤ K) (n : ℕ) : ∑ i ∈ range n, ((K : ℝ) - 4) / 48 * win (q i) (q (i + 1)) K ≤ 0.8426 := by
  have hK' : (267000 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (K : ℝ) - 19 := ⟨_, rfl⟩
  have hY1 : 266981 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  obtain ⟨s, hs, hs4⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 4 = Y ^ 3 := by
    refine ⟨√(√(Y ^ 3)), by positivity, ?_⟩
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hs4' : s ^ 4 = ((K : ℝ) - 19) ^ 3 := by rw [hs4, hY]
  have hs1 : 11745 ≤ s := by
    refine fourth_le hs.le ?_
    rw [hs4]
    calc (11745 : ℝ) ^ 4 ≤ 266981 ^ 3 := by norm_num
      _ ≤ Y ^ 3 := by gcongr
  have hf : 0 ≤ ((K : ℝ) - 4) / 48 := div_nonneg (by linarith) (by norm_num)
  -- the bins one by one
  have A : ∑ i ∈ range n, ((K : ℝ) - 4) / 48 * ∑ k ∈ Ico (q i) (q (i + 1)), gk k K ≤
      1.01064 / s ^ 4 * (max (60.168 * s ^ 4 - max (9 * s ^ 4) (32768 ^ 4)) 0 / 4) := by
    have e1 : ∑ i ∈ range n, ((K : ℝ) - 4) / 48 * ∑ k ∈ Ico (q i) (q (i + 1)), gk k K = ∑ k ∈ Ico (2 ^ 15) (q n), ((K : ℝ) - 4) / 48 * gk k K := by
      rw [← mul_sum, ← mul_sum, sum_stages, show q 0 = 2 ^ 15 from rfl]
    rw [e1]
    refine (sum_le_sum fun k hk => gk_le' (mem_Ico.1 hk).1 hK hs hs4').trans ?_
    have e2 : ∀ k : ℕ, (if 9 * s ^ 4 < (k : ℝ) ^ 4 ∧ (k : ℝ) ^ 4 ≤ 60.16 * s ^ 4 then 1.01064 * (k : ℝ) ^ 3 / s ^ 4 else 0) =
        1.01064 / s ^ 4 * (if 9 * s ^ 4 < (k : ℝ) ^ 4 ∧ (k : ℝ) ^ 4 ≤ 60.16 * s ^ 4 then (k : ℝ) ^ 3 else 0) := fun k => by
      split_ifs <;> ring
    simp only [e2]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine sum_window_cubes n (fun k : ℕ => 9 * s ^ 4 < (k : ℝ) ^ 4 ∧ (k : ℝ) ^ 4 ≤ 60.16 * s ^ 4) fun k hk hc => ⟨max_le hc.1.le ?_, ?_⟩
    · have : (32768 : ℝ) ≤ k := by exact_mod_cast hk
      gcongr
    · have h1 : (32768 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : ((k : ℝ) + 1) ^ 4 ≤ (1.0000306 * k) ^ 4 := by gcongr; linarith
      have h3 : (0 : ℝ) < k := by linarith
      have h4 : (1.0000306 * (k : ℝ)) ^ 4 = 1.0000306 ^ 4 * (k : ℝ) ^ 4 := by ring
      have h5 : 1.0000306 ^ 4 * (k : ℝ) ^ 4 ≤ 1.0000306 ^ 4 * (60.16 * s ^ 4) := mul_le_mul_of_nonneg_left hc.2 (by norm_num)
      have h6 : 1.0000306 ^ 4 * (60.16 * s ^ 4) ≤ 60.168 * s ^ 4 := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
  -- the two ends of each stage
  have edge : ∀ k : ℕ, 2 ^ 15 ≤ k → ((K : ℝ) - 4) / 48 * gk k K ≤ 1.01064 / s ^ 4 * (if (k : ℝ) ^ 3 ≤ 21.605 * s ^ 3 then (k : ℝ) ^ 3 else 0) := fun k hk => by
    refine (gk_le' hk hK hs hs4').trans ?_
    split_ifs with h1 h2 h2
    · exact le_of_eq (by ring)
    · exfalso; apply h2
      have h3 : (k : ℝ) ≤ 2.7851 * s := fourth_le (by positivity) (by have := h1.2; have := pow_pos hs 4; nlinarith)
      calc (k : ℝ) ^ 3 ≤ (2.7851 * s) ^ 3 := by gcongr
        _ ≤ _ := by have := pow_pos hs 3; nlinarith
    · positivity
    · simp
  have B1 : ∑ i ∈ range n, ((K : ℝ) - 4) / 48 * gk (q i) K ≤ 1.01064 / s ^ 4 * (9.013 * (21.605 * s ^ 3)) := by
    refine (sum_le_sum fun i _ => edge _ (q_ge i)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_cubes (by positivity) n) (by positivity)
  have B2 : ∑ i ∈ range n, ((K : ℝ) - 4) / 48 * gk (q (i + 1) - 1) K ≤ 1.01064 / s ^ 4 * (9.013 * (21.61 * s ^ 3)) := by
    have h1 : ∀ i, ((K : ℝ) - 4) / 48 * gk (q (i + 1) - 1) K ≤ 1.01064 / s ^ 4 * (if (q (i + 1) : ℝ) ^ 3 ≤ 21.61 * s ^ 3 then (q (i + 1) : ℝ) ^ 3 else 0) := fun i => by
      refine (edge _ (by have := q_lt i; have := q_ge i; omega)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have a1 := q_shift i
      have a2 : ((q (i + 1) - 1 : ℕ) : ℝ) ≤ q (i + 1) := by exact_mod_cast Nat.sub_le _ _
      have a3 : ((q (i + 1) - 1 : ℕ) : ℝ) ^ 3 ≤ (q (i + 1) : ℝ) ^ 3 := by gcongr
      split_ifs with c1 c2 c2
      · exact a3
      · exfalso; apply c2
        calc (q (i + 1) : ℝ) ^ 3 ≤ (1.0000306 * ((q (i + 1) - 1 : ℕ) : ℝ)) ^ 3 := by gcongr
          _ = 1.0000306 ^ 3 * ((q (i + 1) - 1 : ℕ) : ℝ) ^ 3 := by ring
          _ ≤ 1.0000306 ^ 3 * (21.605 * s ^ 3) := by gcongr
          _ ≤ _ := by have := pow_pos hs 3; nlinarith
      · positivity
      · exact le_rfl
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (sum_cubes (B := 21.61 * s ^ 3) (by positivity) (n + 1))
    rw [sum_range_succ' _ n]
    have : 0 ≤ (if (q 0 : ℝ) ^ 3 ≤ 21.61 * s ^ 3 then (q 0 : ℝ) ^ 3 else 0) := by positivity
    linarith
  -- the labels whose own bin may differ
  have C : ∑ i ∈ range n, ((K : ℝ) - 4) / 48 *
      (if 36864 / (q (i + 1) : ℝ) ^ 4 < b (K - 19) ∧ b (K - 3) < 245760 / ((q i : ℝ) - 19) ^ 4 then 800 * b (q i) else 0) ≤
      68271 * Y * (9.01 * (0.21654 / s ^ 3)) := by
    have h1 : ∀ i, ((K : ℝ) - 4) / 48 *
        (if 36864 / (q (i + 1) : ℝ) ^ 4 < b (K - 19) ∧ b (K - 3) < 245760 / ((q i : ℝ) - 19) ^ 4 then 800 * b (q i) else 0) ≤
        68271 * Y * (if 1 / (q i : ℝ) ^ 3 ≤ 0.21654 / s ^ 3 then 1 / (q i : ℝ) ^ 3 else 0) := fun i => by
      obtain ⟨r1, r2, r3⟩ := q_real i
      have r0 : (0 : ℝ) < q i := by linarith
      have r4 : (0 : ℝ) < q (i + 1) := by linarith
      split_ifs with c1 c2 c2
      · rw [b, show (K : ℝ) - 4 = Y + 15 by linarith]
        calc _ = 68266.66666666667 * (Y + 15) * (1 / (q i : ℝ) ^ 3) - 0.00000000000333333 * 0 - (68266.66666666667 - 800 * 4096 / 48) * (Y + 15) * (1 / (q i : ℝ) ^ 3) := by ring
          _ ≤ 68266.66666666667 * (Y + 15) * (1 / (q i : ℝ) ^ 3) := by
              have : 0 ≤ (68266.66666666667 - 800 * 4096 / 48) * (Y + 15) * (1 / (q i : ℝ) ^ 3) := by
                have : (0 : ℝ) ≤ 68266.66666666667 - 800 * 4096 / 48 := by norm_num
                positivity
              linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exfalso; apply c2
        have c3 := c1.1
        rw [b, Nat.cast_sub (by omega)] at c3
        push_cast at c3
        rw [← hs4', div_lt_div_iff₀ (by positivity) (by positivity)] at c3
        have c4 : 1.732 * s ≤ q (i + 1) := fourth_le r4.le (by have := pow_pos hs 4; nlinarith)
        have c5 : 1.6653 * s ≤ q i := by linarith
        have c6 : (1.6653 * s) ^ 3 ≤ (q i : ℝ) ^ 3 := by gcongr
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h7 := pow_pos hs 3
        have h8 : (1.6653 * s) ^ 3 = 1.6653 ^ 3 * s ^ 3 := by ring
        rw [h8] at c6
        nlinarith
      · rw [mul_zero]; positivity
      · simp
    refine (sum_le_sum fun i _ => h1 i).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_cubes (by positivity) n) (by positivity)
  have hYs : 516.7 * Y ≤ s ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (516.7 * Y) ^ 2 = 516.7 ^ 2 * Y ^ 2 := by ring
      _ ≤ Y * Y ^ 2 := by gcongr; linarith
      _ = s ^ 4 := by rw [hs4]; ring
      _ = _ := by ring
  have e : ∑ i ∈ range n, ((K : ℝ) - 4) / 48 * win (q i) (q (i + 1)) K =
      (∑ i ∈ range n, ((K : ℝ) - 4) / 48 * ∑ k ∈ Ico (q i) (q (i + 1)), gk k K) / 16 + ∑ i ∈ range n, ((K : ℝ) - 4) / 48 * gk (q i) K +
      ∑ i ∈ range n, ((K : ℝ) - 4) / 48 * gk (q (i + 1) - 1) K + ∑ i ∈ range n, ((K : ℝ) - 4) / 48 *
      (if 36864 / (q (i + 1) : ℝ) ^ 4 < b (K - 19) ∧ b (K - 3) < 245760 / ((q i : ℝ) - 19) ^ 4 then 800 * b (q i) else 0) := by
    rw [sum_div, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [win]; ring
  rw [e]
  -- in units of `x = 32768 / s`
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 32768 / s := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 2.79 := by rw [hx, div_le_iff₀ hs]; linarith
  have hxs : x * s = 32768 := by rw [hx]; field_simp
  have E1 : 1.01064 / s ^ 4 * (9.013 * (21.605 * s ^ 3)) + 1.01064 / s ^ 4 * (9.013 * (21.61 * s ^ 3)) ≤ 393.65 / 32768 * x := by
    have : 1.01064 / s ^ 4 * (9.013 * (21.605 * s ^ 3)) + 1.01064 / s ^ 4 * (9.013 * (21.61 * s ^ 3)) = 1.01064 * 9.013 * 43.215 / 32768 * x := by
      rw [hx]; field_simp; norm_num
    rw [this]; gcongr; norm_num
  have E2 : 68271 * Y * (9.01 * (0.21654 / s ^ 3)) ≤ 257.8 / 32768 * x := by
    have h1 : 68271 * Y * (9.01 * (0.21654 / s ^ 3)) ≤ 68271 * (s ^ 2 / 516.7) * (9.01 * (0.21654 / s ^ 3)) := by
      gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
    have h2 : 68271 * (s ^ 2 / 516.7) * (9.01 * (0.21654 / s ^ 3)) = 68271 / 516.7 * 9.01 * 0.21654 / 32768 * x := by
      rw [hx]; field_simp
    rw [h2] at h1
    refine h1.trans ?_
    gcongr; norm_num
  have E3 : 1.01064 / s ^ 4 * (max (60.168 * s ^ 4 - max (9 * s ^ 4) (32768 ^ 4)) 0 / 4) = 1.01064 / 4 * max (60.168 - max 9 (x ^ 4)) 0 := by
    have h1 : (32768 : ℝ) ^ 4 = x ^ 4 * s ^ 4 := by rw [← hxs]; ring
    have h2 : 60.168 * s ^ 4 - max (9 * s ^ 4) (x ^ 4 * s ^ 4) = (60.168 - max 9 (x ^ 4)) * s ^ 4 := by
      rw [← max_mul_of_nonneg _ _ (by positivity)]; ring
    have h3 : max ((60.168 - max 9 (x ^ 4)) * s ^ 4) 0 = max (60.168 - max 9 (x ^ 4)) 0 * s ^ 4 := by
      conv_lhs => rw [← zero_mul (s ^ 4)]
      rw [← max_mul_of_nonneg _ _ (by positivity)]
    rw [h1, h2, h3]; field_simp
  rw [E3] at A
  have F : 1.01064 / 4 * max (60.168 - max 9 (x ^ 4)) 0 / 16 + 651.45 / 32768 * x ≤ 0.8426 := by
    rcases le_total x 1.7321 with h | h
    · have h1 : max (60.168 - max 9 (x ^ 4)) 0 ≤ 51.168 := max_le (by have := le_max_left 9 (x ^ 4); linarith) (by norm_num)
      linarith
    · have h1 : 9 + 20.7 * (x - 1.7321) ≤ x ^ 4 := by
        have : (0 : ℝ) ≤ x - 1.7321 := by linarith
        nlinarith [mul_nonneg this this, pow_nonneg hx0.le 2, pow_nonneg hx0.le 3, mul_nonneg this (pow_nonneg hx0.le 2)]
      have h2 : max (60.168 - max 9 (x ^ 4)) 0 ≤ 51.168 - 20.7 * (x - 1.7321) :=
        max_le (by have := le_max_right 9 (x ^ 4); linarith) (by linarith)
      linarith
  linarith

end MeirMoser
