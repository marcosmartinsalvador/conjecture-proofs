import conjectures.robot_wall_problem.Choice

/-! The parameters for the explicit bound. -/

namespace RobotWall

theorem exists_params_explicit {n : ℝ} (hn : 16 ≤ n) : ∃ P : Top, P.n = n ∧
    97 * (aa P.κ P.K P.L * bb P.κ P.L) ≤
      Real.exp (149 * √(Real.log n * Real.log (Real.log n))) := by
  have hn0 : 0 < n := by linarith
  set l : ℝ := Real.log n with hl
  set m : ℝ := Real.log l with hm
  set t : ℝ := √(l * m) with ht
  -- `exp 1 ≤ l` and `1 ≤ m`
  have hle : Real.exp 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le hn0]
    have h1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have h2 : Real.exp (Real.exp 1) ≤ Real.exp (11 / 4) := by
      rw [Real.exp_le_exp]; linarith
    have h3 : Real.exp (11 / 4) ^ 4 = Real.exp 1 ^ 11 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp 1 ^ 11 ≤ 2.7182818286 ^ 11 := by gcongr
    have h5 : Real.exp (11 / 4) ≤ 16 := by
      by_contra hc
      push Not at hc
      have h6 : (16 : ℝ) ^ 4 < Real.exp (11 / 4) ^ 4 := by gcongr
      have h7 : (2.7182818286 : ℝ) ^ 11 < 16 ^ 4 := by norm_num
      rw [h3] at h6
      linarith
    linarith
  have hl1 : 1 ≤ l := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hl0 : 0 < l := by linarith
  have hm1 : 1 ≤ m := by rw [hm, Real.le_log_iff_exp_le hl0]; exact hle
  have hml : m ≤ l := (Real.log_le_sub_one_of_pos hl0).trans (by linarith)
  have hm0 : 0 < m := by linarith
  have ht2 : t * t = l * m := Real.mul_self_sqrt (by positivity)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : 1 ≤ t := by nlinarith
  have htl : t ≤ l := by
    by_contra hc
    push Not at hc
    nlinarith
  -- the number of levels
  set d : ℕ := ⌈l / t⌉₊ with hd
  have hd1 : l / t ≤ d := Nat.le_ceil _
  have hlt : 1 ≤ l / t := (one_le_div (by linarith)).2 htl
  have hd2 : (d : ℝ) ≤ l / t + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  set L : ℕ := d + 2 with hL
  have hLt : (L : ℝ) * m ≤ 4 * t := by
    have h1 : (L : ℝ) ≤ 4 * (l / t) := by rw [hL]; push_cast; linarith
    have h2 : l / t * m = t := by
      rw [div_mul_eq_mul_div, ← ht2]; field_simp
    calc (L : ℝ) * m ≤ 4 * (l / t) * m := by gcongr
      _ = 4 * t := by rw [mul_assoc, h2]
  have hdt : l ≤ d * t := by
    rwa [div_le_iff₀ (by linarith)] at hd1
  -- the number of window levels
  set K : ℕ := ⌈Real.logb 2 n⌉₊ with hK
  have hnK : n ≤ 2 ^ K := by
    have h1 : Real.logb 2 n ≤ K := Nat.le_ceil _
    have := (Real.logb_le_iff_le_rpow (by norm_num) hn0).1 h1
    rwa [Real.rpow_natCast] at this
  have hK1 : 2 * ((K : ℝ) + 1) ≤ Real.exp (4 * m) := by
    have h0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by linarith)
    have h1 : (K : ℝ) ≤ Real.logb 2 n + 1 := (Nat.ceil_lt_add_one h0).le
    have h2 : Real.logb 2 n ≤ 2 * l := by
      unfold Real.logb
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_gt_d9
      nlinarith
    have h3 : Real.exp (4 * m) = l ^ 4 := by
      rw [show 4 * m = ((4 : ℕ) : ℝ) * m by norm_num, Real.exp_nat_mul, hm, Real.exp_log hl0]
    have h4 : (2 : ℝ) ≤ l := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [h3]
    have h5 : 8 * l ≤ l ^ 4 := by
      have : (8 : ℝ) ≤ l ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ l ^ 3 := by gcongr
      calc 8 * l ≤ l ^ 3 * l := by gcongr
        _ = l ^ 4 := by ring
    linarith
  have hKL : (2 * ((K : ℝ) + 1)) ^ L ≤ Real.exp (16 * t) := by
    calc (2 * ((K : ℝ) + 1)) ^ L ≤ Real.exp (4 * m) ^ L := by gcongr
      _ = Real.exp (4 * (L * m)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (16 * t) := by rw [Real.exp_le_exp]; linarith
  -- the number of cells
  set κ : ℕ := ⌈Real.exp (22 * t)⌉₊ with hκ
  have hκ1 : Real.exp (22 * t) ≤ κ := Nat.le_ceil _
  have hκ2 : (κ : ℝ) ≤ Real.exp (23 * t) := by
    have h1 : (κ : ℝ) ≤ Real.exp (22 * t) + 1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    have h2 : 1 ≤ Real.exp (22 * t) := Real.one_le_exp (by positivity)
    have h3 : (2 : ℝ) ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc (κ : ℝ) ≤ Real.exp (22 * t) * 2 := by linarith
      _ ≤ Real.exp (22 * t) * Real.exp t := by gcongr
      _ = Real.exp (23 * t) := by rw [← Real.exp_add]; congr 1; ring
  have hκr : (1 : ℝ) ≤ κ := (Real.one_le_exp (by positivity)).trans hκ1
  have hκ0 : 1 ≤ κ := by exact_mod_cast hκr
  have h96 : (96 : ℝ) ≤ Real.exp (5 * t) := by
    have h1 : (2.7 : ℝ) ≤ Real.exp t :=
      (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.2 ht1)
    calc (96 : ℝ) ≤ 2.7 ^ 5 := by norm_num
      _ ≤ Real.exp t ^ 5 := by gcongr
      _ = Real.exp (5 * t) := by rw [← Real.exp_nat_mul]; norm_num
  have hd3 : 96 * Real.exp (16 * t) * n ≤ (κ : ℝ) ^ d := by
    calc 96 * Real.exp (16 * t) * n ≤ Real.exp (5 * t) * Real.exp (16 * t) * Real.exp l := by
          rw [hl, Real.exp_log hn0]; gcongr
      _ = Real.exp (21 * t + l) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (d * (22 * t)) := by
          rw [Real.exp_le_exp]; linarith
      _ = Real.exp (22 * t) ^ d := by rw [Real.exp_nat_mul]
      _ ≤ _ := by gcongr
  have haa := aa_le hκ0 K L
  have hbb := bb_le hκ0 L
  have haa1 := aa_ge κ K L
  have hbb1 := bb_ge κ L
  have haa2 : aa κ K L ≤ 6 * (κ : ℝ) ^ 2 * Real.exp (16 * t) := by
    refine (by linarith : aa κ K L ≤ 6 * (κ : ℝ) ^ 2 * (2 * ((K : ℝ) + 1)) ^ L).trans ?_
    gcongr
  have hbig : 16 * aa κ K L * n ≤ (κ : ℝ) ^ L := by
    calc 16 * aa κ K L * n ≤ 16 * (6 * (κ : ℝ) ^ 2 * Real.exp (16 * t)) * n := by gcongr
      _ = (κ : ℝ) ^ 2 * (96 * Real.exp (16 * t) * n) := by ring
      _ ≤ (κ : ℝ) ^ 2 * (κ : ℝ) ^ d := by gcongr
      _ = (κ : ℝ) ^ L := by rw [hL]; ring
  refine ⟨{ n := n, κ := κ, K := K, L := L, n1 := by linarith, κ1 := hκ0, nK := hnK, big := hbig },
    rfl, ?_⟩
  show 97 * (aa κ K L * bb κ L) ≤ Real.exp (149 * t)
  have hlg : 4000 * lg κ ≤ Real.exp (14 * m) := by
    have h1 : lg κ ≤ Real.log (Real.exp (9 + 46 * t)) := by
      unfold lg
      apply Real.log_le_log (by positivity)
      have h2 : (3200 : ℝ) ≤ Real.exp 9 := by
        calc (3200 : ℝ) ≤ 2.7 ^ 9 := by norm_num
          _ ≤ Real.exp 1 ^ 9 := by gcongr; linarith [Real.exp_one_gt_d9]
          _ = Real.exp 9 := by rw [← Real.exp_nat_mul]; norm_num
      calc 128 * ((4 * κ + 1 : ℕ) : ℝ) ^ 2 ≤ 3200 * (κ : ℝ) ^ 2 := by push_cast; nlinarith
        _ ≤ Real.exp 9 * Real.exp (23 * t) ^ 2 := by gcongr
        _ = Real.exp (9 + 46 * t) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [Real.log_exp] at h1
    have h3 : Real.exp (14 * m) = Real.exp m ^ 13 * l := by
      rw [← Real.exp_nat_mul, hm, ← Real.exp_log hl0, ← Real.exp_add, Real.log_exp]
      congr 1; push_cast; ring
    have h4 : (220000 : ℝ) ≤ Real.exp m ^ 13 := by
      calc (220000 : ℝ) ≤ 2.7 ^ 13 := by norm_num
        _ ≤ Real.exp m ^ 13 := by
          gcongr
          exact (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1).trans
            (Real.exp_le_exp.2 hm1)
    rw [h3]
    calc 4000 * lg κ ≤ 220000 * l := by linarith
      _ ≤ _ := by gcongr
  have hlgL : (4000 * lg κ) ^ L ≤ Real.exp (56 * t) := by
    have := lg_ge hκ0
    calc (4000 * lg κ) ^ L ≤ Real.exp (14 * m) ^ L := by gcongr
      _ = Real.exp (14 * (L * m)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by rw [Real.exp_le_exp]; linarith
  have h8 : (1164 : ℝ) ≤ Real.exp (8 * t) := by
    have h1 : (2.7 : ℝ) ≤ Real.exp t :=
      (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.2 ht1)
    calc (1164 : ℝ) ≤ 2.7 ^ 8 := by norm_num
      _ ≤ Real.exp t ^ 8 := by gcongr
      _ = Real.exp (8 * t) := by rw [← Real.exp_nat_mul]; norm_num
  calc 97 * (aa κ K L * bb κ L)
      ≤ 97 * ((6 * (κ : ℝ) ^ 2 * Real.exp (16 * t)) * (2 * κ * Real.exp (56 * t))) := by
        have : 2 * (κ : ℝ) * (4000 * lg κ) ^ L ≤ 2 * κ * Real.exp (56 * t) := by gcongr
        gcongr
        exact hbb.trans this
    _ = 1164 * (κ : ℝ) ^ 3 * (Real.exp (16 * t) * Real.exp (56 * t)) := by ring
    _ ≤ Real.exp (8 * t) * Real.exp (23 * t) ^ 3 * (Real.exp (16 * t) * Real.exp (56 * t)) := by
        gcongr
    _ = Real.exp (149 * t) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; push_cast; ring

end RobotWall
