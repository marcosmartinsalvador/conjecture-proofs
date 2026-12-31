import conjectures.robot_wall_problem.Main

/-! The choice of the parameters. -/

namespace RobotWall

lemma aa_le {κ : ℕ} (hκ : 1 ≤ κ) (K l : ℕ) :
    aa κ K l + 1 ≤ 6 * (κ : ℝ) ^ 2 * (2 * ((K : ℝ) + 1)) ^ l := by
  have h1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  induction l with
  | zero => simp only [aa, pow_zero]; nlinarith
  | succ l ih =>
    have h2 : (1 : ℝ) ≤ (2 * ((K : ℝ) + 1)) ^ l := one_le_pow₀ (by linarith)
    have h3 : (κ : ℝ) * ((4 * κ + 1 : ℕ) : ℝ) + 1 ≤ 6 * (κ : ℝ) ^ 2 := by push_cast; nlinarith
    have h4 : (aa κ K l + 1) * ((K : ℝ) + 1) ≤
        6 * (κ : ℝ) ^ 2 * (2 * ((K : ℝ) + 1)) ^ l * ((K : ℝ) + 1) := by gcongr
    have h5 : 6 * (κ : ℝ) ^ 2 ≤ 6 * (κ : ℝ) ^ 2 * ((2 * ((K : ℝ) + 1)) ^ l * ((K : ℝ) + 1)) := by
      apply le_mul_of_one_le_right (by positivity)
      nlinarith
    simp only [aa]
    calc _ ≤ 6 * (κ : ℝ) ^ 2 * (2 * ((K : ℝ) + 1)) ^ l * ((K : ℝ) + 1) +
          6 * (κ : ℝ) ^ 2 * ((2 * ((K : ℝ) + 1)) ^ l * ((K : ℝ) + 1)) := by linarith
      _ = _ := by ring

/-- The logarithm in the number of rounds. -/
noncomputable def lg (κ : ℕ) : ℝ := Real.log (128 * ((4 * κ + 1 : ℕ) : ℝ) ^ 2)

lemma lg_ge {κ : ℕ} (hκ : 1 ≤ κ) : 1 ≤ lg κ := by
  have h1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  unfold lg
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  push_cast; nlinarith

lemma rr_le {κ : ℕ} (hκ : 1 ≤ κ) : (rr κ : ℝ) ≤ 1313 * κ * lg κ := by
  have h1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h2 := lg_ge hκ
  have h3 : 0 ≤ 16 * (4 * Lam (4 * κ + 1) + 2) := by
    have := Lam_nonneg (4 * κ + 1); positivity
  have h4 : (rr κ : ℝ) ≤ 16 * (4 * Lam (4 * κ + 1) + 2) + 1 := (Nat.ceil_lt_add_one h3).le
  have h5 : Lam (4 * κ + 1) = 4 * (4 * κ + 1) * lg κ := by unfold Lam lg; push_cast; ring
  rw [h5] at h4
  have h6 : (1 : ℝ) ≤ κ * lg κ := by nlinarith
  have h7 : lg κ ≤ κ * lg κ := by nlinarith
  nlinarith

lemma bb_le {κ : ℕ} (hκ : 1 ≤ κ) (l : ℕ) : bb κ l ≤ 2 * κ * (4000 * lg κ) ^ l := by
  have h1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have h2 := lg_ge hκ
  induction l with
  | zero => simp only [bb, pow_zero]; linarith
  | succ l ih =>
    have h3 : (1 : ℝ) ≤ (4000 * lg κ) ^ l := one_le_pow₀ (by linarith)
    have h4 : bb κ l / κ ≤ 2 * (4000 * lg κ) ^ l := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h5 := rr_le hκ
    simp only [bb]
    calc (rr κ : ℝ) * (3 + bb κ l / κ) ≤ (1313 * κ * lg κ) * (3 + 2 * (4000 * lg κ) ^ l) := by
          have : 0 ≤ bb κ l / κ := div_nonneg (by linarith [bb_ge κ l]) (by linarith)
          gcongr
      _ ≤ (1313 * κ * lg κ) * (5 * (4000 * lg κ) ^ l) := by gcongr; linarith
      _ ≤ 2 * κ * (4000 * lg κ) ^ (l + 1) := by
          have : 0 ≤ (κ : ℝ) * lg κ * (4000 * lg κ) ^ l := by positivity
          rw [pow_succ]; nlinarith

lemma lg_pow {κ L : ℕ} (hκ : 1 ≤ κ) (hL : 1 ≤ L) :
    lg κ ^ L ≤ (2 * L : ℝ) ^ L * (60 * κ) := by
  have h1 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h2 := lg_ge hκ
  set x : ℝ := 128 * ((4 * κ + 1 : ℕ) : ℝ) ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ (60 * κ) ^ 2 := by rw [hx]; push_cast; nlinarith
  have h3 : lg κ ≤ x ^ (1 / (2 * L : ℝ)) / (1 / (2 * L : ℝ)) :=
    Real.log_le_rpow_div hx0 (by positivity)
  have h4 : x ^ (1 / (2 * L : ℝ)) / (1 / (2 * L : ℝ)) = 2 * L * x ^ (1 / (2 * L : ℝ)) := by
    field_simp
  rw [h4] at h3
  calc lg κ ^ L ≤ (2 * L * x ^ (1 / (2 * L : ℝ))) ^ L := by gcongr
    _ = (2 * L : ℝ) ^ L * x ^ (1 / 2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / (2 * L : ℝ))), ← Real.rpow_mul hx0]
        congr 2; field_simp
    _ ≤ (2 * L : ℝ) ^ L * ((60 * κ) ^ 2) ^ (1 / 2 : ℝ) := by gcongr
    _ = _ := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]

/-- For every exponent there are parameters. -/
theorem exists_params {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, 1 ≤ n →
    ∃ P : Top, P.n = n ∧ 97 * (aa P.κ P.K P.L * bb P.κ P.L) ≤ C * n ^ c := by
  set d : ℕ := ⌈16 / c⌉₊ with hd
  have hd1 : 16 / c ≤ d := Nat.le_ceil _
  have hdpos : (0 : ℝ) < d := lt_of_lt_of_le (by positivity) hd1
  have hd0 : 1 ≤ d := by exact_mod_cast hdpos
  set L : ℕ := d + 2 with hL
  have hLpos : (0 : ℝ) < L := by rw [hL]; positivity
  set ε : ℝ := c / (2 * L) with hε
  have hεpos : 0 < ε := by positivity
  set A : ℝ := (4 / ε + 4) ^ L with hA
  have hA1 : 1 ≤ A := one_le_pow₀ (by have : 0 < 4 / ε := by positivity
                                      linarith)
  set C1 : ℝ := 97 * (12 * A * (4000 ^ L * ((2 * L : ℝ) ^ L * 60)) * (97 * A) ^ 4) with hC1
  refine ⟨C1, by positivity, fun n hn => ?_⟩
  have hn0 : 0 < n := by linarith
  -- the number of levels of windows
  set K : ℕ := ⌈Real.logb 2 n⌉₊ with hK
  have hnK : n ≤ 2 ^ K := by
    have h1 : Real.logb 2 n ≤ K := Nat.le_ceil _
    have := (Real.logb_le_iff_le_rpow (by norm_num) hn0).1 h1
    rwa [Real.rpow_natCast] at this
  have hK1 : (2 * ((K : ℝ) + 1)) ≤ (4 / ε + 4) * n ^ ε := by
    have h0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn
    have h1 : (K : ℝ) ≤ Real.logb 2 n + 1 := (Nat.ceil_lt_add_one h0).le
    have h2 : Real.logb 2 n ≤ 2 * Real.log n := by
      unfold Real.logb
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_gt_d9
      nlinarith [Real.log_nonneg hn]
    have h3 : Real.log n ≤ n ^ ε / ε := Real.log_le_rpow_div hn0.le hεpos
    have h4 : 1 ≤ n ^ ε := Real.one_le_rpow hn hεpos.le
    have h5 : (4 / ε + 4) * n ^ ε = 4 * (n ^ ε / ε) + 4 * n ^ ε := by ring
    linarith
  have hKL : (2 * ((K : ℝ) + 1)) ^ L ≤ A * n ^ (c / 2) := by
    calc (2 * ((K : ℝ) + 1)) ^ L ≤ ((4 / ε + 4) * n ^ ε) ^ L := by gcongr
      _ = A * n ^ (c / 2) := by
          rw [mul_pow, ← Real.rpow_natCast (n ^ ε), ← Real.rpow_mul hn0.le]
          congr 2; rw [hε]; field_simp
  have hhalf : n ^ (c / 2) ≤ n := by
    calc n ^ (c / 2) ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      _ = n := Real.rpow_one n
  -- the number of cells
  set δ : ℝ := 2 / d with hδ
  have hδpos : 0 < δ := by positivity
  have hnδ : 1 ≤ n ^ δ := Real.one_le_rpow hn hδpos.le
  set κ : ℕ := ⌈96 * A * n ^ δ⌉₊ with hκ
  have hκ1 : 96 * A * n ^ δ ≤ κ := Nat.le_ceil _
  have hAn : 1 ≤ A * n ^ δ := by nlinarith
  have hκ2 : (κ : ℝ) ≤ 97 * A * n ^ δ := by
    have := (Nat.ceil_lt_add_one (a := 96 * A * n ^ δ) (by positivity)).le
    rw [← hκ] at this; linarith
  have hκ0 : 1 ≤ κ := by
    have : (1 : ℝ) ≤ κ := by linarith
    exact_mod_cast this
  have hκr : (1 : ℝ) ≤ κ := by exact_mod_cast hκ0
  have hd2 : 96 * A * n ^ 2 ≤ (κ : ℝ) ^ d := by
    calc 96 * A * n ^ 2 ≤ (96 * A) ^ d * n ^ 2 := by
          gcongr
          exact le_self_pow₀ (by linarith) (by omega)
      _ = (96 * A * n ^ δ) ^ d := by
          rw [mul_pow (96 * A), ← Real.rpow_natCast (n ^ δ), ← Real.rpow_mul hn0.le]
          congr 1
          rw [hδ, div_mul_cancel₀ _ hdpos.ne']
          norm_num
      _ ≤ _ := by gcongr
  have haa := aa_le hκ0 K L
  have hbb := bb_le hκ0 L
  have haa1 := aa_ge κ K L
  have hbb1 := bb_ge κ L
  have haa2 : aa κ K L ≤ 6 * (κ : ℝ) ^ 2 * (A * n ^ (c / 2)) := by
    refine (by linarith : aa κ K L ≤ 6 * (κ : ℝ) ^ 2 * (2 * ((K : ℝ) + 1)) ^ L).trans ?_
    gcongr
  have hbig : 16 * aa κ K L * n ≤ (κ : ℝ) ^ L := by
    calc 16 * aa κ K L * n ≤ 16 * (6 * (κ : ℝ) ^ 2 * (A * n)) * n := by
          gcongr
          exact haa2.trans (by gcongr)
      _ = (κ : ℝ) ^ 2 * (96 * A * n ^ 2) := by ring
      _ ≤ (κ : ℝ) ^ 2 * (κ : ℝ) ^ d := by gcongr
      _ = (κ : ℝ) ^ L := by rw [hL]; ring
  refine ⟨{ n := n, κ := κ, K := K, L := L, n1 := hn, κ1 := hκ0, nK := hnK, big := hbig }, rfl, ?_⟩
  show 97 * (aa κ K L * bb κ L) ≤ C1 * n ^ c
  have hbb2 : bb κ L ≤ 2 * κ * (4000 ^ L * ((2 * L : ℝ) ^ L * (60 * κ))) := by
    refine hbb.trans ?_
    rw [mul_pow]
    gcongr
    exact lg_pow hκ0 (by omega)
  have hκ4 : (κ : ℝ) ^ 4 ≤ (97 * A) ^ 4 * n ^ (c / 2) := by
    calc (κ : ℝ) ^ 4 ≤ (97 * A * n ^ δ) ^ 4 := by gcongr
      _ = (97 * A) ^ 4 * n ^ (δ * 4) := by
          rw [mul_pow (97 * A), ← Real.rpow_natCast (n ^ δ), ← Real.rpow_mul hn0.le]
          norm_num
      _ ≤ (97 * A) ^ 4 * n ^ (c / 2) := by
          have hδc : δ * 4 ≤ c / 2 := by
            rw [hδ, div_mul_eq_mul_div, div_le_iff₀ hdpos]
            rw [div_le_iff₀ hc] at hd1
            linarith
          gcongr
  have hcc : n ^ (c / 2) * n ^ (c / 2) = n ^ c := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  calc 97 * (aa κ K L * bb κ L)
      ≤ 97 * ((6 * (κ : ℝ) ^ 2 * (A * n ^ (c / 2))) *
          (2 * κ * (4000 ^ L * ((2 * L : ℝ) ^ L * (60 * κ))))) := by
        gcongr
    _ = 97 * (12 * A * (4000 ^ L * ((2 * L : ℝ) ^ L * 60))) * (κ : ℝ) ^ 4 * n ^ (c / 2) := by ring
    _ ≤ 97 * (12 * A * (4000 ^ L * ((2 * L : ℝ) ^ L * 60))) * ((97 * A) ^ 4 * n ^ (c / 2)) *
          n ^ (c / 2) := by gcongr
    _ = C1 * (n ^ (c / 2) * n ^ (c / 2)) := by rw [hC1]; ring
    _ = C1 * n ^ c := by rw [hcc]

end RobotWall
