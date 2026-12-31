import conjectures.robot_wall_lower_bound.Params

/-! For every exponent `c < 2` and every large `n` there is a choice of the numbers that fits into
distance `n` and gives a ratio larger than `(log n) ^ c`. -/

namespace WallLower

open Filter Topology

noncomputable section

/-- the logarithm of the size for the choice `j` -/
def Vj (j : ℕ) : ℝ := 10 ^ 9 * j ^ 3 * 2 ^ j

lemma Vj_succ_le {j : ℕ} (hj : 1 ≤ j) : Vj (j + 1) ≤ 16 * 10 ^ 9 * j ^ 3 * 2 ^ j := by
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  unfold Vj
  have h1 : ((j + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * j) ^ 3 := by
    push_cast; gcongr; linarith
  calc 10 ^ 9 * ((j + 1 : ℕ) : ℝ) ^ 3 * 2 ^ (j + 1) ≤ 10 ^ 9 * (2 * (j : ℝ)) ^ 3 * 2 ^ (j + 1) := by gcongr
    _ = _ := by rw [pow_succ]; ring

lemma exists_large {c : ℝ} (h1 : 1 ≤ c) (hc : c < 2) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, 1 ≤ j → (Vj (j + 1)) ^ c ≤ 4 ^ j / (10 ^ 12 * j) := by
  set r : ℝ := 4 / 2 ^ c with hr
  have h2c : (0 : ℝ) < 2 ^ c := by positivity
  have hr1 : 1 < r := by
    rw [hr, one_lt_div h2c]
    calc (2 : ℝ) ^ c < 2 ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hc
      _ = 4 := by norm_num
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 7 hr1
  set K : ℝ := 16 * 10 ^ 9 with hK
  have hKpos : (0 : ℝ) < 1 / (K ^ 2 * 10 ^ 12) := by positivity
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hKpos))
  refine ⟨j₀, fun j hj hj1 => ?_⟩
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have h3 := hj₀ j hj
  have hrj : 0 < r ^ j := by positivity
  rw [div_lt_div_iff₀ hrj (by positivity)] at h3
  have h4 : (Vj (j + 1)) ^ c ≤ (K * j ^ 3) ^ (2 : ℝ) * (2 ^ c) ^ j := by
    have h5 : (Vj (j + 1)) ^ c ≤ (K * j ^ 3 * 2 ^ j) ^ c := by
      refine Real.rpow_le_rpow (by unfold Vj; positivity) ?_ (by linarith)
      have := Vj_succ_le hj1; rw [hK]; exact this
    refine h5.trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    have h6 : (1 : ℝ) ≤ K * j ^ 3 := by
      have : (1 : ℝ) ≤ j ^ 3 := one_le_pow₀ hjr
      rw [hK]; linarith
    have h7 : ((2 : ℝ) ^ j) ^ c = (2 ^ c) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [h7]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h6 hc.le) (by positivity)
  refine h4.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have h8 : (K * (j : ℝ) ^ 3) ^ (2 : ℝ) = K ^ 2 * j ^ 6 := by
    rw [Real.rpow_two]; ring
  have h9 : (4 : ℝ) ^ j = r ^ j * (2 ^ c) ^ j := by
    rw [← mul_pow, hr, div_mul_cancel₀ _ h2c.ne']
  rw [h8, h9]
  calc K ^ 2 * (j : ℝ) ^ 6 * (2 ^ c) ^ j * (10 ^ 12 * j)
      = (j ^ 7 * (K ^ 2 * 10 ^ 12)) * (2 ^ c) ^ j := by ring
    _ ≤ r ^ j * (2 ^ c) ^ j := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith

theorem params (c : ℝ) (hc : c < 2) : ∃ n₀ : ℝ, Real.exp 1 ≤ n₀ ∧ ∀ n ≥ n₀,
    ∃ (T N k m m' M L : ℕ) (_ : NeZero T) (_ : NeZero N),
    Fit T N k m m' M ∧ 3 * (T : ℝ) ^ L ≤ n ∧
    (∀ l < L, 8 * DD T N M m m' l + AA T N M m m' * cc T N M m m' l ≤ cc T N M m m' (l + 1)) ∧
    (Real.log n) ^ c * (4 * cc T N M m m' L) ≤ RR T N M m m' L := by
  obtain ⟨j₀, h0⟩ := exists_large (le_max_right c 1) (max_lt hc (by norm_num))
  set j₁ := max j₀ 20 with hj₁
  have hV1 : ∀ j, 20 ≤ j → 1 ≤ Vj j := by
    intro j hj
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have h1 : (1 : ℝ) ≤ j ^ 3 := one_le_pow₀ hjr
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have := one_le_mul_of_one_le_of_one_le h1 h2
    unfold Vj; rw [mul_assoc]; linarith
  refine ⟨Real.exp (Vj j₁), Real.exp_le_exp.2 (hV1 _ (le_max_right _ _)), fun n hn => ?_⟩
  have hn0 : 0 < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hlog : Vj j₁ ≤ Real.log n := (Real.le_log_iff_exp_le hn0).2 hn
  have hex : ∃ j, j₁ ≤ j ∧ Real.log n < Vj (j + 1) := by
    obtain ⟨j, hj⟩ := exists_nat_gt (Real.log n)
    refine ⟨max j j₁, le_max_right _ _, hj.trans_le ?_⟩
    have h1 : (j : ℝ) ≤ ((max j j₁ + 1 : ℕ) : ℝ) := by
      exact_mod_cast (le_max_left j j₁).trans (Nat.le_succ _)
    refine h1.trans ?_
    set J := max j j₁ + 1
    have hJ : 20 ≤ J := ((le_max_right j₀ 20).trans (le_max_right j j₁)).trans (Nat.le_succ _)
    have hJr : (1 : ℝ) ≤ J := by exact_mod_cast (by omega : 1 ≤ J)
    have h2 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
    have h3 : (J : ℝ) ≤ J ^ 3 := le_self_pow₀ hJr (by norm_num)
    unfold Vj
    calc (J : ℝ) ≤ J ^ 3 := h3
      _ ≤ J ^ 3 * 2 ^ J := le_mul_of_one_le_right (by positivity) h2
      _ ≤ 10 ^ 9 * (J ^ 3 * 2 ^ J) := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = _ := by ring
  classical
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have hmin := fun j => Nat.find_min hex (m := j)
  set j := Nat.find hex
  clear_value j
  have h3 : Vj j ≤ Real.log n := by
    rcases h1.eq_or_lt with h | h
    · rw [← h]; exact hlog
    · by_contra h4
      push_neg at h4
      refine hmin (j - 1) (by omega) ⟨by omega, ?_⟩
      rwa [Nat.sub_add_cancel (by omega)]
  have h20 : 20 ≤ j := (le_max_right _ _).trans h1
  obtain ⟨T, N, k, m, m', M, L, iT, iN, F, h5, h6, h7⟩ := choice j h20
  refine ⟨T, N, k, m, m', M, L, iT, iN, F, h5.trans ?_, h6, le_trans ?_ h7⟩
  · rw [← Real.exp_log hn0]; exact Real.exp_le_exp.2 h3
  · have hcc : 0 ≤ cc T N M m m' L := by
      have h8 := AA_ge (T := T) (N := N) (M := M) (m := m) (m' := m')
      have h9 := ZZ_pos (N := N) (m' : ℝ)
      have h10 : 0 ≤ (T : ℝ) / 4 := by positivity
      have h11 : 0 ≤ (T : ℝ) / ZZ N m' / 320 := by positivity
      unfold cc
      have : 0 ≤ AA T N M m m' + T / ZZ N m' / 320 := by linarith
      positivity
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have hl1 : 1 ≤ Real.log n := (hV1 _ h20).trans h3
    calc (Real.log n) ^ c ≤ (Real.log n) ^ (max c 1) :=
          Real.rpow_le_rpow_of_exponent_le hl1 (le_max_left _ _)
      _ ≤ (Vj (j + 1)) ^ (max c 1) :=
          Real.rpow_le_rpow (by linarith) h2.le (by have := le_max_right c 1; linarith)
      _ ≤ _ := h0 j ((le_max_left _ _).trans h1) (by omega)

end

end WallLower
