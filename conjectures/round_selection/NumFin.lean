import conjectures.round_selection.NumLow

/-!
The constants of the lower bound.
-/

namespace Rounds

open Real

set_option maxHeartbeats 1000000 in
/-- The lower bound for large `n`. -/
lemma lower_big (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ t : Fin n, (t : ℕ) = n / 2 → ∀ m : ℝ,
    SelectsInRounds (k + 1) n t m → c * size (ex k + 1) n ≤ m := by
  obtain ⟨j, hj⟩ : ∃ j, j = ex k := ⟨_, rfl⟩
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hjr : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- the constants
  set θ : ℝ := 1 / (16 * (k + 1) * (j + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]; nlinarith
  set c : ℝ := (θ / 1024) ^ j / (2 * 16 ^ (j + 2)) with hc
  have hc0 : 0 < c := by positivity
  have hθj : (θ / 1024) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have h16 : (1 : ℝ) ≤ 16 ^ (j + 2) := one_le_pow₀ (by norm_num)
  have hc1 : 2 * c ≤ 1 := by
    have : 2 * c = (θ / 1024) ^ j / 16 ^ (j + 2) := by rw [hc]; field_simp
    rw [this, div_le_one (by positivity)]; linarith
  have hcc : 16 ^ (j + 2) * (2 * c) ^ (j + 1) ≤ (θ / 1024) ^ j := by
    calc 16 ^ (j + 2) * (2 * c) ^ (j + 1) ≤ 16 ^ (j + 2) * (2 * c) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [pow_succ]
          have := pow_le_one₀ (n := j) (show 0 ≤ 2 * c by positivity) hc1
          nlinarith
      _ = _ := by rw [hc]; field_simp
  set w : ℝ := 1 / c ^ 2 + 9 ^ (4 * (k + 1)) + 81 / c with hw
  have hwa : 0 < 1 / c ^ 2 := by positivity
  have hwb : 0 < 81 / c := by positivity
  have hwc : (1 : ℝ) ≤ 9 ^ (4 * (k + 1)) := one_le_pow₀ (by norm_num)
  have hw1 : 1 ≤ w := by linarith
  obtain ⟨n1, hn1⟩ := log_pow_small 1 (show 0 < w ^ (j + 1) by positivity)
  refine ⟨c, hc0, max n1 8, fun n hn t ht m hm => ?_⟩
  have hn8 : 8 ≤ n := (le_max_right _ _).trans hn
  have hlog := hn1 n ((le_max_left _ _).trans hn)
  rw [pow_one] at hlog
  rw [← hj]
  have hnr : (8 : ℝ) ≤ n := by exact_mod_cast hn8
  have hn0 : (0 : ℝ) < n := by linarith
  set L := log n with hL
  have hL1 : 1 ≤ L := by
    rw [hL, le_log_iff_exp_le hn0]; have := exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hq0 : 0 < n / L := by positivity
  -- the number `y`
  set y := (n / L) ^ (1 / ((j + 1 : ℕ) : ℝ)) with hy
  have hy0 : 0 < y := rpow_pos_of_pos hq0 _
  have hyp : y ^ (j + 1) = n / L := by
    rw [hy, one_div, rpow_inv_natCast_pow hq0.le (by omega)]
  have hyn : y ^ (j + 1) * L = n := by rw [hyp]; field_simp
  rw [size_y (by omega) hy0 hyn]
  have hwy : w ≤ y := by
    refine le_of_pow_le_pow_left₀ (n := j + 1) (by omega) hy0.le ?_
    rw [hyp, le_div_iff₀ hL0]; exact hlog
  have hy1 : 1 ≤ y := hw1.trans hwy
  have hyn' : y ≤ n := by
    calc y = y ^ 1 * 1 := by ring
      _ ≤ y ^ (j + 1) * L := mul_le_mul (pow_le_pow_right₀ hy1 (by omega)) hL1 (by norm_num) (by positivity)
      _ = n := hyn
  have hcn : 81 ≤ c * n := by
    have : 81 / c ≤ n := by linarith
    rwa [div_le_iff₀ hc0, mul_comm] at this
  -- `z ^ (4 (k + 1)) = y`
  set z := y ^ (1 / ((4 * (k + 1) : ℕ) : ℝ)) with hz
  have hz0 : 0 < z := rpow_pos_of_pos hy0 _
  have hzy : z ^ (4 * (k + 1)) = y := by
    rw [hz, one_div, rpow_inv_natCast_pow hy0.le (by omega)]
  set s := z ^ (2 * (k + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hsy : s * s = y := by rw [hs, ← pow_add, ← hzy]; congr 1; ring
  have hcs : 1 ≤ c * s := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have : 1 / c ^ 2 ≤ y := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    calc (1 : ℝ) ^ 2 = 1 := one_pow 2
      _ ≤ y * c ^ 2 := this
      _ = _ := by rw [← hsy]; ring
  have hz9 : 9 ≤ z := by
    refine le_of_pow_le_pow_left₀ (n := 4 * (k + 1)) (by omega) hz0.le ?_
    rw [hzy]; linarith
  -- `K`
  set K := ⌊z⌋₊ with hK
  have hK1 : (K : ℝ) ≤ z := Nat.floor_le hz0.le
  have hK2 : z / 2 ≤ K := by
    have := Nat.lt_floor_add_one z; rw [← hK] at this; linarith
  have hK3 : 3 ≤ K := by
    have : 9 ≤ K := Nat.le_floor (by exact_mod_cast hz9)
    omega
  have hK0 : (0 : ℝ) < K := by linarith
  have hlogy : L / (2 * (j + 1)) ≤ log y := by
    have a1 : log y = (L - log L) / (j + 1) := by
      rw [hy, log_rpow hq0, log_div hn0.ne' hL0.ne']; push_cast; ring
    have a2 : log L ≤ L / 2 := by
      have b1 : log √L = log L / 2 := log_sqrt hL0.le
      have b2 := log_le_sub_one_of_pos (sqrt_pos.mpr hL0)
      have b3 := sq_sqrt hL0.le
      nlinarith [sq_nonneg (√L - 2)]
    rw [a1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlogK : θ * L ≤ log K := by
    have a1 : log y = 4 * (k + 1) * log z := by
      rw [← hzy, log_pow]; push_cast; ring
    have a2 : log z ≤ 2 * log K := by
      have b1 : z ≤ (K : ℝ) ^ 2 := by nlinarith
      have := log_le_log hz0 b1
      rwa [log_pow] at this
    have a3 : L / (2 * (j + 1)) ≤ 4 * (k + 1) * (2 * log K) := by
      rw [a1] at hlogy; exact hlogy.trans (mul_le_mul_of_nonneg_left a2 (by positivity))
    rw [div_le_iff₀ (by positivity)] at a3
    rw [hθ, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    calc L ≤ 4 * (k + 1) * (2 * log K) * (2 * (j + 1)) := a3
      _ = _ := by ring
  have hlamK : log K ≤ K := by have := log_le_sub_one_of_pos hK0; linarith
  have hlam0 : 0 ≤ log K := le_trans (by positivity) hlogK
  have hKs : (K : ℝ) ^ (2 * k) ≤ s := by
    calc (K : ℝ) ^ (2 * k) ≤ z ^ (2 * k) := pow_le_pow_left₀ hK0.le hK1 _
      _ ≤ s := pow_le_pow_right₀ (by linarith) (by omega)
  have hKs2 : (K : ℝ) ^ 2 ≤ s := by
    calc (K : ℝ) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ hK0.le hK1 _
      _ ≤ s := pow_le_pow_right₀ (by linarith) (by omega)
  have hKy : (K : ℝ) ^ (4 * k + 2) ≤ y := by
    calc (K : ℝ) ^ (4 * k + 2) ≤ z ^ (4 * k + 2) := pow_le_pow_left₀ hK0.le hK1 _
      _ ≤ z ^ (4 * (k + 1)) := pow_le_pow_right₀ (by linarith) (by omega)
      _ = y := hzy
  have hs1 : 1 ≤ s := one_le_pow₀ (by linarith)
  have hsy' : s ≤ y := by rw [← hsy]; nlinarith
  -- `e`
  set E := c * (n * (y * L)) with hE
  have hEy : 81 * y ≤ E := by
    calc 81 * y ≤ (c * n) * (y * L) := mul_le_mul hcn (by nlinarith) hy0.le (by positivity)
      _ = E := by rw [hE]; ring
  have hEs : s * n ≤ E := by
    calc s * n = 1 * (s * n) := (one_mul _).symm
      _ ≤ (c * s) * (s * n) := mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = c * (n * (y * 1)) := by rw [← hsy]; ring
      _ ≤ E := by rw [hE]; gcongr
  set e := ⌈E⌉₊ with he
  have he1 : E ≤ e := Nat.le_ceil _
  have he2 : (e : ℝ) ≤ 2 * E := by
    have := Nat.ceil_lt_add_one (show 0 ≤ E by positivity); rw [← he] at this; linarith
  have he0 : 0 < e := by exact_mod_cast (by linarith : (0 : ℝ) < e)
  by_contra hcon
  push Not at hcon
  obtain ⟨Q, h1, h2, h3⟩ := hm
  have b1 : 2 * (K : ℝ) ^ (2 * k) * n ≤ 4 * e := by
    have := mul_le_mul_of_nonneg_right hKs hn0.le
    have : 0 ≤ (K : ℝ) ^ (2 * k) * n := by positivity
    linarith
  have b2 : log K / 1024 * n ≤ 16 * e := by
    have a1 : log K * n ≤ s * n := by
      refine mul_le_mul_of_nonneg_right (hlamK.trans (le_trans ?_ hKs2)) hn0.le
      nlinarith
    have a2 : 0 ≤ log K * n := by positivity
    linarith
  have b3 : (K : ℝ) ^ (4 * k + 2) ≤ e := by linarith
  have b4 : 81 * (K : ℝ) ^ 2 ≤ e := by linarith
  have b5 : 16 ^ (ex k + 2) * (e : ℝ) ^ (ex k + 1) ≤ (log K / 1024) ^ ex k * n ^ (ex k + 2) := by
    rw [← hj]
    have a1 : (n * (y * L)) ^ (j + 1) = n ^ (j + 2) * L ^ j := by
      calc (n * (y * L)) ^ (j + 1) = n ^ (j + 1) * (y ^ (j + 1) * L) * L ^ j := by
            rw [mul_pow, mul_pow y, pow_succ L]; ring
        _ = _ := by rw [hyn]; ring
    calc 16 ^ (j + 2) * (e : ℝ) ^ (j + 1) ≤ 16 ^ (j + 2) * (2 * E) ^ (j + 1) := by gcongr
      _ = (16 ^ (j + 2) * (2 * c) ^ (j + 1)) * (n * (y * L)) ^ (j + 1) := by rw [hE, ← mul_assoc 2 c, mul_pow]; ring
      _ ≤ (θ / 1024) ^ j * (n * (y * L)) ^ (j + 1) := mul_le_mul_of_nonneg_right hcc (by positivity)
      _ = (θ * L / 1024) ^ j * n ^ (j + 2) := by rw [a1, mul_div_right_comm, mul_pow]; ring
      _ ≤ _ := by gcongr
  obtain ⟨i, σ, hiσ⟩ := clash hn8 he0 hK3 b1 b2 b3 b4 b5 ht h1 h2
  have a1 : ((Q i σ).edgeSet.ncard : ℝ) ≤ m := (Finset.single_le_sum (f := fun i => ((Q i σ).edgeSet.ncard : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)).trans (h3 σ)
  have a2 : (e : ℝ) < ((Q i σ).edgeSet.ncard : ℝ) := by exact_mod_cast hiσ
  linarith

/-- The lower bound. -/
theorem lower (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : Fin n, (t : ℕ) = n / 2 → ∀ m : ℝ,
    SelectsInRounds (k + 1) n t m → c * size (ex k + 1) n ≤ m := by
  obtain ⟨c, hc, n0, h⟩ := lower_big k
  set Z : ℝ := (n0 : ℝ) ^ (1 + 1 / ((ex k + 1 : ℕ) : ℝ)) * (log n0) ^ (1 - 1 / ((ex k + 1 : ℕ) : ℝ)) with hZ
  have hZ0 : 0 ≤ Z := by
    have : 0 ≤ log (n0 : ℝ) := log_natCast_nonneg n0
    positivity
  refine ⟨min c (1 / (1 + Z)), lt_min hc (by positivity), fun n hn t ht m hm => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ size (ex k + 1) n := by have := size_big (k := ex k) hn; linarith
  rcases le_or_gt n0 n with h1 | h1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (h n h1 t ht m hm)
  · refine le_trans ?_ (one_le hn hm)
    have h2 : (n : ℝ) ≤ n0 := by exact_mod_cast h1.le
    have h3 : size (ex k + 1) n ≤ Z := size_le hn h2 (log_le_log (by linarith) h2)
    calc _ ≤ 1 / (1 + Z) * Z := mul_le_mul (min_le_right _ _) h3 hs (by positivity)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith

end Rounds
