import conjectures.queue_by_stack.S3Avg

/-!
# Section 3: the parameters `L`, `T` and the explicit bounds, with their limits

Plain arithmetic and real analysis about `Lp m = ⌊m^{1/6}⌋` and `Tp m = L⁴ + L`; no entropy.
The bounds `B3a`, `B3b`, `Bc`, `B3c`, `B5` are the right-hand sides that the files
`S3a`, `S3b`, `S3c2`, `S5` prove; each tends to `0` as `m → ∞` for fixed `c` (`K = m^c`).
-/

namespace QueueByStack.Analysis

open Finset Filter Topology S3Avg

noncomputable section

namespace S3Lim

/-! ## Arithmetic thresholds -/

theorem Lp_pow_six_le (m : ℕ) : Lp m ^ 6 ≤ m := by
  unfold Lp
  exact Nat.findGreatest_spec (P := fun L => L ^ 6 ≤ m) (Nat.zero_le m) (by simp)

theorem lt_Lp_succ_pow_six (m : ℕ) : m < (Lp m + 1) ^ 6 := by
  by_contra h
  rw [not_lt] at h
  have h1 : Lp m + 1 ≤ m := le_trans (Nat.le_self_pow (by norm_num) _) h
  have h2 : Lp m + 1 ≤ Lp m := by
    unfold Lp at h1 h ⊢
    exact Nat.le_findGreatest (P := fun L => L ^ 6 ≤ m) h1 h
  omega

theorem two_le_Lp {m : ℕ} (hm : 64 ≤ m) : 2 ≤ Lp m := by
  unfold Lp
  exact Nat.le_findGreatest (P := fun L => L ^ 6 ≤ m) (by omega) (by norm_num; omega)

private theorem pow_facts {L : ℕ} (hL : 2 ≤ L) :
    4 ≤ L ^ 2 ∧ L ^ 4 = L ^ 2 * L ^ 2 ∧ L ^ 6 = L ^ 4 * L ^ 2 ∧ L ≤ L ^ 2 := by
  refine ⟨by nlinarith, by ring, by ring, by nlinarith⟩

private theorem two_Tp_le {m : ℕ} (hm : 64 ≤ m) : 2 * Tp m ≤ m := by
  have hL := two_le_Lp hm
  obtain ⟨h4, h44, h6, h2⟩ := pow_facts hL
  have := Lp_pow_six_le m
  unfold Tp
  nlinarith

theorem Tp_le {m : ℕ} (hm : 64 ≤ m) : Tp m ≤ m := by
  have := two_Tp_le hm
  omega

/-- The inequalities between the levels used in section 3, for `L ≥ 2`. -/
theorem levels {m : ℕ} (hm : 64 ≤ m) :
    1 ≤ Lp m ∧ Lp m ≤ 2 * Lp m ∧ 2 * Lp m ≤ Lp m ^ 4 ∧ Lp m ^ 4 ≤ Tp m ∧
      2 * Lp m ^ 2 ≤ Tp m ∧ 3 * Lp m ^ 2 ≤ Lp m ^ 4 ∧ Lp m ≤ Tp m := by
  have hL := two_le_Lp hm
  obtain ⟨h4, h44, h6, h2⟩ := pow_facts hL
  unfold Tp
  refine ⟨by omega, by omega, by nlinarith, by omega, by nlinarith, by nlinarith, by omega⟩

theorem tendsto_Lp : Tendsto Lp atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b ^ 6, fun m hm => ?_⟩
  unfold Lp
  exact Nat.le_findGreatest (P := fun L => L ^ 6 ≤ m)
    (le_trans (Nat.le_self_pow (by norm_num) _) hm) hm

/-! ## The bounds -/

/-- `u = ⌊log₂ L⌋`, the fine level used for the reflected prefix in the third line of (3)
(any `u → ∞` with `u log m / L → 0` works). -/
def uC (m : ℕ) : ℕ := Nat.log 2 (Lp m)

private theorem two_mul_le_two_pow (u : ℕ) : 2 * u ≤ 2 ^ u := by
  cases u with
  | zero => simp
  | succ k =>
    have : k < 2 ^ k := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

private theorem two_mul_uC_le {m : ℕ} (hm : 64 ≤ m) : 2 * uC m ≤ Lp m :=
  le_trans (two_mul_le_two_pow _)
    (Nat.pow_log_le_self 2 (by have := two_le_Lp hm; omega))

theorem uC_lt {m : ℕ} (hm : 64 ≤ m) : uC m < Lp m := by
  have := two_mul_uC_le hm
  have := two_le_Lp hm
  omega

/-- First line of (3). -/
def B3a (m c : ℕ) : ℝ := 4 * Real.log 2 * (2 * (Lp m : ℝ) + k0 (m ^ c)) / (Lp m : ℝ) ^ 2

/-- Second line of (3). -/
def B3b (m c : ℕ) : ℝ :=
  2 * (2 * Real.pi) ^ 2 * (1 / 4 : ℝ) ^ (Lp m ^ 2 + 1) +
    8 * Real.log 2 *
      ((m : ℝ) * ((3 * Lp m ^ 2 : ℕ) : ℝ) * k0 (m ^ c) /
          (((Lp m ^ 4 - 3 * Lp m ^ 2 : ℕ) : ℝ) + 1) / ((m - Tp m + 1 : ℕ) : ℝ))

/-- Bound on the average of `I(D_s; F | P)`. -/
def Bc (m c : ℕ) : ℝ :=
  ((Tp m : ℝ) * Real.logb 2 ((m ^ c : ℕ) : ℝ) +
      (m : ℝ) * (uC m : ℝ) * k0 (m ^ c) / (((Lp m - uC m : ℕ) : ℝ) + 1)) /
      ((m - Tp m + 1 : ℕ) : ℝ) +
    (1 / 2 : ℝ) ^ uC m

/-- Third line of (3), in total variation. -/
def B3c (m c : ℕ) : ℝ := Real.sqrt (4 * Real.log 2 * Bc m c)

/-- (5). -/
def B5 (m c : ℕ) : ℝ := 4 * (2 * B3b m c + 4 * Real.log 2 * Bc m c + B3a m c)

/-! ## Real-analysis helpers -/

/-- `K(x) = 1 + (6c / ln 2) ln(x+1)`, an upper bound for `k0 (m^c)` with `x = L`. -/
private def KK (c : ℕ) (x : ℝ) : ℝ := 1 + 6 * (c : ℝ) / Real.log 2 * Real.log (x + 1)

private theorem lim_inv : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ))

private theorem lim_logpow (n : ℕ) :
    Tendsto (fun x : ℝ => Real.log (x + 1) ^ n / x) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) n one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp, id]
  congr 1
  ring

private theorem lim_K_div_sq (c : ℕ) :
    Tendsto (fun x : ℝ => KK c x / x ^ 2) atTop (𝓝 0) := by
  have h := (lim_inv.mul lim_inv).add (((lim_logpow 1).mul lim_inv).const_mul
    (6 * (c : ℝ) / Real.log 2))
  rw [show (0 : ℝ) * 0 + 6 * (c : ℝ) / Real.log 2 * (0 * 0) = 0 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [KK, pow_one]
  field_simp

private theorem lim_logK (c : ℕ) :
    Tendsto (fun x : ℝ => Real.log (x + 1) * KK c x / x) atTop (𝓝 0) := by
  have h := (lim_logpow 1).add ((lim_logpow 2).const_mul (6 * (c : ℝ) / Real.log 2))
  rw [show (0 : ℝ) + 6 * (c : ℝ) / Real.log 2 * 0 = 0 by ring] at h
  refine h.congr' (Eventually.of_forall fun x => ?_)
  simp only [KK, pow_one]
  ring

private theorem hLr : Tendsto (fun m : ℕ => (Lp m : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_Lp

/-! ## Real facts for `m ≥ 64` -/

private theorem real_facts {m : ℕ} (hm : 64 ≤ m) :
    (2 : ℝ) ≤ Lp m ∧ (Lp m : ℝ) ^ 6 ≤ m ∧ Real.log m ≤ 6 * Real.log (Lp m + 1) ∧
      0 ≤ Real.log m := by
  have h2 : (2 : ℝ) ≤ Lp m := by exact_mod_cast two_le_Lp hm
  have h6 : (Lp m : ℝ) ^ 6 ≤ m := by exact_mod_cast Lp_pow_six_le m
  have hlt : (m : ℝ) ≤ ((Lp m : ℝ) + 1) ^ 6 := by
    exact_mod_cast (lt_Lp_succ_pow_six m).le
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨h2, h6, ?_, Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))⟩
  have := Real.log_pow ((Lp m : ℝ) + 1) 6
  push_cast at this
  rw [← this]
  exact Real.log_le_log hm0 hlt

private theorem log_mc {m : ℕ} (_hm : 1 ≤ m) (c : ℕ) :
    Real.logb 2 (((m ^ c : ℕ) : ℝ)) = c * Real.log m / Real.log 2 := by
  push_cast
  rw [Real.logb, Real.log_pow]

private theorem k0_eq {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    k0 (m ^ c) = 1 + c * Real.log m / Real.log 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold k0
  push_cast
  rw [Real.logb, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  field_simp

private theorem logb_bounds {m : ℕ} (hm : 64 ≤ m) (c : ℕ) :
    0 ≤ Real.logb 2 (((m ^ c : ℕ) : ℝ)) ∧
      Real.logb 2 (((m ^ c : ℕ) : ℝ)) ≤ 6 * (c : ℝ) / Real.log 2 * Real.log (Lp m + 1) := by
  obtain ⟨-, -, hlog, hlog0⟩ := real_facts hm
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [log_mc (by omega)]
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl]
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  nlinarith

private theorem k0_bounds {m : ℕ} (hm : 64 ≤ m) (c : ℕ) :
    0 ≤ k0 (m ^ c) ∧ k0 (m ^ c) ≤ KK c (Lp m) := by
  have h := logb_bounds hm c
  rw [log_mc (by omega)] at h
  rw [k0_eq (by omega), KK]
  constructor <;> linarith [h.1, h.2]

private theorem N_facts {m : ℕ} (hm : 64 ≤ m) :
    (m : ℝ) ≤ 2 * ((m - Tp m + 1 : ℕ) : ℝ) ∧ (0 : ℝ) < ((m - Tp m + 1 : ℕ) : ℝ) ∧
      (Tp m : ℝ) ≤ 2 * (Lp m : ℝ) ^ 4 := by
  have h := two_Tp_le hm
  have h1 : m ≤ 2 * (m - Tp m + 1) := by omega
  have hT : Tp m ≤ 2 * Lp m ^ 4 := by
    have := (levels hm).2.2.1
    unfold Tp
    omega
  refine ⟨by exact_mod_cast h1, by positivity, by exact_mod_cast hT⟩

/-! ## The limits -/

theorem tendsto_B3a (c : ℕ) : Tendsto (fun m => B3a m c) atTop (𝓝 0) := by
  have hg : Tendsto (fun m : ℕ => 4 * Real.log 2 *
      (2 * (1 / (Lp m : ℝ)) + KK c (Lp m) / (Lp m : ℝ) ^ 2)) atTop (𝓝 0) := by
    have h := ((lim_inv.const_mul 2).add (lim_K_div_sq c)).const_mul (4 * Real.log 2)
    rw [show 4 * Real.log 2 * (2 * 0 + 0) = (0 : ℝ) by ring] at h
    exact h.comp hLr
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [eventually_ge_atTop 64] with m hm
    have h0 := (k0_bounds hm c).1
    unfold B3a
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (by positivity) (by positivity)
  · filter_upwards [eventually_ge_atTop 64] with m hm
    obtain ⟨h0, hK⟩ := k0_bounds hm c
    obtain ⟨h2, -⟩ := real_facts hm
    have hx : (0 : ℝ) < Lp m := by linarith
    calc B3a m c ≤ 4 * Real.log 2 * (2 * (Lp m : ℝ) + KK c (Lp m)) / (Lp m : ℝ) ^ 2 := by
          unfold B3a; gcongr
      _ = _ := by field_simp

private theorem B3b_term_le {m : ℕ} (hm : 64 ≤ m) (c : ℕ) :
    (m : ℝ) * ((3 * Lp m ^ 2 : ℕ) : ℝ) * k0 (m ^ c) /
        (((Lp m ^ 4 - 3 * Lp m ^ 2 : ℕ) : ℝ) + 1) / ((m - Tp m + 1 : ℕ) : ℝ) ≤
      24 * (KK c (Lp m) / (Lp m : ℝ) ^ 2) := by
  obtain ⟨hN, hNpos, -⟩ := N_facts hm
  obtain ⟨h0, hK⟩ := k0_bounds hm c
  obtain ⟨h2, -⟩ := real_facts hm
  have h3 := (levels hm).2.2.2.2.2.1
  have eA : ((3 * Lp m ^ 2 : ℕ) : ℝ) = 3 * (Lp m : ℝ) ^ 2 := by push_cast; ring
  have eD : ((Lp m ^ 4 - 3 * Lp m ^ 2 : ℕ) : ℝ) = (Lp m : ℝ) ^ 4 - 3 * (Lp m : ℝ) ^ 2 := by
    rw [Nat.cast_sub h3]; push_cast; ring
  rw [eA, eD]
  set x := (Lp m : ℝ)
  set N := ((m - Tp m + 1 : ℕ) : ℝ)
  have hx : 0 < x := by linarith
  have hx2 : 4 ≤ x ^ 2 := by nlinarith
  have hD : x ^ 4 / 4 ≤ x ^ 4 - 3 * x ^ 2 + 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)]
  have hKpos : 0 ≤ KK c x := le_trans h0 hK
  calc (m : ℝ) * (3 * x ^ 2) * k0 (m ^ c) / (x ^ 4 - 3 * x ^ 2 + 1) / N
      = ((m : ℝ) / N) * (3 * x ^ 2 * k0 (m ^ c) / (x ^ 4 - 3 * x ^ 2 + 1)) := by ring
    _ ≤ 2 * (3 * x ^ 2 * KK c x / (x ^ 4 / 4)) := by
        apply mul_le_mul ((div_le_iff₀ hNpos).2 (by linarith)) _
          (div_nonneg (mul_nonneg (by positivity) h0) (le_trans (by positivity) hD)) (by norm_num)
        exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hD
    _ = 24 * (KK c x / x ^ 2) := by field_simp; ring

theorem tendsto_B3b (c : ℕ) : Tendsto (fun m => B3b m c) atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ => Lp m ^ 2 + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_succ_of_le (Nat.le_self_pow two_ne_zero _)) tendsto_Lp
  have hg : Tendsto (fun m : ℕ => 2 * (2 * Real.pi) ^ 2 * (1 / 4 : ℝ) ^ (Lp m ^ 2 + 1) +
      8 * Real.log 2 * (24 * (KK c (Lp m) / (Lp m : ℝ) ^ 2))) atTop (𝓝 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).comp hpow).const_mul (2 * (2 * Real.pi) ^ 2)
    have h2 := (((lim_K_div_sq c).comp hLr).const_mul 24).const_mul (8 * Real.log 2)
    have h := h1.add h2
    rw [show 2 * (2 * Real.pi) ^ 2 * 0 + 8 * Real.log 2 * (24 * 0) = (0 : ℝ) by ring] at h
    exact h
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [eventually_ge_atTop 64] with m hm
    have h0 := (k0_bounds hm c).1
    unfold B3b
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    exact div_nonneg (div_nonneg (mul_nonneg (by positivity) h0) (by positivity)) (by positivity)
  · filter_upwards [eventually_ge_atTop 64] with m hm
    unfold B3b
    gcongr
    exact B3b_term_le hm c

private theorem uC_real {m : ℕ} (hm : 64 ≤ m) :
    (uC m : ℝ) ≤ Real.log ((Lp m : ℝ) + 1) / Real.log 2 ∧
      (Lp m : ℝ) / 2 ≤ ((Lp m - uC m : ℕ) : ℝ) + 1 ∧ (Lp m : ℝ) < 2 * 2 ^ uC m := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL := two_le_Lp hm
  have hu := two_mul_uC_le hm
  have hp : 2 ^ uC m ≤ Lp m := Nat.pow_log_le_self 2 (by omega)
  have hlt : Lp m < 2 ^ (uC m + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hl]
    have hp' : (2 : ℝ) ^ uC m ≤ (Lp m : ℝ) + 1 := by
      have : ((2 ^ uC m : ℕ) : ℝ) ≤ (Lp m : ℝ) := by exact_mod_cast hp
      push_cast at this; linarith
    have := Real.log_le_log (by positivity) hp'
    rwa [Real.log_pow] at this
  · rw [Nat.cast_sub (by omega)]
    have : (2 : ℝ) * uC m ≤ Lp m := by exact_mod_cast hu
    linarith
  · have : ((Lp m : ℕ) : ℝ) < ((2 ^ (uC m + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at this
    rw [pow_succ] at this
    linarith

theorem tendsto_Bc (c : ℕ) : Tendsto (fun m => Bc m c) atTop (𝓝 0) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hg : Tendsto (fun m : ℕ =>
      4 * (6 * (c : ℝ) / Real.log 2) * (Real.log ((Lp m : ℝ) + 1) ^ 1 / (Lp m : ℝ) *
        (1 / (Lp m : ℝ))) +
      4 / Real.log 2 * (Real.log ((Lp m : ℝ) + 1) * KK c (Lp m) / (Lp m : ℝ)) +
      2 * (1 / (Lp m : ℝ))) atTop (𝓝 0) := by
    have h1 := (((lim_logpow 1).mul lim_inv).const_mul (4 * (6 * (c : ℝ) / Real.log 2))).comp hLr
    have h2 := ((lim_logK c).const_mul (4 / Real.log 2)).comp hLr
    have h3 := (lim_inv.const_mul 2).comp hLr
    have h := (h1.add h2).add h3
    rw [show 4 * (6 * (c : ℝ) / Real.log 2) * (0 * 0) + 4 / Real.log 2 * 0 + 2 * 0 = 0 by ring]
      at h
    exact h
  refine squeeze_zero' ?_ ?_ hg
  · filter_upwards [eventually_ge_atTop 64] with m hm
    have h0 := (k0_bounds hm c).1
    have hY := (logb_bounds hm c).1
    unfold Bc
    refine add_nonneg (div_nonneg (add_nonneg (mul_nonneg (by positivity) hY) ?_)
      (by positivity)) (by positivity)
    exact div_nonneg (mul_nonneg (by positivity) h0) (by positivity)
  · filter_upwards [eventually_ge_atTop 64] with m hm
    obtain ⟨hN, hNpos, hT⟩ := N_facts hm
    obtain ⟨h0, hK⟩ := k0_bounds hm c
    obtain ⟨hY0, hY⟩ := logb_bounds hm c
    obtain ⟨h2, h6, -⟩ := real_facts hm
    obtain ⟨hu, hD, hpow⟩ := uC_real hm
    unfold Bc
    set x := (Lp m : ℝ)
    set N := ((m - Tp m + 1 : ℕ) : ℝ)
    set Y := Real.logb 2 (((m ^ c : ℕ) : ℝ))
    set u := (uC m : ℝ)
    set D := ((Lp m - uC m : ℕ) : ℝ) + 1
    have hx : 0 < x := by linarith
    have hKpos : 0 ≤ KK c x := le_trans h0 hK
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    have hN6 : x ^ 6 / 2 ≤ N := by linarith
    have hlx : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
    have t1 : (Tp m : ℝ) * Y / N ≤ 4 * (6 * (c : ℝ) / Real.log 2) *
        (Real.log (x + 1) ^ 1 / x * (1 / x)) := by
      calc (Tp m : ℝ) * Y / N ≤ (2 * x ^ 4) * (6 * (c : ℝ) / Real.log 2 * Real.log (x + 1)) /
            (x ^ 6 / 2) := by
            apply div_le_div₀ (mul_nonneg (by positivity) (mul_nonneg (by positivity) hlx)) _
              (by positivity) hN6
            exact mul_le_mul hT hY hY0 (by positivity)
        _ = _ := by field_simp; ring
    have t2 : (m : ℝ) * u * k0 (m ^ c) / D / N ≤
        4 / Real.log 2 * (Real.log (x + 1) * KK c x / x) := by
      calc (m : ℝ) * u * k0 (m ^ c) / D / N = ((m : ℝ) / N) * (u * k0 (m ^ c) / D) := by ring
        _ ≤ 2 * ((Real.log (x + 1) / Real.log 2) * KK c x / (x / 2)) := by
            apply mul_le_mul ((div_le_iff₀ hNpos).2 (by linarith)) _
              (div_nonneg (mul_nonneg hu0 h0) (by linarith)) (by norm_num)
            apply div_le_div₀ _ (mul_le_mul hu hK h0 _) (by positivity) hD
            · exact mul_nonneg (div_nonneg hlx hl.le) hKpos
            · exact div_nonneg hlx hl.le
        _ = _ := by field_simp; ring
    have t3 : (1 / 2 : ℝ) ^ uC m ≤ 2 * (1 / x) := by
      rw [one_div_pow, div_le_iff₀ (by positivity)]
      field_simp
      linarith
    linarith [add_div ((Tp m : ℝ) * Y) ((m : ℝ) * u * k0 (m ^ c) / D) N]

theorem tendsto_B3c (c : ℕ) : Tendsto (fun m => B3c m c) atTop (𝓝 0) := by
  have h := ((tendsto_Bc c).const_mul (4 * Real.log 2)).sqrt
  simpa [B3c] using h

theorem tendsto_B5 (c : ℕ) : Tendsto (fun m => B5 m c) atTop (𝓝 0) := by
  have h := ((((tendsto_B3b c).const_mul 2).add ((tendsto_Bc c).const_mul (4 * Real.log 2))).add
    (tendsto_B3a c)).const_mul 4
  simpa [B5] using h

end S3Lim

end

end QueueByStack.Analysis
