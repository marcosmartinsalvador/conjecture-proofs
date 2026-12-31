import conjectures.round_sorting.NumStep
import conjectures.round_sorting.NumUp

/-!
The lower bound for every fixed number of rounds.
-/

namespace Rounds

open Real

/-- The adversary survives `k` rounds, with the numbers of `nums`. -/
lemma survive {k n : ℕ} {Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)}
    (h1 : ∀ i σ τ, (∀ j < i, SameAnswers (Q j σ) σ τ) → Q i σ = Q i τ) {e : ℕ}
    (he : ∀ i σ, (Q i σ).edgeSet.ncard ≤ e) (hn : 6 ≤ n) {K Δ : ℕ} (hK : 3 ≤ K) (hΔ : 32 ^ k * (32 * e) ≤ Δ * (n / 4))
    (hKΔ : K ^ (2 * k) ≤ Δ) (hΔ0 : 0 < Δ)
    (hbig : ∀ i < k, 128 * Δ * (K : ℝ) ^ (2 * k) ≤ n / 8 * (log K / (256 * Δ)) ^ i) (i : ℕ) (hi : i ≤ k) :
    ∃ sd a, State Q sd i (K ^ (2 * i)) a ∧ (n : ℝ) / 8 * (log K / (256 * Δ)) ^ i ≤ ((K ^ (2 * i) * a : ℕ) : ℝ) := by
  induction i with
  | zero =>
    obtain ⟨sd, h⟩ := state_zero Q (by omega)
    refine ⟨sd, n / 4, by simpa using h, ?_⟩
    have a1 : n ≤ 8 * (n / 4) := by omega
    have a2 : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast a1
    rw [pow_zero, mul_one, mul_zero, pow_zero, one_mul]; linarith
  | succ i ih =>
    obtain ⟨sd, a, hS, ha⟩ := ih (by omega)
    have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hΔr : (0 : ℝ) < Δ := by exact_mod_cast hΔ0
    have hV0 : 0 < K ^ (2 * i) := by positivity
    have e1 : K ^ 2 * K ^ (2 * i) = K ^ (2 * (i + 1)) := by rw [← pow_add]; congr 1; ring
    have b1 : K ^ 2 * K ^ (2 * i) ≤ Δ := by
      rw [e1]; exact (Nat.pow_le_pow_right (by omega) (by omega)).trans hKΔ
    have b2 : 128 * Δ * K ^ 2 ≤ a := by
      have a1 := (hbig i (by omega)).trans ha
      have a2 : 128 * Δ * K ^ (2 * k) ≤ K ^ (2 * i) * a := by exact_mod_cast a1
      have a3 : K ^ (2 * i) * (128 * Δ * K ^ 2) ≤ K ^ (2 * i) * a := by
        calc K ^ (2 * i) * (128 * Δ * K ^ 2) = 128 * Δ * (K ^ 2 * K ^ (2 * i)) := by ring
          _ ≤ 128 * Δ * K ^ (2 * k) := by
            rw [e1]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
          _ ≤ _ := a2
      exact Nat.le_of_mul_le_mul_left a3 hV0
    obtain ⟨δ, g, a', J, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := nums hK hV0 b1 b2
    have ha0 : 0 < a := lt_of_lt_of_le (by positivity) b2
    refine ⟨sd, a', ?_, ?_⟩
    · rw [← e1]
      refine state_succ h1 he (by omega) hS hV0 ha0 c1 hΔ0 c2 c3 ?_ c4 c5 c6 c7
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hΔ
    · rw [← e1]
      have d1 : 0 ≤ log K := log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
      have d2 : (n : ℝ) / 8 * (log K / (256 * Δ)) ^ (i + 1) = (n / 8 * (log K / (256 * Δ)) ^ i) * log K / (256 * Δ) := by
        rw [pow_succ]; ring
      rw [d2, div_le_iff₀ (by positivity)]
      calc _ ≤ ((K ^ (2 * i) * a : ℕ) : ℝ) * log K := mul_le_mul_of_nonneg_right ha d1
        _ ≤ _ := c9
        _ = _ := by ring

/-- There is at least one question. -/
lemma one_le {k n : ℕ} (hn : 2 ≤ n) {m : ℝ} (h : SortsInRounds k n m) : 1 ≤ m := by
  obtain ⟨Q, h1, h2, h3⟩ := h
  by_contra hcon
  have h4 : ∀ σ i, (Q i σ).edgeSet.ncard = 0 := by
    intro σ i
    have a1 := h3 σ
    have a2 : ((Q i σ).edgeSet.ncard : ℝ) ≤ ∑ i, ((Q i σ).edgeSet.ncard : ℝ) :=
      Finset.single_le_sum (f := fun i => ((Q i σ).edgeSet.ncard : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    have a3 : ((Q i σ).edgeSet.ncard : ℝ) < 1 := by linarith
    have a4 : (Q i σ).edgeSet.ncard < 1 := by exact_mod_cast a3
    omega
  have h5 : ∀ K : SimpleGraph (Fin n), K.edgeSet.ncard = 0 → ∀ x y, ¬ K.Adj x y := by
    intro K hK x y hxy
    rw [Set.ncard_eq_zero (Set.toFinite _)] at hK
    have : s(x, y) ∈ K.edgeSet := hxy
    rw [hK] at this; exact this
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have h6 := h2 1 (Equiv.swap a b) fun i x y hxy => absurd hxy (h5 _ (h4 1 i) x y)
  have h7 := congrArg (fun σ : Equiv.Perm (Fin n) => σ a) h6
  simp [a, b] at h7

/-- Powers of the logarithm are small. -/
lemma log_pow_small (q : ℕ) {w : ℝ} (hw : 0 < w) : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → w * (log n) ^ q ≤ n := by
  have h1 := (isLittleO_pow_log_id_atTop (n := q)).def (show 0 < 1 / w by positivity)
  have h2 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually h1
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp h2
  refine ⟨n0, fun n hn => ?_⟩
  have h3 := hn0 n hn
  simp only [norm_eq_abs, id] at h3
  rw [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n), div_mul_eq_mul_div, one_mul, le_div_iff₀ hw] at h3
  have h4 := le_abs_self ((log n) ^ q)
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The lower bound for large `n`. -/
lemma lower_big (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ m : ℝ, SortsInRounds (k + 1) n m →
    c * size (k + 1) n ≤ m := by
  -- the constants
  set θ : ℝ := 1 / (16 * (k + 1) ^ 2) with hθ
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]; nlinarith
  set R : ℝ := 8 * 32 ^ (k + 1) with hR
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ 32 ^ (k + 1) := one_le_pow₀ (by norm_num)
    linarith
  set C1 : ℝ := 16 * 32 ^ k * (512 * R) ^ k with hC1
  have hC11 : 1 ≤ C1 := by
    have a1 : (1 : ℝ) ≤ 32 ^ k := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ (512 * R) ^ k := one_le_pow₀ (by linarith)
    nlinarith
  set c : ℝ := θ ^ k / (2 * C1) with hc
  have hθk : 0 < θ ^ k := by positivity
  have hθk1 : θ ^ k ≤ 1 := pow_le_one₀ hθ0.le hθ1
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by positivity)]; linarith
  have hcC : C1 * c < θ ^ k := by
    have : C1 * c = θ ^ k / 2 := by rw [hc]; field_simp
    rw [this]; linarith
  set w : ℝ := 1 / (R * c) + 1024 * (512 * R) ^ k + 9 ^ (2 * (k + 1)) with hw
  have hwa : 0 < 1 / (R * c) := by positivity
  have hwb : 0 < 1024 * (512 * R) ^ k := by positivity
  have hwc : (1 : ℝ) ≤ 9 ^ (2 * (k + 1)) := one_le_pow₀ (by norm_num)
  have hw1 : 1 ≤ w := by linarith
  obtain ⟨n1, hn1⟩ := log_pow_small (2 * k * (k + 1) + 1) (show 0 < w ^ (2 * (k + 1)) by positivity)
  refine ⟨c, hc0, max n1 6, fun n hn m hm => ?_⟩
  have hn6 : 6 ≤ n := (le_max_right _ _).trans hn
  have hlog := hn1 n ((le_max_left _ _).trans hn)
  have hnr : (6 : ℝ) ≤ n := by exact_mod_cast hn6
  have hn0 : (0 : ℝ) < n := by linarith
  set L := log n with hL
  have hL1 : 1 ≤ L := by
    rw [hL, le_log_iff_exp_le hn0]; have := exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hq0 : 0 < n / L := by positivity
  -- the number `y`
  set y := (n / L) ^ (1 / ((k + 1 : ℕ) : ℝ)) with hy
  have hy0 : 0 < y := rpow_pos_of_pos hq0 _
  have hyp : y ^ (k + 1) = n / L := by
    rw [hy, one_div, rpow_inv_natCast_pow hq0.le (by omega)]
  have hyn : y ^ (k + 1) * L = n := by rw [hyp]; field_simp
  rw [size_y (by omega) hy0 hyn]
  -- `z ^ (4 (k + 1)) = y`
  set z := y ^ (1 / ((4 * (k + 1) : ℕ) : ℝ)) with hz
  have hz0 : 0 < z := rpow_pos_of_pos hy0 _
  have hzy : z ^ (4 * (k + 1)) = y := by
    rw [hz, one_div, rpow_inv_natCast_pow hy0.le (by omega)]
  set s := z ^ (2 * (k + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hsy : s * s = y := by rw [hs, ← pow_add, ← hzy]; congr 1; ring
  have hsw : w * L ^ k ≤ s := by
    have a1 : (w * L ^ k) ^ 2 ≤ s ^ 2 := by
      rw [sq s, hsy]
      refine le_of_pow_le_pow_left₀ (n := k + 1) (by omega) hy0.le ?_
      rw [hyp, le_div_iff₀ hL0]
      calc ((w * L ^ k) ^ 2) ^ (k + 1) * L = w ^ (2 * (k + 1)) * L ^ (2 * k * (k + 1) + 1) := by
            rw [← pow_mul, mul_pow, ← pow_mul, pow_succ, mul_assoc]; congr 3; ring
        _ ≤ n := hlog
    exact le_of_pow_le_pow_left₀ (by norm_num) hs0.le a1
  have hLk : 1 ≤ L ^ k := one_le_pow₀ hL1
  have hws : w ≤ s := by nlinarith
  have hz9 : 9 ≤ z := by
    refine le_of_pow_le_pow_left₀ (n := 2 * (k + 1)) (by omega) hz0.le ?_
    rw [← hs]; linarith
  have hs1 : 1 ≤ s := hw1.trans hws
  have hsy' : s ≤ y := by rw [← hsy]; nlinarith
  have hy1 : 1 ≤ y := hs1.trans hsy'
  -- `K`
  set K := ⌊z⌋₊ with hK
  have hK1 : (K : ℝ) ≤ z := Nat.floor_le hz0.le
  have hK2 : z / 2 ≤ K := by
    have := Nat.lt_floor_add_one z; rw [← hK] at this; linarith
  have hK3 : 3 ≤ K := by
    have : 9 ≤ K := Nat.le_floor (by exact_mod_cast hz9)
    omega
  have hK0 : (0 : ℝ) < K := by linarith
  have hlogy : L / (2 * (k + 1)) ≤ log y := by
    have a1 : log y = (L - log L) / (k + 1) := by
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
    have a3 : L / (2 * (k + 1)) ≤ 4 * (k + 1) * (2 * log K) := by
      rw [a1] at hlogy; exact hlogy.trans (mul_le_mul_of_nonneg_left a2 (by positivity))
    rw [div_le_iff₀ (by positivity)] at a3
    rw [hθ, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    calc L ≤ 4 * (k + 1) * (2 * log K) * (2 * (k + 1)) := a3
      _ = _ := by ring
  have hlogK1 : 1 ≤ log K := by
    rw [le_log_iff_exp_le hK0]; have := exp_one_lt_d9
    have : (3 : ℝ) ≤ K := by exact_mod_cast hK3
    linarith
  -- `Δ`
  set E := R * c * (y * L) with hE
  have hE1 : s ≤ E := by
    have a1 : 1 ≤ R * c * s := by
      have : 1 / (R * c) ≤ s := by linarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at this
    calc s = 1 * s := (one_mul s).symm
      _ ≤ (R * c * s) * s := mul_le_mul_of_nonneg_right a1 hs0.le
      _ = R * c * (y * 1) := by rw [← hsy]; ring
      _ ≤ _ := by rw [hE]; gcongr
  set Δ := ⌈E⌉₊ with hΔ
  have hΔ1 : E ≤ Δ := Nat.le_ceil _
  have hΔ2 : (Δ : ℝ) ≤ 2 * E := by
    have := Nat.ceil_lt_add_one (show 0 ≤ E by linarith); rw [← hΔ] at this; linarith
  have hΔr : (1 : ℝ) ≤ Δ := by linarith
  have hΔ0 : 0 < Δ := by exact_mod_cast (by linarith : (0 : ℝ) < Δ)
  have hΔ3 : 256 * (Δ : ℝ) ≤ 512 * R * (y * L) := by
    have : E ≤ R * (y * L) := by
      rw [hE]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hKs : (K : ℝ) ^ (2 * k) ≤ s := by
    calc (K : ℝ) ^ (2 * k) ≤ z ^ (2 * k) := pow_le_pow_left₀ hK0.le hK1 _
      _ ≤ s := pow_le_pow_right₀ (by linarith) (by omega)
  -- the method
  by_contra hcon
  push Not at hcon
  obtain ⟨Q, h1, h2, h3⟩ := hm
  have hm0 : 0 ≤ m := (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _).trans (h3 1)
  set e := ⌊m⌋₊ with he
  have he1 : (e : ℝ) ≤ m := Nat.floor_le hm0
  have hed : ∀ i σ, (Q i σ).edgeSet.ncard ≤ e := by
    intro i σ
    refine Nat.le_floor ((Finset.single_le_sum (f := fun i => ((Q i σ).edgeSet.ncard : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)).trans (h3 σ))
  have hn4 : (n : ℝ) / 8 ≤ ((n / 4 : ℕ) : ℝ) := by
    have a1 : n ≤ 8 * (n / 4) := by omega
    have a2 : (n : ℝ) ≤ 8 * ((n / 4 : ℕ) : ℝ) := by exact_mod_cast a1
    linarith
  have hem : (e : ℝ) ≤ c * (n * (y * L)) := by linarith
  have f1 : 32 ^ k * (32 * e) ≤ Δ * (n / 4) := by
    have a1 : (32 : ℝ) ^ k * (32 * e) ≤ Δ * ((n / 4 : ℕ) : ℝ) := by
      calc (32 : ℝ) ^ k * (32 * e) ≤ 32 ^ k * (32 * (c * (n * (y * L)))) := by gcongr
        _ = E * (n / 8) := by rw [hE, hR, pow_succ]; ring
        _ ≤ _ := mul_le_mul hΔ1 hn4 (by positivity) (by positivity)
    exact_mod_cast a1
  have f2 : K ^ (2 * k) ≤ Δ := by
    have : (K : ℝ) ^ (2 * k) ≤ Δ := hKs.trans (hE1.trans hΔ1)
    exact_mod_cast this
  have f3 : ∀ i < k, 128 * Δ * (K : ℝ) ^ (2 * k) ≤ n / 8 * (log K / (256 * Δ)) ^ i := by
    intro i hi
    have a1 : (1 : ℝ) ≤ 256 * Δ := by linarith
    have a2 : 1 / (256 * (Δ : ℝ)) ^ i ≤ (log K / (256 * Δ)) ^ i := by
      rw [div_pow]; gcongr; exact one_le_pow₀ hlogK1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left a2 (by positivity))
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have a3 : (Δ : ℝ) * (256 * Δ) ^ i ≤ (256 * Δ) ^ k := by
      calc (Δ : ℝ) * (256 * Δ) ^ i ≤ (256 * Δ) * (256 * Δ) ^ i := by gcongr; linarith
        _ = (256 * Δ) ^ (i + 1) := by ring
        _ ≤ _ := pow_le_pow_right₀ a1 hi
    have a4 : (256 * (Δ : ℝ)) ^ k ≤ (512 * R) ^ k * (y ^ k * L ^ k) := by
      calc (256 * (Δ : ℝ)) ^ k ≤ (512 * R * (y * L)) ^ k := pow_le_pow_left₀ (by linarith) hΔ3 k
        _ = _ := by rw [mul_pow, mul_pow y]
    have a5 : 1024 * (512 * R) ^ k * L ^ k ≤ s := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hsw
      linarith
    have a6 : 1024 * ((512 * R) ^ k * (y ^ k * L ^ k)) * s ≤ n := by
      calc 1024 * ((512 * R) ^ k * (y ^ k * L ^ k)) * s = (1024 * (512 * R) ^ k * L ^ k) * s * y ^ k := by ring
        _ ≤ s * s * y ^ k := by gcongr
        _ = y ^ (k + 1) * 1 := by rw [hsy]; ring
        _ ≤ y ^ (k + 1) * L := by gcongr
        _ = n := hyn
    calc 128 * Δ * (K : ℝ) ^ (2 * k) * (256 * Δ) ^ i = 128 * (Δ * (256 * Δ) ^ i) * K ^ (2 * k) := by ring
      _ ≤ 128 * ((512 * R) ^ k * (y ^ k * L ^ k)) * s := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (a3.trans a4) (by norm_num)) hKs (by positivity) (by positivity)
      _ ≤ n / 8 := by linarith
  obtain ⟨sd, a, hS, ha⟩ := survive h1 hed hn6 hK3 f1 f2 hΔ0 f3 k le_rfl
  have hlast := state_last h1 h2 hed hS
  -- the contradiction
  have g1 : (n : ℝ) / 8 * (4 * (n / 8 * (log K / (256 * Δ)) ^ k)) ≤ 32 ^ k * (c * (n * (y * L))) := by
    have a1 : (((n / 4 : ℕ) : ℝ)) * (4 * ((K ^ (2 * k) * a : ℕ) : ℝ)) ≤ 32 ^ k * e := by exact_mod_cast hlast
    calc _ ≤ (((n / 4 : ℕ) : ℝ)) * (4 * ((K ^ (2 * k) * a : ℕ) : ℝ)) := by
          refine mul_le_mul hn4 (mul_le_mul_of_nonneg_left ha (by norm_num)) ?_ (Nat.cast_nonneg _)
          have : 0 ≤ log K / (256 * Δ) := by positivity
          positivity
      _ ≤ 32 ^ k * e := a1
      _ ≤ _ := mul_le_mul_of_nonneg_left hem (by positivity)
  have g2 : (n : ℝ) * (θ * L) ^ k ≤ 16 * 32 ^ k * (c * (y * L)) * (256 * Δ) ^ k := by
    have a0 : (0 : ℝ) < (256 * Δ) ^ k := by positivity
    have a1 : (n : ℝ) * ((log K) ^ k / (256 * Δ) ^ k) ≤ 16 * 32 ^ k * (c * (y * L)) := by
      rw [div_pow] at g1
      have : (n : ℝ) * (n * ((log K) ^ k / (256 * Δ) ^ k)) ≤ n * (16 * 32 ^ k * (c * (y * L))) := by linarith
      exact le_of_mul_le_mul_left this hn0
    rw [← mul_div_assoc, div_le_iff₀ a0] at a1
    refine le_trans ?_ a1
    gcongr
  have g3 : (256 * (Δ : ℝ)) ^ k ≤ (512 * R) ^ k * (y * L) ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hΔ3 k
  have g4 : (y * L) ^ (k + 1) = n * L ^ k := by
    rw [mul_pow, pow_succ L, ← hyn]; ring
  have g5 : (n * L ^ k) * θ ^ k ≤ (n * L ^ k) * (C1 * c) := by
    calc (n * L ^ k) * θ ^ k = n * (θ * L) ^ k := by rw [mul_pow]; ring
      _ ≤ 16 * 32 ^ k * (c * (y * L)) * (256 * Δ) ^ k := g2
      _ ≤ 16 * 32 ^ k * (c * (y * L)) * ((512 * R) ^ k * (y * L) ^ k) := by gcongr
      _ = C1 * c * (y * L) ^ (k + 1) := by rw [hC1]; ring
      _ = _ := by rw [g4]; ring
  have g6 := le_of_mul_le_mul_left g5 (by positivity)
  linarith

/-- The lower bound. -/
theorem lower (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ m : ℝ, SortsInRounds (k + 1) n m → c * size (k + 1) n ≤ m := by
  obtain ⟨c, hc, n0, h⟩ := lower_big k
  set Z : ℝ := (n0 : ℝ) ^ (1 + 1 / ((k + 1 : ℕ) : ℝ)) * (log n0) ^ (1 - 1 / ((k + 1 : ℕ) : ℝ)) with hZ
  have hZ0 : 0 ≤ Z := by
    have : 0 ≤ log (n0 : ℝ) := log_natCast_nonneg n0
    positivity
  refine ⟨min c (1 / (1 + Z)), lt_min hc (by positivity), fun n hn m hm => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ size (k + 1) n := by have := size_big (k := k) hn; linarith
  rcases le_or_gt n0 n with h1 | h1
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (h n h1 m hm)
  · refine le_trans ?_ (one_le hn hm)
    have h2 : (n : ℝ) ≤ n0 := by exact_mod_cast h1.le
    have h3 : size (k + 1) n ≤ Z := size_le hn h2 (log_le_log (by linarith) h2)
    calc _ ≤ 1 / (1 + Z) * Z := mul_le_mul (min_le_right _ _) h3 hs (by positivity)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith

end Rounds
