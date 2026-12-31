import conjectures.round_sorting.Down

/-!
The numbers for one round of the adversary: `K` levels squared more in each round, and `log K` gained in the size.
-/

namespace Rounds

open Real

/-- A small loss in each of `t` steps leaves a share `1 / K`. -/
lemma loss {K g δ t : ℕ} (hK : 0 < K) (hg0 : 0 < g) (gδ : 16 * (δ : ℝ) ≤ g) (h : (t : ℝ) * (2 * δ) ≤ log K * g) :
    g ^ t ≤ K * (g - δ) ^ t := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  have hδg : δ ≤ g := by
    have : (δ : ℝ) ≤ g := by have : (0 : ℝ) ≤ δ := by positivity
                             linarith
    exact_mod_cast this
  have b1 : (δ : ℝ) / g ≤ 1 / 16 := by rw [div_le_iff₀ hgr]; linarith
  have b0 : 0 ≤ (δ : ℝ) / g := by positivity
  have b2 : exp (-(2 * (δ / g))) ≤ 1 - (δ : ℝ) / g := by
    have a0 : 0 < 1 - (δ : ℝ) / g := by linarith
    rw [← le_log_iff_exp_le a0]
    refine le_trans ?_ (one_sub_inv_le_log_of_pos a0)
    have a3 : (1 - (δ : ℝ) / g)⁻¹ ≤ 1 + 2 * (δ / g) := by
      rw [inv_le_iff_one_le_mul₀ a0]; nlinarith
    linarith
  have b3 : exp (-log K) ≤ (1 - (δ : ℝ) / g) ^ t := by
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le b2 t)
    rw [← exp_nat_mul, exp_le_exp]
    have a1 : (t : ℝ) * (2 * (δ / g)) ≤ log K := by
      have a2 : (t : ℝ) * (2 * (δ / g)) = (t * (2 * δ)) / g := by ring
      rw [a2, div_le_iff₀ hgr]; exact h
    linarith
  have b4 : 1 ≤ K * (1 - (δ : ℝ) / g) ^ t := by
    have a1 : exp (-log K) = (K : ℝ)⁻¹ := by rw [exp_neg, exp_log hKr]
    rw [a1] at b3
    calc (1 : ℝ) = K * (K : ℝ)⁻¹ := (mul_inv_cancel₀ hKr.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left b3 hKr.le
  have b5 : ((g - δ : ℕ) : ℝ) = g * (1 - (δ : ℝ) / g) := by
    push_cast [hδg]; field_simp
  have b6 : ((g ^ t : ℕ) : ℝ) ≤ ((K * (g - δ) ^ t : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, b5, mul_pow]
    calc (g : ℝ) ^ t = g ^ t * 1 := (mul_one _).symm
      _ ≤ g ^ t * (K * (1 - (δ : ℝ) / g) ^ t) := mul_le_mul_of_nonneg_left b4 (by positivity)
      _ = _ := by ring
  exact_mod_cast b6

set_option maxHeartbeats 600000 in
lemma nums {K V a Δ : ℕ} (hK : 3 ≤ K) (hV : 0 < V) (h1 : K ^ 2 * V ≤ Δ) (h2 : 128 * Δ * K ^ 2 ≤ a) :
    ∃ δ g a' J : ℕ, 0 < δ ∧ δ < g ∧ Δ ≤ V * δ ∧
      g ^ (2 * (K ^ 2 * V) * a') ≤ K * (g - δ) ^ (2 * (K ^ 2 * V) * a') ∧
      4 * (J * (2 * (K ^ 2 * V) * a') + (g + 2 * (K ^ 2 * V) * a' + a' * Δ)) ≤ 3 * a ∧
      4 * (J * (2 * (K ^ 2 * V) * a') + K * (1 + 2 * (K ^ 2 * V) * a' + a' * Δ)) ≤ 3 * a ∧
      a ≤ 16 * (J * (K ^ 2 * V * a')) ∧ 0 < a' ∧ ((V * a : ℕ) : ℝ) * log K ≤ 256 * Δ * ((K ^ 2 * V * a' : ℕ) : ℝ) := by
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hVr : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have h1r : (K : ℝ) ^ 2 * V ≤ Δ := by exact_mod_cast h1
  have h2r : 128 * (Δ : ℝ) * K ^ 2 ≤ a := by exact_mod_cast h2
  have hK2 : (9 : ℝ) ≤ K ^ 2 := by nlinarith
  have hΔ9 : (9 : ℝ) ≤ Δ := by nlinarith
  have hΔ0 : (0 : ℝ) < Δ := by linarith
  have ha0 : (0 : ℝ) < a := by nlinarith
  set lam := log K with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam, le_log_iff_exp_le (by linarith)]; have := exp_one_lt_d9; linarith
  have hlamK : lam ≤ K := by have := log_le_sub_one_of_pos (show (0 : ℝ) < K by linarith); linarith
  -- `δ`
  set δ := ⌈(Δ : ℝ) / V⌉₊ with hδ
  have d1 : (Δ : ℝ) / V ≤ δ := Nat.le_ceil _
  have d0 : (9 : ℝ) ≤ Δ / V := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have d2 : (δ : ℝ) ≤ 2 * (Δ / V) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (Δ : ℝ) / V by linarith); rw [← hδ] at this; linarith
  have d3 : (Δ : ℝ) ≤ V * δ := by rw [div_le_iff₀ (by linarith)] at d1; linarith
  have d4 : (δ : ℝ) * V ≤ 2 * Δ := by
    have := mul_le_mul_of_nonneg_right d2 (show (0 : ℝ) ≤ V by linarith)
    rwa [mul_assoc, div_mul_cancel₀ _ (by linarith : (V : ℝ) ≠ 0)] at this
  have dK : (K : ℝ) ^ 2 ≤ δ := by
    refine le_trans ?_ d1; rw [le_div_iff₀ (by linarith)]; exact h1r
  have dr0 : (0 : ℝ) < δ := by linarith
  have dΔ : (δ : ℝ) ≤ 2 * Δ := by nlinarith
  -- `g`
  set g := a / 4 with hg
  have g1 : 4 * g ≤ a := Nat.mul_div_le a 4
  have g2 : (a : ℝ) / 8 ≤ g := by
    have a1 : a ≤ 4 * g + 3 := by omega
    have a2 : (a : ℝ) ≤ 4 * g + 3 := by exact_mod_cast a1
    nlinarith
  have hg0 : (0 : ℝ) < g := by linarith
  have gδ : 16 * (δ : ℝ) ≤ g := by nlinarith
  -- `a'`
  set V' := K ^ 2 * V with hV'
  have hV'r : ((V' : ℕ) : ℝ) = K ^ 2 * V := by rw [hV']; push_cast; ring
  have hV'0 : (0 : ℝ) < V' := by rw [hV'r]; positivity
  set X := (a : ℝ) * lam / (64 * δ * V') with hX
  have hden : (0 : ℝ) < 64 * δ * V' := by positivity
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ hden, one_mul]
    have a1 : (64 * δ * V' : ℝ) ≤ a * 1 := by
      calc (64 * δ * V' : ℝ) = 64 * (δ * V) * K ^ 2 := by rw [hV'r]; ring
        _ ≤ 64 * (2 * Δ) * K ^ 2 := by gcongr
        _ = 128 * Δ * K ^ 2 := by ring
        _ ≤ a * 1 := by linarith
    exact a1.trans (mul_le_mul_of_nonneg_left hlam1 ha0.le)
  set a' := ⌊X⌋₊ with ha'
  have x1 : (a' : ℝ) ≤ X := Nat.floor_le (by linarith)
  have x2 : X / 2 ≤ a' := by
    have a1 := Nat.lt_floor_add_one X
    rw [← ha'] at a1
    have a2 : (1 : ℝ) ≤ a' := by exact_mod_cast Nat.one_le_floor_iff _ |>.mpr hX1
    linarith
  have x0 : 0 < a' := by
    have : (0 : ℝ) < a' := by linarith
    exact_mod_cast this
  -- `t`
  set t := 2 * V' * a' with ht
  have htr : (t : ℝ) = 2 * V' * a' := by rw [ht]; push_cast; ring
  have t1 : (t : ℝ) * (32 * δ) ≤ a * lam := by
    have a1 : (a' : ℝ) * (64 * δ * V') ≤ a * lam := by rwa [hX, le_div_iff₀ hden] at x1
    rw [htr]; linarith
  have t2 : 8 * K * (t : ℝ) ≤ a := by
    have a1 : (8 * K * (t : ℝ)) * (32 * δ) ≤ a * (32 * δ) := by
      calc (8 * K * (t : ℝ)) * (32 * δ) = 8 * K * (t * (32 * δ)) := by ring
        _ ≤ 8 * K * (a * lam) := by gcongr
        _ ≤ 8 * K * (a * K) := by gcongr
        _ = a * (8 * K ^ 2) := by ring
        _ ≤ a * (32 * δ) := by refine mul_le_mul_of_nonneg_left ?_ ha0.le; linarith
    exact le_of_mul_le_mul_right a1 (by positivity)
  have t3 : 4 * K * ((a' : ℝ) * Δ) ≤ a := by
    have a1 : (a' : ℝ) * (64 * δ * V') ≤ a * lam := by rwa [hX, le_div_iff₀ hden] at x1
    have a2 : (a' : ℝ) * (64 * Δ * K ^ 2) ≤ a * K := by
      calc (a' : ℝ) * (64 * Δ * K ^ 2) ≤ (a' : ℝ) * (64 * (V * δ) * K ^ 2) := by gcongr
        _ = (a' : ℝ) * (64 * δ * V') := by rw [hV'r]; ring
        _ ≤ a * lam := a1
        _ ≤ a * K := by gcongr
    have a3 : (4 * K * ((a' : ℝ) * Δ)) * K ≤ a * K := by
      have : 0 ≤ (a' : ℝ) * Δ * K ^ 2 := by positivity
      nlinarith
    exact le_of_mul_le_mul_right a3 (by linarith)
  have t2n : 8 * K * t ≤ a := by exact_mod_cast t2
  have t3n : 4 * K * (a' * Δ) ≤ a := by exact_mod_cast t3
  have t4n : 8 * K ≤ a := by
    have : (8 * K : ℝ) ≤ a := by nlinarith
    exact_mod_cast this
  have ht0 : 0 < t := by
    have : 0 < V' := by exact_mod_cast hV'0
    positivity
  have t5n : 24 * t ≤ a := le_trans (Nat.mul_le_mul_right _ (by omega : 24 ≤ 8 * K)) t2n
  have t6n : 12 * (a' * Δ) ≤ a := le_trans (Nat.mul_le_mul_right _ (by omega : 12 ≤ 4 * K)) t3n
  -- `J`
  set J := a / (4 * t) with hJ
  have j1 : 4 * (J * t) ≤ a := by
    have := Nat.div_mul_le_self a (4 * t); rw [← hJ] at this
    calc 4 * (J * t) = J * (4 * t) := by ring
      _ ≤ a := this
  have j2 : a ≤ 8 * (J * t) := by
    have := Nat.lt_div_mul_add (a := a) (show 0 < 4 * t by omega)
    rw [← hJ] at this
    have e1 : J * (4 * t) = 4 * (J * t) := by ring
    omega
  have hδg : δ < g := by
    have : (δ : ℝ) < g := by linarith
    exact_mod_cast this
  refine ⟨δ, g, a', J, by exact_mod_cast dr0, hδg, by exact_mod_cast d3, ?_, ?_, ?_, ?_, x0, ?_⟩
  · refine loss (by omega) (by omega) gδ ?_
    rw [← ht]
    have a3 : lam * (a / 8) ≤ lam * g := mul_le_mul_of_nonneg_left g2 (by linarith)
    have a4 : (t : ℝ) * (2 * δ) * 16 ≤ a * lam := by linarith
    have a5 : lam * (a / 8) = a * lam / 8 := by ring
    have a6 : 0 ≤ (a : ℝ) * lam := by positivity
    linarith
  · rw [← ht]; omega
  · rw [← ht]
    have e1 : K * (1 + t + a' * Δ) = K + K * t + K * (a' * Δ) := by ring
    rw [e1]
    have e2 : 8 * K * t = 8 * (K * t) := by ring
    have e3 : 4 * K * (a' * Δ) = 4 * (K * (a' * Δ)) := by ring
    omega
  · have e1 : 16 * (J * (V' * a')) = 8 * (J * t) := by rw [ht]; ring
    rw [e1]; exact j2
  · have b1 : (a : ℝ) * lam ≤ a' * (128 * δ * V') := by
      have : X / 2 * (128 * δ * V') ≤ a' * (128 * δ * V') := mul_le_mul_of_nonneg_right x2 (by positivity)
      have e : X / 2 * (128 * δ * V') = a * lam := by rw [hX]; field_simp; norm_num
      linarith
    push_cast
    calc (V * a : ℝ) * lam = V * (a * lam) := by ring
      _ ≤ V * (a' * (128 * δ * V')) := by gcongr
      _ = 128 * (δ * V) * (V' * a') := by ring
      _ ≤ 128 * (2 * Δ) * (V' * a') := by gcongr
      _ = _ := by ring

end Rounds
