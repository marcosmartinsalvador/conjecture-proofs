import conjectures.round_selection.AdvAll

/-!
The numbers for one round of the adversary for the middle place.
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

/-- A small gain in each of `t` steps gives at most a factor `K`. -/
lemma gain {K g δ t : ℕ} (hK : 0 < K) (hg0 : 0 < g) (h : (t : ℝ) * δ ≤ log K * g) : (g + δ) ^ t ≤ K * g ^ t := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  have b3 : (1 + (δ : ℝ) / g) ^ t ≤ K := by
    calc (1 + (δ : ℝ) / g) ^ t ≤ (exp (δ / g)) ^ t := by
          refine pow_le_pow_left₀ (by positivity) ?_ t
          have := add_one_le_exp ((δ : ℝ) / g); linarith
      _ = exp (t * (δ / g)) := (exp_nat_mul _ _).symm
      _ ≤ exp (log K) := by
          rw [exp_le_exp, ← mul_div_assoc, div_le_iff₀ hgr]; exact h
      _ = K := exp_log hKr
  have b6 : (((g + δ) ^ t : ℕ) : ℝ) ≤ ((K * g ^ t : ℕ) : ℝ) := by
    push_cast
    calc ((g : ℝ) + δ) ^ t = g ^ t * (1 + (δ : ℝ) / g) ^ t := by rw [← mul_pow]; congr 1; field_simp
      _ ≤ g ^ t * K := mul_le_mul_of_nonneg_left b3 (by positivity)
      _ = _ := by ring
  exact_mod_cast b6

set_option maxHeartbeats 1000000 in
lemma nums {K V a e g : ℕ} (hK : 3 ≤ K) (hV : 0 < V) (ha : 0 < a) (hg : g ≤ 8 * K)
    (h1 : 2 * (K ^ 2 * V) * (V * a) ≤ 4 * e) (h2 : 1024 * e * (K ^ 2 * V) ≤ (V * a) ^ 2) :
    ∃ Δ c a' : ℕ, 0 < Δ ∧ 4 * e ≤ Δ * (V * a) ∧ 2 * Δ < c ∧ 0 < a' ∧
      c + 4 * (K ^ 2 * V * a') * (1 + g) ≤ V * a ∧
      (c + 2 * Δ) ^ (4 * (K ^ 2 * V * a')) ≤ K * c ^ (4 * (K ^ 2 * V * a')) ∧
      c ^ (4 * (K ^ 2 * V * a')) ≤ K * (c - 2 * Δ) ^ (4 * (K ^ 2 * V * a')) ∧
      2 * K * (1 + K ^ 2 * V * a' + a' * Δ) ≤ a ∧
      log K * ((V * a : ℕ) : ℝ) ^ 2 ≤ 1024 * e * ((K ^ 2 * V * a' : ℕ) : ℝ) := by
  have hKr : (3 : ℝ) ≤ K := by exact_mod_cast hK
  have hVr : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  obtain ⟨S, hS⟩ : ∃ S, S = V * a := ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V', V' = K ^ 2 * V := ⟨_, rfl⟩
  rw [← hS, ← hV'] at h1 h2 ⊢
  have hSr : (S : ℝ) = V * a := by rw [hS]; push_cast; ring
  have hV'r : (V' : ℝ) = K ^ 2 * V := by rw [hV']; push_cast; ring
  have hS1 : (1 : ℝ) ≤ S := by rw [hSr]; nlinarith
  have hS0 : 0 < S := by exact_mod_cast (by linarith : (0 : ℝ) < S)
  have hV'9 : (9 : ℝ) ≤ V' := by rw [hV'r]; nlinarith
  have h1r : 2 * (V' : ℝ) * S ≤ 4 * e := by exact_mod_cast h1
  have h2r : 1024 * (e : ℝ) * V' ≤ S ^ 2 := by exact_mod_cast h2
  set lam := log K with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam, le_log_iff_exp_le (by linarith)]; have := exp_one_lt_d9; linarith
  have hlamK : lam ≤ K := by have := log_le_sub_one_of_pos (show (0 : ℝ) < K by linarith); linarith
  -- `Δ`
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = 4 * e / S + 1 := ⟨_, rfl⟩
  have d1 : 4 * e ≤ Δ * S := by rw [hΔ]; exact (Nat.lt_div_mul_add hS0).le.trans (by rw [add_mul, one_mul])
  have d2 : (Δ : ℝ) * S ≤ 4 * e + S := by
    have : Δ * S ≤ 4 * e + S := by rw [hΔ, add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    exact_mod_cast this
  have d1r : 4 * (e : ℝ) ≤ Δ * S := by exact_mod_cast d1
  have d3 : (Δ : ℝ) * S ≤ 8 * e := by nlinarith
  have d4 : 2 * (V' : ℝ) ≤ Δ := le_of_mul_le_mul_right (h1r.trans d1r) (by linarith)
  have d5 : 128 * (Δ : ℝ) * V' ≤ S := by
    have : 128 * (Δ : ℝ) * V' * S ≤ S * S := by
      calc 128 * (Δ : ℝ) * V' * S = 128 * V' * (Δ * S) := by ring
        _ ≤ 128 * V' * (8 * e) := by gcongr
        _ = 1024 * e * V' := by ring
        _ ≤ _ := by rw [← sq]; exact h2r
    exact le_of_mul_le_mul_right this (by linarith)
  have hΔ0 : (0 : ℝ) < Δ := by linarith
  -- `c`
  obtain ⟨c, hc⟩ : ∃ c, c = S / 2 := ⟨_, rfl⟩
  have hS2 : (1152 : ℝ) ≤ S := by nlinarith
  have hS2' : 1152 ≤ S := by exact_mod_cast hS2
  have c1 : (S : ℝ) ≤ 4 * c := by
    have : S ≤ 4 * c := by omega
    exact_mod_cast this
  have c2 : 2 * c ≤ S := by omega
  have c3 : 32 * (Δ : ℝ) ≤ c := by nlinarith
  have hc0 : 0 < c := by omega
  -- `a'`
  set q := lam * S / (64 * Δ * V') with hq
  set a' := ⌊q⌋₊ with ha'
  have q1 : 2 ≤ q := by
    rw [hq, le_div_iff₀ (by positivity)]; nlinarith
  have a1 : (a' : ℝ) ≤ q := Nat.floor_le (by linarith)
  have a2 : q ≤ 2 * a' := by have := Nat.lt_floor_add_one q; rw [← ha'] at this; linarith
  have a3 : 64 * Δ * V' * (a' : ℝ) ≤ lam * S := by
    rw [hq, le_div_iff₀ (by positivity)] at a1; linarith
  have a4 : lam * S ≤ 128 * Δ * V' * a' := by
    rw [hq, div_le_iff₀ (by positivity)] at a2; linarith
  have a0 : 0 < a' := by exact_mod_cast (by linarith : (0 : ℝ) < a')
  have a5 : 64 * (Δ : ℝ) * K * a' ≤ a := by
    have e1 : (K : ℝ) * V * (64 * Δ * K * a') ≤ K * V * a := by
      calc (K : ℝ) * V * (64 * Δ * K * a') = 64 * Δ * V' * a' := by rw [hV'r]; ring
        _ ≤ lam * S := a3
        _ ≤ K * S := by gcongr
        _ = _ := by rw [hSr]; ring
    exact le_of_mul_le_mul_left e1 (by positivity)
  have hmul : (c : ℝ) * lam ≥ 16 * Δ * V' * a' := by
    have : lam * S ≤ lam * (4 * c) := mul_le_mul_of_nonneg_left c1 (by linarith)
    linarith
  refine ⟨Δ, c, a', by exact_mod_cast hΔ0, d1, ?_, a0, ?_, ?_, ?_, ?_, ?_⟩
  · have : 2 * (Δ : ℝ) < c := by linarith
    exact_mod_cast this
  · have e1 : 72 * (K : ℝ) * (V' * a') ≤ S := by
      have b1 : (K : ℝ) * (72 * V' * a') * K ≤ S * K := by
        have : 72 * (K : ℝ) ^ 2 ≤ 64 * Δ := by
          have : (K : ℝ) ^ 2 ≤ V' := by rw [hV'r]; nlinarith [sq_nonneg (K : ℝ)]
          linarith
        calc (K : ℝ) * (72 * V' * a') * K = (72 * K ^ 2) * (V' * a') := by ring
          _ ≤ (64 * Δ) * (V' * a') := by gcongr
          _ = 64 * Δ * V' * a' := by ring
          _ ≤ lam * S := a3
          _ ≤ S * K := by rw [mul_comm]; gcongr
      have := le_of_mul_le_mul_right b1 (by linarith)
      linarith
    have e2 : 72 * K * (V' * a') ≤ S := by exact_mod_cast e1
    have e3 : 4 * (V' * a') * (1 + g) ≤ 36 * K * (V' * a') := by
      calc 4 * (V' * a') * (1 + g) ≤ 4 * (V' * a') * (9 * K) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    have e4 : 72 * K * (V' * a') = 2 * (36 * K * (V' * a')) := by ring
    omega
  · refine gain (by omega) hc0 ?_
    push_cast
    have : 0 ≤ 8 * (Δ : ℝ) * V' * a' := by positivity
    linarith
  · refine loss (by omega) hc0 ?_ ?_
    · push_cast; linarith
    · push_cast; linarith
  · have e1 : 2 * (K : ℝ) * (1 + V' * a' + a' * Δ) ≤ a := by
      have a0r : (1 : ℝ) ≤ a' := by exact_mod_cast a0
      have b1 : (V' : ℝ) * a' ≤ a' * Δ := by
        have := mul_le_mul_of_nonneg_right (show (V' : ℝ) ≤ Δ by linarith) (show (0 : ℝ) ≤ a' by linarith)
        linarith
      have b2 : (1 : ℝ) ≤ a' * Δ := by nlinarith
      have b3 : 2 * (K : ℝ) * (1 + V' * a' + a' * Δ) ≤ 2 * K * (3 * (a' * Δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have b4 : 0 ≤ (Δ : ℝ) * K * a' := by positivity
      linarith
    exact_mod_cast e1
  · push_cast
    calc lam * (S : ℝ) ^ 2 = (lam * S) * S := by ring
      _ ≤ (128 * Δ * V' * a') * S := by gcongr
      _ = 128 * V' * a' * (Δ * S) := by ring
      _ ≤ 128 * V' * a' * (8 * e) := by gcongr
      _ = _ := by ring

end Rounds
