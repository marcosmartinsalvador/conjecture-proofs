import conjectures.stanley_lmn_scd.SmallSets
import conjectures.stanley_lmn_scd.SortedGain

/-!
# Upper shadows: all sets that are not almost everything
-/

namespace StanleyLmn

open Finset

theorem p_pos {v f : ℕ} {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ ((f + 3 : ℕ) : ℤ) * v) : 0 < p v (f + 3) k := by
  have h := (p_bounds v f k).1
  have h2 := Q_pos v (f + 3) h0 h1
  have h3 : (0 : ℝ) < (f + 3).factorial := by exact_mod_cast Nat.factorial_pos _
  by_contra h4; push Not at h4
  nlinarith

theorem two_pow_le (n e : ℕ) (hn : 1 ≤ n) : ((n : ℝ) + 1) ^ e ≤ 2 ^ e * (n : ℝ) ^ e := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) e

/-- growth of the level sizes against growth of the cube counts -/
theorem pr_gg (f : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℤ, (1 / 2 : ℝ) * n ≤ k →
    (k : ℝ) ≤ (f + 2) * n →
    |p n (f + 3) (k + 1) / p n (f + 3) k - 1 - gg n (f + 3) k| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨c, hc, v0, H⟩ := Q_mid (f + 2) (1 / 2) (by norm_num)
  set N : ℝ := ((f + 3).factorial : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.factorial_pos _
  set C : ℝ := N * 2 * 2 ^ (f + 1) with hC
  refine ⟨C / c + C ^ 2 / c ^ 2, by positivity, max v0 1, fun n hn k h1 h2 => ?_⟩
  have hv0 : v0 ≤ n := le_trans (le_max_left _ _) hn
  have hv1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hv1
  have q1 : c * (n : ℝ) ^ (f + 2) ≤ Q n (f + 3) k := H n hv0 k h1 (by push_cast; linarith)
  have hp : 0 < c * (n : ℝ) ^ (f + 2) := by positivity
  have qX := hp.trans_le q1
  obtain ⟨b1, b2⟩ := p_bounds n f k
  rw [← hN] at b1 b2
  have pX : 0 < N * p n (f + 3) k := qX.trans_le b1
  have pp : 0 < p n (f + 3) k := by
    by_contra h; push Not at h; nlinarith
  have e1 : p n (f + 3) (k + 1) / p n (f + 3) k - 1
      = N * (p n (f + 3) (k + 1) - p n (f + 3) k) / (N * p n (f + 3) k) := by
    field_simp
  rw [e1, gg_eq qX]
  have t1 := two_pow_le n (f + 1) hv1
  have t0 := two_pow_le n f hv1
  have t2 : (0 : ℝ) ≤ 2 ^ (f + 1) * (n : ℝ) ^ (f + 1) := by positivity
  refine quot_lip hc (by linarith) (q1.trans b1) q1 ?_ ?_ ?_
  · rw [abs_of_nonneg (by linarith)]
    calc _ ≤ N * ((n : ℝ) + 1) ^ (f + 1) := by linarith
      _ ≤ N * (2 ^ (f + 1) * (n : ℝ) ^ (f + 1)) := by gcongr
      _ ≤ N * (2 ^ (f + 1) * (n : ℝ) ^ (f + 1)) * 2 := by nlinarith
      _ = _ := by rw [hC]; ring
  · rw [Q_diff n (f + 2)]
    refine (abs_sub_le' (Q_nonneg _ _ _) (Q_nonneg _ _ _) (Q_le2 n (f + 1) _ hv1)
      (Q_le2 n (f + 1) _ hv1)).trans ?_
    calc _ ≤ (N * 2) * (2 ^ (f + 1) * (n : ℝ) ^ (f + 1)) := le_mul_of_one_le_left t2 (by linarith)
      _ = _ := by rw [hC]; ring
  · refine (p_diff n f k).trans ?_
    rw [← hN]
    calc N * (2 * ((n : ℝ) + 1) ^ f) ≤ N * (2 * (2 ^ f * (n : ℝ) ^ f)) := by gcongr
      _ ≤ N * (2 * (2 ^ f * (n : ℝ) ^ f)) * 2 := by
          have : 0 ≤ N * (2 * (2 ^ f * (n : ℝ) ^ f)) := by positivity
          linarith
      _ = _ := by rw [hC]; ring

/-- sizes of the levels -/
theorem p_size (f : ℕ) (ω : ℝ) (hω : 0 < ω) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℤ, (1 / 2 : ℝ) * n ≤ k →
    (k : ℝ) ≤ (f + 2) * n → c * (n : ℝ) ^ (f + 2) ≤ p n (f + 3) k ∧
      (f + 3).factorial * p n (f + 3) k ≤ (1 + ω) * Q n (f + 3) k := by
  obtain ⟨c, hc, v0, H⟩ := Q_mid (f + 2) (1 / 2) (by norm_num)
  set N : ℝ := ((f + 3).factorial : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.factorial_pos _
  refine ⟨c / N, by positivity, max v0 (max 1 ⌈N * 2 ^ (f + 1) / (ω * c)⌉₊), fun n hn k h1 h2 => ?_⟩
  have hv0 : v0 ≤ n := le_trans (le_max_left _ _) hn
  have hv1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hv2 : N * 2 ^ (f + 1) / (ω * c) ≤ n :=
    Nat.ceil_le.1 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  rw [div_le_iff₀ (by positivity)] at hv2
  have q1 : c * (n : ℝ) ^ (f + 2) ≤ Q n (f + 3) k := H n hv0 k h1 (by push_cast; linarith)
  obtain ⟨b1, b2⟩ := p_bounds n f k
  rw [← hN] at b1 b2
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  · refine b2.trans ?_
    have t1 := two_pow_le n (f + 1) hv1
    have : N * ((n : ℝ) + 1) ^ (f + 1) ≤ ω * (c * (n : ℝ) ^ (f + 2)) := by
      calc _ ≤ N * (2 ^ (f + 1) * (n : ℝ) ^ (f + 1)) := by gcongr
        _ = N * 2 ^ (f + 1) * (n : ℝ) ^ (f + 1) := by ring
        _ ≤ n * (ω * c) * (n : ℝ) ^ (f + 1) := by gcongr
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left q1 hω.le
    linarith

/-- middle sets: a gain -/
theorem up_mid (f : ℕ) (η : ℝ) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℤ,
    (1 / 2 : ℝ) * n ≤ k → (k : ℝ) ≤ (f + 2) * n → ∀ A ⊆ srt n (f + 3) k,
    η * (n : ℝ) ^ (f + 2) ≤ #A → #A ≤ (1 - η) * p n (f + 3) k →
    p n (f + 3) (k + 1) / p n (f + 3) k * #A + c * (n : ℝ) ^ (f + 1) ≤ #(upS n (f + 3) k A) := by
  obtain ⟨c0, -, n1, H1⟩ := p_size f (η / 2) (by positivity)
  set P : ℝ := 2 ^ (f + 2) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  obtain ⟨c, hc, n2, H2⟩ := gainS f (η / (2 * P)) (by positivity) (1 / 2) (by norm_num)
  obtain ⟨C1, hC1, n3, H3⟩ := pr_gg f
  refine ⟨c / 2, by positivity, max (max n1 n2) (max n3 (max 1 ⌈2 * C1 * P / c⌉₊)), ?_⟩
  intro n hn k h1 h2 A hA hA1 hA2
  have m1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have m2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have m0 := le_trans (le_max_right _ _) hn
  have m3 : n3 ≤ n := le_trans (le_max_left _ _) m0
  have m4 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) m0
  have m5 : 2 * C1 * P / c ≤ n :=
    Nat.ceil_le.1 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) m0)
  rw [div_le_iff₀ hc] at m5
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast m4
  set N : ℝ := ((f + 3).factorial : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Nat.factorial_pos _
  set a : ℝ := (#A : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hp0 : 0 < (n : ℝ) ^ (f + 2) := by positivity
  have hQ := Q_le2 n (f + 2) k m4
  have hQ0 := Q_nonneg n (f + 3) k
  have hpk0 : (0 : ℝ) ≤ p n (f + 3) k := Nat.cast_nonneg _
  have hη1 : η ≤ 1 := by
    by_contra h; push Not at h
    have : 0 < η * (n : ℝ) ^ (f + 2) := by positivity
    nlinarith
  have hp := (H1 n m1 k h1 h2).2
  have u1 : N * a ≤ (1 - η / 2) * Q n (f + 3) k := by
    have h5 : N * a ≤ (1 - η) * (N * p n (f + 3) k) := by
      have := mul_le_mul_of_nonneg_left hA2 (show 0 ≤ N by linarith)
      linarith
    have h6 := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 - η by linarith)
    have h7 : (1 - η) * ((1 + η / 2) * Q n (f + 3) k) ≤ (1 - η / 2) * Q n (f + 3) k := by
      have : (1 - η) * (1 + η / 2) ≤ 1 - η / 2 := by nlinarith
      calc _ = (1 - η) * (1 + η / 2) * Q n (f + 3) k := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this hQ0
    linarith
  have hηP : η / (2 * P) ≤ η / 2 := div_le_div_of_nonneg_left hη.le (by norm_num) (by linarith)
  have u2 : η / (2 * P) * Q n (f + 3) k ≤ N * a := by
    calc η / (2 * P) * Q n (f + 3) k ≤ η / (2 * P) * (P * (n : ℝ) ^ (f + 2)) := by gcongr
      _ = 1 / 2 * (η * (n : ℝ) ^ (f + 2)) := by field_simp
      _ ≤ 1 * a := by linarith [mul_nonneg hη.le hp0.le]
      _ ≤ N * a := mul_le_mul_of_nonneg_right hN1 ha0
  have h8 := H2 n m2 k h1 (by linarith) A hA u2
    (u1.trans (mul_le_mul_of_nonneg_right (by linarith) hQ0))
  have h9 := (abs_le.1 (H3 n m3 k h1 h2)).2
  have h10 : Q n (f + 3) (k + 1) / Q n (f + 3) k = 1 + gg n (f + 3) k := by unfold gg; ring
  rw [h10] at h8
  have h11 : a ≤ P * (n : ℝ) ^ (f + 2) := by
    have : a ≤ N * a := le_mul_of_one_le_left ha0 hN1
    have : (1 - η / 2) * Q n (f + 3) k ≤ Q n (f + 3) k := by nlinarith
    linarith
  have h12 : C1 / (n : ℝ) ^ 2 * a ≤ c / 2 * (n : ℝ) ^ (f + 1) := by
    calc _ ≤ C1 / (n : ℝ) ^ 2 * (P * (n : ℝ) ^ (f + 2)) := by gcongr
      _ = 2 * C1 * P / 2 * (n : ℝ) ^ f := by field_simp; ring
      _ ≤ n * c / 2 * (n : ℝ) ^ f := by gcongr
      _ = _ := by ring
  have h13 : p n (f + 3) (k + 1) / p n (f + 3) k * a
      ≤ (1 + gg n (f + 3) k + C1 / (n : ℝ) ^ 2) * a :=
    mul_le_mul_of_nonneg_right (by linarith) ha0
  linarith

/-- all sets that are not almost everything -/
theorem up_all (f : ℕ) (hf : 2 ≤ f) : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℤ,
    (1 / 2 : ℝ) * n ≤ k → (k : ℝ) ≤ (f + 2) * n → ∀ A ⊆ srt n (f + 3) k,
    #A ≤ (7 / 8 : ℝ) * p n (f + 3) k →
    p n (f + 3) (k + 1) / p n (f + 3) k * #A ≤ #(upS n (f + 3) k A) + C / n := by
  obtain ⟨ρ, hρ, δ, hδ, C, hC, n1, H1⟩ := small_sets f hf
  obtain ⟨c, hc, n2, H2⟩ := up_mid f (min δ (1 / 8)) (by positivity)
  obtain ⟨C1, hC1, n3, H3⟩ := pr_gg f
  refine ⟨C, hC, max (max n1 n2) (max n3 (max 1 ⌈C1 / ρ⌉₊)), ?_⟩
  intro n hn k h1 h2 A hA hA2
  have m1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have m2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have m0 := le_trans (le_max_right _ _) hn
  have m3 : n3 ≤ n := le_trans (le_max_left _ _) m0
  have m4 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) m0
  have m5 : C1 / ρ ≤ n :=
    Nat.ceil_le.1 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) m0)
  rw [div_le_iff₀ hρ] at m5
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast m4
  set a : ℝ := (#A : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have hpk0 : (0 : ℝ) ≤ p n (f + 3) k := Nat.cast_nonneg _
  have hCn : 0 ≤ C / (n : ℝ) := by positivity
  rcases lt_or_ge a (δ * (n : ℝ) ^ (f + 2)) with h | h
  · have h3 := H1 n m1 k h1 h2 A hA h
    have h9 := (abs_le.1 (H3 n m3 k h1 h2)).2
    have h4 : (gg n (f + 3) k + ρ / n) * a ≤ (#(upS n (f + 3) k A) : ℝ) - a + C / n := by
      have : (n : ℝ) * ((gg n (f + 3) k + ρ / n) * a)
          ≤ n * ((#(upS n (f + 3) k A) : ℝ) - a + C / n) := by
        calc _ = (n * gg n (f + 3) k + ρ) * a := by field_simp
          _ ≤ _ := h3
          _ = _ := by field_simp; rw [ha]
      exact le_of_mul_le_mul_left this (by linarith)
    have h5 : C1 / (n : ℝ) ^ 2 ≤ ρ / n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc C1 * n ≤ n * ρ * n := by gcongr
        _ = _ := by ring
    have h13 : p n (f + 3) (k + 1) / p n (f + 3) k * a ≤ (1 + gg n (f + 3) k + ρ / n) * a :=
      mul_le_mul_of_nonneg_right (by linarith) ha0
    linarith
  · have h3 := H2 n m2 k h1 h2 A hA
      (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) h)
      (hA2.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_right δ (1 / 8 : ℝ)]) hpk0))
    have : 0 ≤ c * (n : ℝ) ^ (f + 1) := by positivity
    linarith

end StanleyLmn
