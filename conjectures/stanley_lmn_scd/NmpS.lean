import conjectures.stanley_lmn_scd.SortedGain

/-!
# Approximate normalized matching for increasing tuples
-/

namespace StanleyLmn

open Finset

/-- `|N⁺(A)| ≥ (Q (k+1) / Q k) |A| - C v^(q-3)` in the middle range. -/
theorem nmpS (e : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k : ℤ,
    ε * v ≤ k → (k : ℝ) ≤ (e + 3 - ε) * v → ∀ A ⊆ srt v (e + 3) k,
      Q v (e + 3) (k + 1) / Q v (e + 3) k * #A ≤ #(upS v (e + 3) k A) + C * (v : ℝ) ^ e := by
  intro ε hε
  obtain ⟨c0, hc0, v0, H0⟩ := Q_mid (e + 2) (ε / 2) (by positivity)
  set N : ℝ := ((e + 3).factorial : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]; exact_mod_cast Nat.factorial_pos (e + 3)
  set P : ℝ := 2 ^ (e + 1) with hP
  have hP1 : 0 < P := by positivity
  obtain ⟨V, hV⟩ : ∃ V : ℕ, max (2 / ε) (P / c0) ≤ V := exists_nat_ge _
  refine ⟨P / c0 * P + 2 * P, by positivity, max v0 (max V 1), fun v hv k hk1 hk2 A hA => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hv
  obtain ⟨w0, w2, w3⟩ := hv
  have hVv : (V : ℝ) ≤ v := by exact_mod_cast w2
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast w3
  simp only [max_le_iff] at hV
  obtain ⟨V1, V3⟩ := hV
  have hvpos : (0 : ℝ) < v := by linarith
  have u1 : 2 ≤ ε * v := by have := V1.trans hVv; rw [div_le_iff₀ hε] at this; linarith
  have u3 : P ≤ c0 * v := by have := V3.trans hVv; rw [div_le_iff₀ hc0] at this; linarith
  have hpow : ∀ j : ℕ, j ≤ e + 1 → ((v : ℝ) + 1) ^ j ≤ P * (v : ℝ) ^ j := by
    intro j hj
    calc ((v : ℝ) + 1) ^ j ≤ (2 * v) ^ j := by gcongr; linarith
      _ = 2 ^ j * (v : ℝ) ^ j := mul_pow _ _ _
      _ ≤ P * (v : ℝ) ^ j := by
          rw [hP]; gcongr; norm_num
  have q1 : c0 * (v : ℝ) ^ (e + 2) ≤ Q v (e + 3) k :=
    H0 v w0 k (by linarith) (by push_cast; linarith)
  set X := Q v (e + 3) k with hX
  set Y := Q v (e + 3) (k + 1) with hY
  have hve : 0 < (v : ℝ) ^ e := by positivity
  have pe1 : (v : ℝ) ^ (e + 1) = v * (v : ℝ) ^ e := by ring
  have hXp : 0 < X := lt_of_lt_of_le (by positivity) q1
  set S := orb v (e + 3) k A with hS
  set T := orb v (e + 3) (k + 1) (upS v (e + 3) k A) with hT
  have hTA : upS v (e + 3) k A ⊆ srt v (e + 3) (k + 1) := filter_subset _ _
  have hST : upC v (e + 3) k S ⊆ T := upC_orb_subset _ _ _ _
  have hSc : S ⊆ cube v (e + 3) k := orb_subset _ _ _ _
  have hTc : T ⊆ cube v (e + 3) (k + 1) := orb_subset _ _ _ _
  set ρ := Y / X with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (Q_nonneg _ _ _) hXp.le
  have hρ1 : ρ - 1 ≤ P / c0 / v := by
    have h1 := Q_diff v (e + 2) k
    have h2 : Y - X ≤ P * (v : ℝ) ^ (e + 1) := by
      have h3 := (Q_le v (e + 1) (k + 1)).trans (hpow (e + 1) le_rfl)
      have h4 := Q_nonneg v (e + 2) (k - v)
      have h5 : Y - X = Q v (e + 2) (k + 1) - Q v (e + 2) (k - v) := h1
      linarith
    have h3 : ρ - 1 = (Y - X) / X := by rw [hρ]; field_simp
    rw [h3, div_div, div_le_div_iff₀ hXp (by positivity)]
    calc (Y - X) * (c0 * v) ≤ P * (v : ℝ) ^ (e + 1) * (c0 * v) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = P * (c0 * (v : ℝ) ^ (e + 2)) := by ring
      _ ≤ P * X := mul_le_mul_of_nonneg_left q1 hP1.le
  have hρ2 : ρ ≤ 2 := by
    have : P / c0 / v ≤ 1 := by rw [div_div, div_le_one (by positivity)]; exact u3
    linarith
  -- identity term
  have hid : ρ * #S ≤ #T := by
    have h1 : (#(upC v (e + 3) k S) : ℝ) ≤ #T := by exact_mod_cast card_le_card hST
    have h2 := nmp (e + 3) v k S hSc
    have h3 : ρ * #S = #S * Y / X := by rw [hρ]; ring
    rw [h3, div_le_iff₀ hXp]
    exact h2.trans (mul_le_mul_of_nonneg_right h1 hXp.le)
  have hoth : ∀ σ ∈ univ.erase (1 : Equiv.Perm (Fin (e + 3))),
      ρ * #(fixS S σ) - #(fixS T σ) ≤ (P / c0 * P + 2 * P) * (v : ℝ) ^ e := by
    intro σ hσ
    have hσ1 := ne_of_mem_erase hσ
    have he := hpow e (Nat.le_succ e)
    have h0 : (0 : ℝ) ≤ #(fixS T σ) := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ #(fixS S σ) := Nat.cast_nonneg _
    have hpos : 0 ≤ P / c0 * P * (v : ℝ) ^ e := by positivity
    by_cases h : σ.IsSwap
    · have h1 := swap01_loss hSc hTc hST
      rw [← card_fix_swap (f := e + 1) (inv_orb _ _ _ _) h,
        ← card_fix_swap (f := e + 1) (inv_orb _ _ _ _) h] at h1
      have h2 := (fix_le hSc (inv_orb _ _ _ _) hσ1).trans (hpow (e + 1) le_rfl)
      have h3 : (ρ - 1) * #(fixS S σ) ≤ P / c0 / v * (P * (v : ℝ) ^ (e + 1)) :=
        (mul_le_mul_of_nonneg_right hρ1 h0').trans
          (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h4 : P / c0 / v * (P * (v : ℝ) ^ (e + 1)) = P / c0 * P * (v : ℝ) ^ e := by
        rw [pe1]; field_simp
      have h5 : 0 ≤ P * (v : ℝ) ^ e := by positivity
      linarith
    · have h1 := (card_fix_other hSc hσ1 h).trans he
      have h2 := mul_le_mul hρ2 h1 h0' (by norm_num)
      linarith
  have hsum := sum_le_sum hoth
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hC : 0 ≤ (P / c0 * P + 2 * P) * (v : ℝ) ^ e := by positivity
  have hsum2 := hsum.trans (mul_le_mul_of_nonneg_right (card_perms e) hC)
  have b1 := burnside' hA
  have b2 := burnside' hTA
  rw [← hN] at b1 b2 hsum2
  have fin : N * (ρ * #A) ≤ N * (#(upS v (e + 3) k A) + (P / c0 * P + 2 * P) * (v : ℝ) ^ e) := by
    have h2 : N * (ρ * #A) = ρ * (N * #A) := by ring
    rw [h2, b1, mul_add, mul_add, b2]
    linarith
  exact le_of_mul_le_mul_left fin (by linarith)

end StanleyLmn
