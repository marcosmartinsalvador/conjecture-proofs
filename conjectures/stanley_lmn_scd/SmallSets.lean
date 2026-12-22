import conjectures.stanley_lmn_scd.RecurTop

/-!
# Small sets grow faster than the average
-/

namespace StanleyLmn

open Finset

theorem gg_bound (f : ℕ) : ∃ B : ℝ, 0 < B ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℤ, (1 / 2 : ℝ) * n ≤ k →
    (k : ℝ) ≤ (f + 2) * n → |n * gg n (f + 3) k| ≤ B := by
  obtain ⟨c, hc, v0, H⟩ := Q_mid (f + 2) (1 / 2) (by norm_num)
  refine ⟨2 ^ (f + 1) / c, by positivity, max v0 1, fun n hn k h1 h2 => ?_⟩
  have hv0 : v0 ≤ n := le_trans (le_max_left _ _) hn
  have hv1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hv1
  have p1 : c * (n : ℝ) ^ (f + 2) ≤ Q n (f + 3) k := H n hv0 k h1 (by push_cast; linarith)
  have hp : 0 < c * (n : ℝ) ^ (f + 2) := by positivity
  have pX := hp.trans_le p1
  rw [gg_eq pX, Q_diff n (f + 2), abs_mul, abs_div, abs_of_pos pX, abs_of_nonneg (by linarith),
    ← mul_div_assoc, div_le_div_iff₀ pX hc]
  have h3 : |Q n (f + 2) (k + 1) - Q n (f + 2) (k - n)| ≤ 2 ^ (f + 1) * (n : ℝ) ^ (f + 1) :=
    abs_sub_le' (Q_nonneg _ _ _) (Q_nonneg _ _ _) (Q_le2 n (f + 1) _ hv1) (Q_le2 n (f + 1) _ hv1)
  calc n * |Q n (f + 2) (k + 1) - Q n (f + 2) (k - n)| * c
      ≤ n * (2 ^ (f + 1) * (n : ℝ) ^ (f + 1)) * c := by gcongr
    _ = 2 ^ (f + 1) * (c * (n : ℝ) ^ (f + 2)) := by ring
    _ ≤ _ := by gcongr

theorem small_sets (f : ℕ) (hf : 2 ≤ f) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℤ, (1 / 2 : ℝ) * n ≤ k → (k : ℝ) ≤ (f + 2) * n →
    ∀ A ⊆ srt n (f + 3) k, #A < δ * (n : ℝ) ^ (f + 2) →
      (n * gg n (f + 3) k + ρ) * #A ≤ n * ((#(upS n (f + 3) k A) : ℝ) - #A) + C := by
  obtain ⟨B, hB, n1, H1⟩ := gg_bound f
  have hB1 : 0 ≤ B + 1 := by linarith
  obtain ⟨ρ2, hρ2, δ2, hδ2, n2, H2⟩ := si_last (m := f + 3) (e := f) rfl (B := B + 1) (J := 0)
    (ε := 1 / 4) hB1 le_rfl (by norm_num)
    (si_all (m := f + 3) hB1 (by norm_num) f (by omega) _ (by positivity))
  obtain ⟨ρ3, hρ3, δ3, hδ3, n3, H3⟩ := sii_last (sii_all f hf f (by omega))
  obtain ⟨c, hc, n4, H4⟩ := neg_gg f hf
  refine ⟨min (min 1 ρ2) (min ρ3 c), by positivity, min δ2 δ3, by positivity,
    (B + 1) * (f + 3), by positivity, max (max n1 n2) (max n3 (max n4 1)), ?_⟩
  intro n hn k h1 h2 A hA hAδ
  have m1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have m2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have m0 := le_trans (le_max_right _ _) hn
  have m3 : n3 ≤ n := le_trans (le_max_left _ _) m0
  have m4 : n4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) m0
  have m5 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) m0
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast m5
  set ρ := min (min 1 ρ2) (min ρ3 c) with hρ
  have r1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : ρ ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : ρ ≤ ρ3 := (min_le_right _ _).trans (min_le_left _ _)
  have r4 : ρ ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  have hpn : (0 : ℝ) < (n : ℝ) ^ (f + 2) := by positivity
  have hC : 0 < (B + 1) * ((f : ℝ) + 3) := by positivity
  have hb := (abs_le.1 (H1 n m1 k h1 h2)).2
  by_cases hk : (k : ℝ) ≤ (f + 3 - 2 - 1 / 4) * n
  · rcases H2 n m2 k hk A hA (hAδ.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hpn.le))
      (n * gg n (f + 3) k + ρ) (by linarith) (by linarith) with h | h
    · have a1 : (#A : ℝ) ≤ ((f + 3 : ℕ) : ℝ) := by exact_mod_cast zs_card hA h
      have a2 : k < ((f + 3 : ℕ) : ℤ) * n := by
        have : (k : ℝ) < (((f + 3 : ℕ) : ℤ) * (n : ℤ) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      have a3 : (#A : ℝ) ≤ #(upS n (f + 3) k A) := by exact_mod_cast zs_nonneg hA a2 h
      have a4 := mul_nonneg (show (0 : ℝ) ≤ n by linarith) (sub_nonneg.2 a3)
      have a5 : (n * gg n (f + 3) k + ρ) * #A ≤ (B + 1) * (f + 3) := by
        push_cast at a1
        calc _ ≤ (B + 1) * #A := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left a1 hB1
      linarith
    · linarith
  · have a1 := H4 n m4 k (by push Not at hk; linarith) h2
    have := H3 n m3 k h2 A hA (hAδ.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hpn.le))
      (n * gg n (f + 3) k + ρ) (by linarith) (by linarith)
    linarith

end StanleyLmn
