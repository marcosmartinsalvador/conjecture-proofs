import conjectures.stanley_lmn_scd.SPUp

/-!
# Sizes for two neighbouring levels `k`, `k + 1` without ceiling (`v = k + 1`)
-/

namespace StanleyLmn

open Finset

/-- ratio of two neighbouring level sizes -/
noncomputable def rr (v q k : ℕ) : ℝ := p v q k / p v q ((k + 1 : ℕ) : ℤ)

/-- all the size facts used for the lower levels -/
structure LowSize (f : ℕ) (cb CB cP CP C : ℝ) (k : ℕ) : Prop where
  p0 : 0 < p (k + 1) (f + 3) k
  p1 : 0 < p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)
  lo : cP * ((k + 1 : ℕ) : ℝ) ^ (f + 2) ≤ p (k + 1) (f + 3) k
  mono : p (k + 1) (f + 3) k ≤ p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)
  hi : p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) ≤ CP * ((k + 1 : ℕ) : ℝ) ^ (f + 2)
  r0 : 1 / 2 ≤ rr (k + 1) (f + 3) k
  rmul : rr (k + 1) (f + 3) k * p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) = p (k + 1) (f + 3) k
  bl : cb / ((k + 1 : ℕ) : ℝ) ≤ 1 - rr (k + 1) (f + 3) k
  bh : 1 - rr (k + 1) (f + 3) k ≤ CB / ((k + 1 : ℕ) : ℝ)
  dn : ∀ F ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ),
    rr (k + 1) (f + 3) k * #F ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) F) + C / ((k + 1 : ℕ) : ℝ)
  up : ∀ A ⊆ srt (k + 1) (f + 3) k,
    (#A : ℝ) ≤ rr (k + 1) (f + 3) k * #(upS (k + 1) (f + 3) k A) + C / ((k + 1 : ℕ) : ℝ)

theorem low_size (f : ℕ) (hf : 2 ≤ f) : ∃ cb CB cP CP C : ℝ, 0 < cb ∧ 0 < CB ∧ 0 < cP ∧ 0 < CP ∧ 0 < C ∧
    ∃ n₀ : ℕ, ∀ k ≥ n₀, LowSize f cb CB cP CP C k := by
  obtain ⟨C, hC, n0, H⟩ := lo_all f hf
  obtain ⟨C1, hC1, n1, H1⟩ := pr_gg f
  obtain ⟨B, hB, n2, H2⟩ := gg_bound f
  obtain ⟨c, hc, n3, H3⟩ := p_size f 1 one_pos
  obtain ⟨c0, hc0, n4, H4⟩ := ratio_nc f
  refine ⟨c0 / 4, B + C1, c, 2 ^ (f + 2), C, by positivity, by positivity, hc, by positivity, hC,
    n0 + n1 + n2 + n3 + n4 + ⌈2 * C1 / c0⌉₊ + ⌈c0⌉₊ + ⌈2 * (B + C1)⌉₊ + 1, fun k hk => ?_⟩
  set v : ℕ := k + 1 with hv
  have m0 : n0 ≤ v := by omega
  have m1 : n1 ≤ v := by omega
  have m2 : n2 ≤ v := by omega
  have m3 : n3 ≤ v := by omega
  have m4 : n4 ≤ k := by omega
  have m5 : 2 * C1 / c0 ≤ v := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * C1 / c0⌉₊ ≤ v))
  have m6 : c0 ≤ v := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈c0⌉₊ ≤ v))
  have m7 : 2 * (B + C1) ≤ v := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * (B + C1)⌉₊ ≤ v))
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (by omega : 1 ≤ v)
  have hv0 : (0 : ℝ) < v := by linarith
  have hk1 : ((k : ℤ) : ℝ) = v - 1 := by rw [hv]; push_cast; ring
  have a1 : (1 / 2 : ℝ) * v ≤ ((k : ℤ) : ℝ) := by
    have : (2 : ℝ) ≤ v := by
      have : 2 ≤ v := by omega
      exact_mod_cast this
    rw [hk1]; linarith
  have a2 : ((k : ℤ) : ℝ) ≤ (f + 2) * v := by
    rw [hk1]; have : (0 : ℝ) ≤ f * v := by positivity
    nlinarith
  have eK : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
  have p1 : 0 < p v (f + 3) ((k + 1 : ℕ) : ℤ) := p_pos (Int.natCast_nonneg _) (by
    have : (k + 1 : ℕ) ≤ (f + 3) * v := by rw [hv]; nlinarith
    exact_mod_cast this)
  have p0 : 0 < p v (f + 3) k := p_pos (Int.natCast_nonneg _) (by
    have : (k : ℕ) ≤ (f + 3) * v := by rw [hv]; nlinarith
    exact_mod_cast this)
  have h1 := H1 v m1 k a1 a2
  have h2 := H2 v m2 k a1 a2
  have h4 := H4 k m4
  set P0 := p v (f + 3) k with hP0
  set P1 := p v (f + 3) ((k + 1 : ℕ) : ℤ) with hP1
  rw [← eK, ← hP1] at h1
  have h4' : c0 / (v : ℝ) ≤ gg v (f + 3) k := h4
  have hrr : rr v (f + 3) k = P0 / P1 := rfl
  have hmono : P0 ≤ P1 := p_mono (by rw [hv]; nlinarith)
  have hC1v : C1 / (v : ℝ) ^ 2 ≤ c0 / (2 * v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * C1 ≤ c0 * v := by have := (div_le_iff₀ hc0).1 m5; linarith
    nlinarith
  have hC1v' : C1 / (v : ℝ) ^ 2 ≤ C1 / v := by
    apply div_le_div_of_nonneg_left hC1.le hv0; nlinarith
  have hg : gg v (f + 3) k ≤ B / v := by
    rw [le_div_iff₀ hv0]; have := (abs_le.1 h2).2; linarith
  have b1 := (abs_le.1 h1).1
  have b2 := (abs_le.1 h1).2
  have q1 : c0 / (2 * v) ≤ P1 / P0 - 1 := by
    have : c0 / (v : ℝ) = 2 * (c0 / (2 * v)) := by field_simp
    linarith
  have q2 : P1 / P0 - 1 ≤ (B + C1) / v := by rw [add_div]; linarith
  have q1' : c0 / (2 * v) * P0 ≤ P1 - P0 := by
    have := mul_le_mul_of_nonneg_right q1 p0.le
    rwa [sub_mul, div_mul_cancel₀ _ p0.ne', one_mul] at this
  have q2' : P1 - P0 ≤ (B + C1) / v * P0 := by
    have := mul_le_mul_of_nonneg_right q2 p0.le
    rwa [sub_mul, div_mul_cancel₀ _ p0.ne', one_mul] at this
  have hbr : (1 - P0 / P1) * P1 = P1 - P0 := by field_simp
  have hbh : (B + C1) / v ≤ 1 / 2 := by rw [div_le_div_iff₀ hv0 (by norm_num)]; linarith
  have bh : 1 - P0 / P1 ≤ (B + C1) / v := by
    rw [← mul_le_mul_iff_left₀ p1, hbr]
    exact q2'.trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  have hbl2 : c0 / (2 * v) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have bl : c0 / 4 / v ≤ 1 - P0 / P1 := by
    rw [← mul_le_mul_iff_left₀ p1, hbr]
    have e : c0 / 4 / (v : ℝ) = c0 / (2 * v) / 2 := by field_simp; ring
    have h5 : 0 < c0 / (2 * (v : ℝ)) := by positivity
    rw [e]
    rcases le_total P1 (2 * P0) with h | h
    · have := mul_le_mul_of_nonneg_left h h5.le; linarith
    · have := mul_le_mul_of_nonneg_right hbl2 p1.le; linarith
  have dn : ∀ F ⊆ srt v (f + 3) ((k + 1 : ℕ) : ℤ),
      P0 / P1 * #F ≤ #(loS v (f + 3) ((k + 1 : ℕ) : ℤ) F) + C / v := by
    have h3 := H v m0 ((k + 1 : ℕ) : ℤ) le_rfl (by
      have : 2 * (k + 1) ≤ (f + 3) * v := by rw [hv]; nlinarith
      exact_mod_cast this)
    have e : (((k + 1 : ℕ) : ℤ) - 1) = k := by push_cast; ring
    rw [e] at h3
    exact h3
  have rmul : P0 / P1 * P1 = P0 := by field_simp
  refine ⟨p0, p1, (H3 v m3 k a1 a2).1, hmono, ?_, ?_, rmul, bl, bh, dn, ?_⟩
  · refine (card_srt_le v f _).trans (two_pow_le v (f + 2) (by omega))
  · show 1 / 2 ≤ P0 / P1
    linarith
  · intro A hA
    exact up_of_lo rmul dn hA

end StanleyLmn
