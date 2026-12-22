import conjectures.stanley_lmn_scd.Box

/-!
# The part of a set below a well chosen threshold for the top row
-/

namespace StanleyLmn

open Finset

/-- low levels: the threshold does not matter -/
theorem box_low (e : ℕ) (B J : ℝ) : ∃ c1 : ℝ, 0 < c1 ∧ c1 ≤ 1 / 4 ∧ ∀ n k v : ℕ, 1 ≤ c1 * n →
    (n : ℝ) / 2 ≤ v → (k : ℝ) < c1 * n → ∀ A ⊆ srt v (e + 3) k, ¬ Cst A →
      B * #A + J ≤ n * ((#(upS v (e + 3) k A) : ℝ) - #A) := by
  obtain ⟨c, hc, H⟩ := nc e
  set D : ℝ := max (max B J) 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  have hDB : B ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hDJ : J ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨min (1 / 4) (c / (2 * D)), by positivity, min_le_left _ _,
    fun n k v hn hv hk A hA hcst => ?_⟩
  set c1 : ℝ := min (1 / 4) (c / (2 * D)) with hc1
  have hc1p : 0 < c1 := by positivity
  have h1 : c1 ≤ 1 / 4 := min_le_left _ _
  have h2 : c1 ≤ c / (2 * D) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h2
  have hnp : (0 : ℝ) < n := by
    by_contra h
    push Not at h
    nlinarith
  have hkv : k < v := by
    have : (k : ℝ) < v := by nlinarith
    exact_mod_cast this
  have h3 := H k v hkv A hA hcst
  set s : ℝ := (#(upS v (e + 3) k A) : ℝ) - #A with hs
  have hAn : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hsp : 0 < s := by
    have h4 : 0 < c * ((#A : ℝ) + 1) := by positivity
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1) h
    linarith
  have h4 : ((k : ℝ) + 1) * s ≤ 2 * c1 * n * s := mul_le_mul_of_nonneg_right (by linarith) hsp.le
  have h5 : c1 * (2 * D * ((#A : ℝ) + 1)) ≤ c1 * (2 * (n * s)) := by
    have : c1 * (2 * D) * ((#A : ℝ) + 1) ≤ c * ((#A : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    linarith
  have h6 := le_of_mul_le_mul_left h5 hc1p
  have h7 : B * #A ≤ D * #A := mul_le_mul_of_nonneg_right hDB hAn
  linarith

theorem box_claim (e : ℕ) (B J : ℝ) : ∃ c1 : ℝ, 0 < c1 ∧ c1 ≤ 1 / 4 ∧ ∀ κ : ℝ, 0 < κ → ∃ δ₀ > 0,
    ∀ δ ≤ δ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t0 W k : ℕ, (n : ℝ) / 2 ≤ t0 → t0 + W ≤ n → κ * n ≤ W →
    k < (e + 3) * t0 → ∀ A ⊆ srt (k + 1) (e + 3) k, ∃ j, 1 ≤ j ∧ j ≤ W ∧
      (Cst (lowT A (t0 + j)) ∨
        B * #(lowT A (t0 + j)) + J ≤ n * ((#(upS (t0 + j - 1) (e + 3) k (lowT A (t0 + j))) : ℝ)
          - #(lowT A (t0 + j))) ∨
        (δ * (n : ℝ) ^ (e + 2) ≤ #(lowT A (t0 + j)) ∧ c1 * n ≤ k)) := by
  obtain ⟨c1, hc1, hc14, H1⟩ := box_low e B J
  obtain ⟨c, hc, hcl, H2⟩ := small_gain e
  refine ⟨c1, hc1, hc14, fun κ hκ => ?_⟩
  set q : ℝ := (e : ℝ) + 3 with hq
  have hen : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hqp : 0 < q := by rw [hq]; positivity
  set F : ℝ := 2 * ((e + 3).factorial : ℝ) with hF
  have hFp : 0 < F := by rw [hF]; have := Nat.factorial_pos (e + 3); positivity
  set lam : ℝ := min (c / (8 * (e + 2))) (c1 / (2 * q ^ 2)) with hlam
  have hl : 0 < lam := by positivity
  have hl1 : 8 * (e + 2) * lam ≤ c := by
    have : lam ≤ c / (8 * (e + 2)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hl2 : lam * (2 * q ^ 2) ≤ c1 := by
    have : lam ≤ c1 / (2 * q ^ 2) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  set D : ℝ := max B 1 with hD
  have hD1 : 1 ≤ D := le_max_right _ _
  set th : ℝ := min (c / (8 * D)) (c1 / (4 * q ^ 2)) with hth
  have ht : 0 < th := by positivity
  have ht1 : th * (8 * D) ≤ c := by
    have : th ≤ c / (8 * D) := min_le_left _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have ht2 : th * (4 * q ^ 2) ≤ c1 := by
    have : th ≤ c1 / (4 * q ^ 2) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  refine ⟨min ((lam * κ) ^ (e + 2) / F) (th ^ (e + 2) / F), by positivity, fun δ hδ => ?_⟩
  have hδ1 : δ * F ≤ (lam * κ) ^ (e + 2) := by
    have := hδ.trans (min_le_left _ _)
    rwa [le_div_iff₀ hFp] at this
  have hδ2 : δ * F ≤ th ^ (e + 2) := by
    have := hδ.trans (min_le_right _ _)
    rwa [le_div_iff₀ hFp] at this
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, max (max (4 * q ^ 2 / c1) (1 / c1)) (max (max (1 / th) (4 * J)) (1 / κ))
    ≤ n₀ := exists_nat_ge _
  refine ⟨n₀, fun n hn t0 W k h1 h2 h3 h4 A hA => ?_⟩
  have hnn : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  simp only [max_le_iff] at hn₀
  obtain ⟨⟨m1, m2⟩, ⟨m3, m4⟩, m5⟩ := hn₀
  have m1' : 4 * q ^ 2 ≤ c1 * n := by
    have := m1.trans hnn; rw [div_le_iff₀ hc1] at this; linarith
  have m2' : 1 ≤ c1 * n := by have := m2.trans hnn; rw [div_le_iff₀ hc1] at this; linarith
  have m3' : 1 ≤ th * n := by have := m3.trans hnn; rw [div_le_iff₀ ht] at this; linarith
  have m4' : 4 * J ≤ n := m4.trans hnn
  have m5' : 1 ≤ κ * n := by have := m5.trans hnn; rw [div_le_iff₀ hκ] at this; linarith
  have hnp : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hW1 : 1 ≤ W := by
    have : (1 : ℝ) ≤ W := m5'.trans h3
    exact_mod_cast this
  have hWn : (W : ℝ) ≤ n := by exact_mod_cast (by omega : W ≤ n)
  rcases lt_or_ge (k : ℝ) (c1 * n) with hk | hk
  · refine ⟨W, hW1, le_rfl, ?_⟩
    by_cases hcst : Cst (lowT A (t0 + W))
    · exact Or.inl hcst
    · right; left
      refine H1 n k (t0 + W - 1) m2' ?_ hk _ (lowT_srt hA) hcst
      refine h1.trans ?_
      exact_mod_cast (by omega : t0 ≤ t0 + W - 1)
  · rcases threshold e hA h4 hcl hl hl1 H2 (by
      have e1 : q * (q * (lam * W + 2)) = lam * (2 * q ^ 2) * W / 2 + 2 * q ^ 2 := by ring
      show q * (q * (lam * W + 2)) ≤ k
      rw [e1]
      have := mul_le_mul_of_nonneg_right hl2 (Nat.cast_nonneg W : (0 : ℝ) ≤ W)
      have := mul_le_mul_of_nonneg_left hWn hc1.le
      linarith) hW1 with ⟨j, hj1, hj2, hgood⟩ | hlarge
    · refine ⟨j, hj1, hj2, ?_⟩
      by_cases hcst : Cst (lowT A (t0 + j))
      · exact Or.inl hcst
      right
      rcases le_or_gt (δ * (n : ℝ) ^ (e + 2)) #(lowT A (t0 + j)) with hbig | hsm
      · exact Or.inr ⟨hbig, hk⟩
      left
      set A' := lowT A (t0 + j) with hA'
      have hA's : A' ⊆ srt (k + 1) (e + 3) k := (filter_subset _ _).trans hA
      have h5 := ceil_cost (t := t0 + j) hA
      have h6 := one_le_of_not_cst (by push_cast; linarith) hA's hcst
      have h5' : (#(upS (k + 1) (e + 3) k A') : ℝ) ≤ #(upS (t0 + j - 1) (e + 3) k A')
          + #(A.filter fun y => y (Fin.last (e + 2)) + 1 = t0 + j) := by exact_mod_cast h5
      have h6' : (#A' : ℝ) + 1 ≤ #(upS (k + 1) (e + 3) k A') := by exact_mod_cast h6
      set sn : ℝ := (#(upS (k + 1) (e + 3) k A') : ℝ) - #A' with hsn
      set R : ℕ := ⌈th * n⌉₊ with hR
      have hR1 : th * n ≤ R := Nat.le_ceil _
      have hR2 : (R : ℝ) < th * n + 1 := Nat.ceil_lt_add_one (by positivity)
      have h7 : c * #A' ≤ R * sn := by
        refine H2 k R A' hA's hcst ?_ ?_
        · have h8 : F * #A' ≤ (R : ℝ) ^ (e + 2) := by
            calc F * #A' ≤ F * (δ * (n : ℝ) ^ (e + 2)) := mul_le_mul_of_nonneg_left hsm.le hFp.le
              _ = δ * F * (n : ℝ) ^ (e + 2) := by ring
              _ ≤ th ^ (e + 2) * (n : ℝ) ^ (e + 2) := mul_le_mul_of_nonneg_right hδ2 (by positivity)
              _ = (th * n) ^ (e + 2) := (mul_pow _ _ _).symm
              _ ≤ _ := pow_le_pow_left₀ (by positivity) hR1 _
          rw [hF, mul_assoc] at h8
          exact_mod_cast h8
        · have h8 : q * (q * R) ≤ k := by
            have e1 : q * (q * (th * n + 1)) = th * (4 * q ^ 2) * n / 4 + q ^ 2 := by ring
            have h9 : q * (q * R) ≤ q * (q * (th * n + 1)) := by gcongr
            have := mul_le_mul_of_nonneg_right ht2 hnp
            linarith
          rw [hq] at h8
          exact_mod_cast h8
      have hsn1 : 1 ≤ sn := by rw [hsn]; linarith
      have hgood' : 2 * (#(A.filter fun y => y (Fin.last (e + 2)) + 1 = t0 + j) : ℝ) ≤ sn := hgood
      have h8 : sn / 2 ≤ (#(upS (t0 + j - 1) (e + 3) k A') : ℝ) - #A' := by linarith
      have h9 : (R : ℝ) * sn ≤ 2 * (th * n) * sn := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hAn : (0 : ℝ) ≤ #A' := Nat.cast_nonneg _
      have h10 : 4 * D * #A' ≤ n * sn := by
        have h11 : th * (8 * D * #A') ≤ th * (2 * (n * sn)) := by
          have := mul_le_mul_of_nonneg_right ht1 hAn
          linarith
        have := le_of_mul_le_mul_left h11 ht
        linarith
      have h12 : B * #A' ≤ D * #A' := mul_le_mul_of_nonneg_right (le_max_left _ _) hAn
      have h13 : (n : ℝ) * 1 ≤ n * sn := mul_le_mul_of_nonneg_left hsn1 hnp
      have h14 := mul_le_mul_of_nonneg_left h8 hnp
      linarith
    · refine ⟨W, hW1, le_rfl, Or.inr (Or.inr ⟨?_, hk⟩)⟩
      have h5 : F * (δ * (n : ℝ) ^ (e + 2)) ≤ F * #(lowT A (t0 + W)) := by
        calc F * (δ * (n : ℝ) ^ (e + 2)) = δ * F * (n : ℝ) ^ (e + 2) := by ring
          _ ≤ (lam * κ) ^ (e + 2) * (n : ℝ) ^ (e + 2) :=
              mul_le_mul_of_nonneg_right hδ1 (by positivity)
          _ = (lam * (κ * n)) ^ (e + 2) := by rw [← mul_pow]; ring
          _ ≤ (lam * W) ^ (e + 2) := by gcongr
          _ ≤ _ := hlarge
      exact le_of_mul_le_mul_left h5 hFp

end StanleyLmn
