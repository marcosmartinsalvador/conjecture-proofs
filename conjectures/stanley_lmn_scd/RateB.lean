import conjectures.stanley_lmn_scd.RateA

/-!
# How many chains of the rigid part can end: small rigid part
-/

namespace StanleyLmn

open Finset

/-- **Rigid part between linear size and a small proportion.** -/
theorem rate2 (f : ℕ) (hf : 2 ≤ f) (K : ℝ) (hK : 0 < K) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ c₅ : ℝ, 0 < c₅ → ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ u : ℕ, c₅ * ((k + 1 : ℕ) : ℝ) ≤ u → (u : ℝ) ≤ δ₀ * p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) →
    ∃ κ : ℕ, Gr (k + 1) (f + 3) k u κ ∧
      #(srt (k + 1) (f + 3) (k : ℤ)) + κ + 2 ≤ #(srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) ∧
      (u : ℝ) - κ ≤ (1 - K / ((k + 1 : ℕ) : ℝ)) * u ∧ (u : ℝ) - κ ≤ rr (k + 1) (f + 3) k * u := by
  obtain ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n0, H⟩ := lv_ex f hf
  set K1 : ℝ := K + CB + 1 with hK1
  have hK10 : 0 < K1 := by positivity
  obtain ⟨δ, hδ, M, n1, H1⟩ := sg2 f (8 * (f + 3) * K1) 2 (by positivity)
  set δ0 : ℝ := min (cb * δ / (4 * (K1 * CP))) (cb * cP / (4 * (K1 * CP))) with hδ0
  have hδ00 : 0 < δ0 := by positivity
  refine ⟨δ0, hδ00, fun c5 hc5 => ⟨n0 + n1 + 1 + ⌈2 * C / c5⌉₊ + ⌈4 * K1⌉₊ + ⌈4 / c5⌉₊ + ⌈4 * (f + 3) * M / c5⌉₊
    + ⌈4 * (C + 1) / (cb * δ)⌉₊ + ⌈4 / (cb * cP)⌉₊, fun k hk u hu1 hu2 => ?_⟩⟩
  have h := H k (by omega)
  set P := p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) with hPdef
  set b := 1 - rr (k + 1) (f + 3) k with hbdef
  set v : ℝ := ((k + 1 : ℕ) : ℝ) with hv
  have hv0 : 0 < v := by linarith [h.v1]
  set V : ℝ := v ^ (f + 1) with hV
  have eV : v ^ (f + 2) = V * v := pow_succ _ _
  have hVv : v ≤ V := by
    calc v = v ^ 1 := (pow_one v).symm
      _ ≤ v ^ (f + 1) := pow_le_pow_right₀ h.v1 (by omega)
  have hV0 : 0 < V := lt_of_lt_of_le hv0 hVv
  have P0 := h.P0
  have P1 := h.P1
  rw [← hv, eV] at P0 P1
  have hPp : 0 < P := lt_of_lt_of_le (by positivity) P0
  have ge : ∀ x : ℝ, ⌈x⌉₊ ≤ k + 1 → x ≤ v := fun x hx => (Nat.le_ceil x).trans (by rw [hv]; exact_mod_cast hx)
  have w1 := ge _ (by omega : ⌈2 * C / c5⌉₊ ≤ k + 1)
  have w2 := ge _ (by omega : ⌈4 * K1⌉₊ ≤ k + 1)
  have w3 := ge _ (by omega : ⌈4 / c5⌉₊ ≤ k + 1)
  have w4 := ge _ (by omega : ⌈4 * ((f : ℝ) + 3) * M / c5⌉₊ ≤ k + 1)
  have w5 := ge _ (by omega : ⌈4 * (C + 1) / (cb * δ)⌉₊ ≤ k + 1)
  have w6 := ge _ (by omega : ⌈4 / (cb * cP)⌉₊ ≤ k + 1)
  rw [div_le_iff₀ (by positivity)] at w1 w3 w4 w5 w6
  have hb := h.b0
  have hb1 := h.b1
  rw [← hv] at hb hb1
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hCv : C / v ≤ C := div_le_self hC.le h.v1
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have huP : (u : ℝ) ≤ δ0 * (CP * (V * v)) := hu2.trans (mul_le_mul_of_nonneg_left P1 hδ00.le)
  set κ : ℕ := ⌈K1 / v * u⌉₊ with hκ
  have k1 : K1 / v * u ≤ κ := Nat.le_ceil _
  have k2 : (κ : ℝ) < K1 / v * u + 1 := Nat.ceil_lt_add_one (by positivity)
  have k3 : K1 / v * u ≤ δ0 * (K1 * CP) * V := by
    calc K1 / v * u ≤ K1 / v * (δ0 * (CP * (V * v))) := mul_le_mul_of_nonneg_left huP (by positivity)
      _ = _ := by field_simp
  have k4 : δ0 * (K1 * CP) * V ≤ cb * δ / 4 * V := by
    refine mul_le_mul_of_nonneg_right ?_ hV0.le
    calc δ0 * (K1 * CP) ≤ cb * δ / (4 * (K1 * CP)) * (K1 * CP) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = _ := by field_simp
  have k5 : δ0 * (K1 * CP) * V ≤ cb * cP / 4 * V := by
    refine mul_le_mul_of_nonneg_right ?_ hV0.le
    calc δ0 * (K1 * CP) ≤ cb * cP / (4 * (K1 * CP)) * (K1 * CP) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  have g5 : 4 * (C + 1) ≤ cb * δ * V :=
    w5.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hVv (by positivity))
  have g6 : 4 ≤ cb * cP * V :=
    w6.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hVv (by positivity))
  have hbu : b * u ≤ CB / v * u := mul_le_mul_of_nonneg_right hb1 u0
  have e0 : K1 / v * u = K / v * u + CB / v * u + 1 / v * u := by rw [hK1]; ring
  have q1 : 0 ≤ K / v * u := by positivity
  have q2 : 0 ≤ CB / v * u := by positivity
  have q3 : 0 ≤ 1 / v * u := by positivity
  refine ⟨κ, ⟨gr_lo h hb0.le ?_, gr_up h ?_ ?_⟩, ?_, ?_, ?_⟩
  · rw [← hv]
    have : 2 * C / v ≤ 1 / v * u := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hv0]; linarith
    linarith
  · have h1 : K1 / v * u ≤ 1 / 4 * u := by
      refine mul_le_mul_of_nonneg_right ?_ u0
      rw [div_le_iff₀ hv0]; linarith
    have h2 : (2 * κ : ℝ) ≤ u := by linarith
    exact_mod_cast h2
  · intro A hA h4
    have h4' : (u : ℝ) ≤ 4 * #(upS (k + 1) (f + 3) k A) := by exact_mod_cast h4
    have hAc : (#(upS (k + 1) (f + 3) k A) : ℝ) ≤ (f + 3) * #A := by exact_mod_cast card_upS_le hA
    have hAu : (u : ℝ) ≤ 4 * (f + 3) * #A := by linarith
    rcases lt_or_ge (#A : ℝ) (δ * v ^ (f + 2)) with h5 | h5
    · have hM : M ≤ #A := by
        have h6 : 4 * ((f : ℝ) + 3) * M ≤ 4 * (f + 3) * #A := by linarith
        have h7 : (M : ℝ) ≤ #A := le_of_mul_le_mul_left h6 (by positivity)
        exact_mod_cast h7
      obtain ⟨h6, h7⟩ := H1 k (by omega) A hA hM h5
      rw [← hv] at h6
      have h8 : 2 * (K1 / v * u) ≤ 8 * (f + 3) * K1 / v * #A := by
        calc 2 * (K1 / v * u) ≤ 2 * (K1 / v * (4 * (f + 3) * #A)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAu (by positivity)) (by norm_num)
          _ = _ := by ring
      linarith
    · rw [eV] at h5
      have h6 := h.up A hA
      rw [← hv] at h6
      have h7 : (#A : ℝ) ≤ #(upS (k + 1) (f + 3) k A) := by exact_mod_cast h.up0 A hA
      have h8 : cb * δ * V ≤ b * #(upS (k + 1) (f + 3) k A) := by
        calc cb * δ * V = cb / v * (δ * (V * v)) := by field_simp
          _ ≤ _ := mul_le_mul hb (h5.trans h7) (by positivity) hb0.le
      linarith
  · have h1 : (#(srt (k + 1) (f + 3) (k : ℤ)) : ℝ) + κ + 2 ≤ #(srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) := by
      rw [h.hP, h.hP']
      have h3 : cb * cP * V ≤ b * P := by
        calc cb * cP * V = cb / v * (cP * (V * v)) := by field_simp
          _ ≤ _ := mul_le_mul hb P0 (by positivity) hb0.le
      linarith
    exact_mod_cast h1
  · have : (1 - K / v) * u = u - K / v * u := by ring
    linarith
  · have e1 : rr (k + 1) (f + 3) k = 1 - b := by rw [hbdef]; ring
    rw [e1]
    have : (1 - b) * u = u - b * u := by ring
    linarith

/-- **Small rigid part.** -/
theorem rate3 (f : ℕ) (hf : 2 ≤ f) : ∃ c₅ : ℝ, 0 < c₅ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ u : ℕ, (u : ℝ) ≤ c₅ * ((k + 1 : ℕ) : ℝ) → Gr (k + 1) (f + 3) k u 0 ∧
      (¬ (f + 3) ∣ k → 1 ≤ u → Gr (k + 1) (f + 3) k u 1) ∧
      #(srt (k + 1) (f + 3) (k : ℤ)) + 1 + 2 ≤ #(srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) := by
  obtain ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n0, H⟩ := lv_ex f hf
  refine ⟨1 / (2 * CB), by positivity, n0 + ⌈2 * C⌉₊ + ⌈3 / (cb * cP)⌉₊ + 1, fun k hk u hu => ?_⟩
  have h := H k (by omega)
  set P := p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) with hPdef
  set b := 1 - rr (k + 1) (f + 3) k with hbdef
  set v : ℝ := ((k + 1 : ℕ) : ℝ) with hv
  have hv0 : 0 < v := by linarith [h.v1]
  have ge : ∀ x : ℝ, ⌈x⌉₊ < k + 1 → x < v := fun x hx => (Nat.le_ceil x).trans_lt (by rw [hv]; exact_mod_cast hx)
  have w1 := ge _ (by omega : ⌈2 * C⌉₊ < k + 1)
  have w2 := ge _ (by omega : ⌈3 / (cb * cP)⌉₊ < k + 1)
  rw [div_lt_iff₀ (by positivity)] at w2
  have hb := h.b0
  have hb1 := h.b1
  rw [← hv] at hb hb1
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have one : ∀ B ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ), #B ≤ u →
      #B ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) B) := by
    intro B hB hBu
    have h1 := h.lo B hB
    rw [← hv] at h1
    have h2 : (#B : ℝ) ≤ 1 / (2 * CB) * v := le_trans (by exact_mod_cast hBu) hu
    have h3 : b * #B ≤ 1 / 2 := by
      calc b * #B ≤ CB / v * (1 / (2 * CB) * v) := mul_le_mul hb1 h2 (Nat.cast_nonneg _) (by positivity)
        _ = _ := by field_simp
    have h4 : C / v < 1 / 2 := by rw [div_lt_iff₀ hv0]; linarith
    have h5 : (#B : ℝ) < #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) B) + 1 := by linarith
    have h6 : #B < #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) B) + 1 := by exact_mod_cast h5
    omega
  have lo : ∀ κ : ℕ, ∀ B ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ), ∀ W ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ),
      #B + #W ≤ u → #B + #W ≤ κ + #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) B)
        + #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) W) := by
    intro κ B hB W hW hBW
    have h1 := one B hB (by omega)
    have h2 := one W hW (by omega)
    omega
  refine ⟨⟨lo 0, fun A hA A' hA' r _ => ?_⟩, fun hdv hu1 => ⟨lo 1, fun A hA A' hA' r hr => ?_⟩, ?_⟩
  · have h1 := h.up0 A hA
    have h2 := h.up0 A' hA'
    omega
  · have h1 := h.up0 A hA
    have h2 := h.up0 A' hA'
    have nc : ∀ A ⊆ srt (k + 1) (f + 3) (k : ℤ), A.Nonempty → #A + 1 ≤ #(upS (k + 1) (f + 3) k A) := by
      intro A hA hne
      have hcst : ¬ Cst A := by
        intro hc
        obtain ⟨y, hy⟩ := hne
        obtain ⟨d, rfl⟩ := hc y hy
        have hs : ∑ _c : Fin (f + 3), d = k := by exact_mod_cast (mem_srt.1 (hA hy)).2.1
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
        exact hdv ⟨_, hs.symm⟩
      exact one_le_of_not_cst (s := f) (v := k + 1) (k := (k : ℤ)) (by push_cast; omega) hA hcst
    rcases A.eq_empty_or_nonempty with e1 | e1
    · rcases A'.eq_empty_or_nonempty with e2 | e2
      · have z : upS (k + 1) (f + 3) (k : ℤ) ∅ = ∅ := by
          unfold upS; refine filter_eq_empty_iff.2 fun x _ => ?_; simp
        rw [e1, e2, z, card_empty] at hr ⊢
        omega
      · have := nc A' hA' e2; omega
    · have := nc A hA e1; omega
  · have h1 : (#(srt (k + 1) (f + 3) (k : ℤ)) : ℝ) + 1 + 2 ≤ #(srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) := by
      rw [h.hP, h.hP']
      have P0 := h.P0
      rw [← hv] at P0
      have hv1 := h.v1
      rw [← hv] at hv1
      have h3 : cb * cP * v ≤ b * P := by
        have h4 : v * v ≤ v ^ (f + 2) := by
          calc v * v = v ^ 2 := by ring
            _ ≤ _ := pow_le_pow_right₀ hv1 (by omega)
        calc cb * cP * v = cb / v * (cP * (v * v)) := by field_simp
          _ ≤ _ := mul_le_mul hb ((mul_le_mul_of_nonneg_left h4 hcP.le).trans P0) (by positivity) hb0.le
      linarith
    exact_mod_cast h1

end StanleyLmn
