import conjectures.stanley_lmn_scd.Grow

/-!
# How many chains of the rigid part can end: large rigid part
-/

namespace StanleyLmn

open Finset

/-- facts on a pair of neighbouring levels in the form used here -/
structure Lv (f : ℕ) (cb CB cP CP C : ℝ) (k : ℕ) (b P : ℝ) : Prop where
  v1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
  b0 : cb / ((k + 1 : ℕ) : ℝ) ≤ b
  b1 : b ≤ CB / ((k + 1 : ℕ) : ℝ)
  bh : b ≤ 1 / 2
  P0 : cP * ((k + 1 : ℕ) : ℝ) ^ (f + 2) ≤ P
  P1 : P ≤ CP * ((k + 1 : ℕ) : ℝ) ^ (f + 2)
  hP : (#(srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) : ℝ) = P
  hP' : (#(srt (k + 1) (f + 3) (k : ℤ)) : ℝ) = (1 - b) * P
  lo : ∀ B ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ),
    (#B : ℝ) ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) B) + b * #B + C / ((k + 1 : ℕ) : ℝ)
  up : ∀ A ⊆ srt (k + 1) (f + 3) k,
    b * #(upS (k + 1) (f + 3) k A) - C / ((k + 1 : ℕ) : ℝ) ≤ (#(upS (k + 1) (f + 3) k A) : ℝ) - #A
  up0 : ∀ A ⊆ srt (k + 1) (f + 3) k, #A ≤ #(upS (k + 1) (f + 3) k A)

theorem lv_ex (f : ℕ) (hf : 2 ≤ f) : ∃ cb CB cP CP C : ℝ, 0 < cb ∧ 0 < CB ∧ 0 < cP ∧ 0 < CP ∧ 0 < C ∧
    ∃ n₀ : ℕ, ∀ k ≥ n₀, Lv f cb CB cP CP C k (1 - rr (k + 1) (f + 3) k) (p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) := by
  obtain ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n0, H⟩ := low_size f hf
  refine ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n0, fun k hk => ?_⟩
  have hs := H k hk
  have h1 := hs.r0
  have h2 := hs.rmul
  refine ⟨by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)], hs.bl, hs.bh, by linarith,
    hs.lo.trans hs.mono, hs.hi, rfl, ?_, fun B hB => ?_, fun A hA => ?_, fun A hA => peck (by nlinarith) hA⟩
  · rw [show 1 - (1 - rr (k + 1) (f + 3) k) = rr (k + 1) (f + 3) k by ring, h2]; rfl
  · have := hs.dn B hB
    linarith
  · have := hs.up A hA
    linarith

variable {f : ℕ} {cb CB cP CP C b P : ℝ} {k : ℕ}

/-- condition on lower shadows -/
theorem gr_lo (h : Lv f cb CB cP CP C k b P) (hb : 0 ≤ b) {u κ : ℕ}
    (hκ : b * u + 2 * C / ((k + 1 : ℕ) : ℝ) ≤ κ) :
    ∀ B ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ), ∀ W ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ), #B + #W ≤ u →
      #B + #W ≤ κ + #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) B) + #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) W) := by
  intro B hB W hW hu
  have h1 := h.lo B hB
  have h2 := h.lo W hW
  have h3 : ((#B : ℝ) + #W) ≤ u := by exact_mod_cast hu
  have h4 := mul_le_mul_of_nonneg_left h3 hb
  have h5 : 2 * C / ((k + 1 : ℕ) : ℝ) = C / ((k + 1 : ℕ) : ℝ) + C / ((k + 1 : ℕ) : ℝ) := by ring
  have h6 : (#B : ℝ) + #W ≤ κ + #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) B)
      + #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) W) := by linarith
  exact_mod_cast h6

/-- condition on upper shadows, from a gain of one set with a large shadow -/
theorem gr_up (h : Lv f cb CB cP CP C k b P) {u κ : ℕ} (hu : 2 * κ ≤ u)
    (hg : ∀ A ⊆ srt (k + 1) (f + 3) k, u ≤ 4 * #(upS (k + 1) (f + 3) k A) →
      (κ : ℝ) ≤ (#(upS (k + 1) (f + 3) k A) : ℝ) - #A) :
    ∀ A ⊆ srt (k + 1) (f + 3) (k : ℤ), ∀ A' ⊆ srt (k + 1) (f + 3) (k : ℤ), ∀ r : ℕ,
      u ≤ r + #(upS (k + 1) (f + 3) k A) + #(upS (k + 1) (f + 3) k A') →
      κ + #A + #A' ≤ #(upS (k + 1) (f + 3) k A) + #(upS (k + 1) (f + 3) k A') + r := by
  intro A hA A' hA' r hr
  have h1 := h.up0 A hA
  have h2 := h.up0 A' hA'
  by_cases hκ : κ ≤ r
  · omega
  · by_cases h3 : u ≤ 4 * #(upS (k + 1) (f + 3) k A)
    · have h4 := hg A hA h3
      have h5 : κ + #A ≤ #(upS (k + 1) (f + 3) k A) := by
        have : (κ : ℝ) + #A ≤ #(upS (k + 1) (f + 3) k A) := by linarith
        exact_mod_cast this
      omega
    · have h4 := hg A' hA' (by omega)
      have h5 : κ + #A' ≤ #(upS (k + 1) (f + 3) k A') := by
        have : (κ : ℝ) + #A' ≤ #(upS (k + 1) (f + 3) k A') := by linarith
        exact_mod_cast this
      omega

/-- the same, for a large rigid part, where the gain has to be counted more carefully -/
theorem gr_up1 (h : Lv f cb CB cP CP C k b P) (hC : 0 ≤ C) (hb : 0 ≤ b) {u κ : ℕ} {E : ℝ} (hu : 2 * κ ≤ u)
    (hE : (κ : ℝ) ≤ b * u + E - C / ((k + 1 : ℕ) : ℝ))
    (hg : ∀ A ⊆ srt (k + 1) (f + 3) k, u ≤ 4 * #(upS (k + 1) (f + 3) k A) →
      b * #(upS (k + 1) (f + 3) k A) + E ≤ (#(upS (k + 1) (f + 3) k A) : ℝ) - #A ∨
        b * u + E ≤ (#(upS (k + 1) (f + 3) k A) : ℝ) - #A) :
    ∀ A ⊆ srt (k + 1) (f + 3) (k : ℤ), ∀ A' ⊆ srt (k + 1) (f + 3) (k : ℤ), ∀ r : ℕ,
      u ≤ r + #(upS (k + 1) (f + 3) k A) + #(upS (k + 1) (f + 3) k A') →
      κ + #A + #A' ≤ #(upS (k + 1) (f + 3) k A) + #(upS (k + 1) (f + 3) k A') + r := by
  have hCv : 0 ≤ C / ((k + 1 : ℕ) : ℝ) := by positivity
  have key : ∀ A ⊆ srt (k + 1) (f + 3) (k : ℤ), ∀ A' ⊆ srt (k + 1) (f + 3) (k : ℤ), ∀ r : ℕ,
      u ≤ r + #(upS (k + 1) (f + 3) k A) + #(upS (k + 1) (f + 3) k A') →
      u ≤ 4 * #(upS (k + 1) (f + 3) k A) →
      κ + #A + #A' ≤ #(upS (k + 1) (f + 3) k A) + #(upS (k + 1) (f + 3) k A') + r := by
    intro A hA A' hA' r hr h3
    have h1 := h.up A' hA'
    have h2 : (#A' : ℝ) ≤ #(upS (k + 1) (f + 3) k A') := by exact_mod_cast h.up0 A' hA'
    have hr' : (u : ℝ) ≤ r + #(upS (k + 1) (f + 3) k A) + #(upS (k + 1) (f + 3) k A') := by exact_mod_cast hr
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have goal : (κ : ℝ) + #A + #A' ≤ #(upS (k + 1) (f + 3) k A) + #(upS (k + 1) (f + 3) k A') + r := by
      rcases hg A hA h3 with h4 | h4
      · have h5 := mul_le_mul_of_nonneg_left hr' hb
        have h6 : b * r ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith [h.bh]) h0
        have h7 : b * (r + #(upS (k + 1) (f + 3) k A) + #(upS (k + 1) (f + 3) k A')) =
          b * r + b * #(upS (k + 1) (f + 3) k A) + b * #(upS (k + 1) (f + 3) k A') := by ring
        linarith
      · linarith
    exact_mod_cast goal
  intro A hA A' hA' r hr
  have h1 := h.up0 A hA
  have h2 := h.up0 A' hA'
  by_cases hκ : κ ≤ r
  · omega
  · by_cases h3 : u ≤ 4 * #(upS (k + 1) (f + 3) k A)
    · exact key A hA A' hA' r hr h3
    · have := key A' hA' A hA r (by omega) (by omega)
      omega

theorem gain_mid {a n b c V : ℝ} (hb : b ≤ 1 / 2) (hc : 0 ≤ c * V) (h : 1 / (1 - b) * a + c * V ≤ n) :
    b * n + c / 2 * V ≤ n - a := by
  have h1 : 0 < 1 - b := by linarith
  have h2 := mul_le_mul_of_nonneg_left h h1.le
  have h3 : (1 - b) * (1 / (1 - b) * a + c * V) = a + (1 - b) * (c * V) := by field_simp
  rw [h3] at h2
  have h4 : 1 / 2 * (c * V) ≤ (1 - b) * (c * V) := mul_le_mul_of_nonneg_right (by linarith) hc
  linarith

theorem gain_big {a n b P C v η τ cb cP V : ℝ} (hv : 1 ≤ v) (hC : 0 ≤ C) (hb0 : cb / v ≤ b) (hcb : 0 < cb)
    (hb : b ≤ 1 / 2) (hP : cP * (V * v) ≤ P) (hη : η ≤ τ / 2) (hτ : 0 ≤ τ) (hcP : 0 ≤ cP) (hV : 0 ≤ V)
    (h1 : (1 - η) * ((1 - b) * P) ≤ a) (h2 : b * n - C / v ≤ n - a) {u : ℝ} (hu : u ≤ (1 - τ) * P) :
    b * u + (cb * cP * τ / 2 * V - 2 * C) ≤ n - a := by
  have hv0 : 0 < v := by linarith
  have hb' : 0 < b := lt_of_lt_of_le (by positivity) hb0
  have hCv : C / v ≤ C := div_le_self hC hv
  have hP0 : 0 ≤ P := le_trans (by positivity) hP
  -- `n` is large
  have h3 : (1 - η) * P - 2 * C ≤ n := by
    by_contra hcon
    push Not at hcon
    have h4 : (1 - b) * n < (1 - b) * ((1 - η) * P - 2 * C) := mul_lt_mul_of_pos_left hcon (by linarith)
    have h5 : (1 - b) * ((1 - η) * P - 2 * C) = (1 - η) * ((1 - b) * P) - 2 * (1 - b) * C := by ring
    have h6 : C ≤ 2 * (1 - b) * C := by
      have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * (1 - b)) hC
      linarith
    have h7 : (1 - b) * n = n - b * n := by ring
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hb'.le
  have h5 := mul_le_mul_of_nonneg_left hu hb'.le
  have h6 : b * (τ / 2 * P) ≤ b * ((τ - η) * P) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hP0) hb'.le
  have h7 : cb * cP * τ / 2 * V ≤ b * (τ / 2 * P) := by
    calc cb * cP * τ / 2 * V = cb / v * (τ / 2 * (cP * (V * v))) := by field_simp
      _ ≤ b * (τ / 2 * P) := mul_le_mul hb0 (mul_le_mul_of_nonneg_left hP (by positivity)) (by positivity) hb'.le
  have h8 : b * (2 * C) ≤ 1 / 2 * (2 * C) := mul_le_mul_of_nonneg_right hb (by linarith)
  have e1 : b * ((1 - η) * P - 2 * C) = b * ((1 - τ) * P) + b * ((τ - η) * P) - b * (2 * C) := by ring
  linarith

/-- **Large rigid part.** -/
theorem rate1 (f : ℕ) (hf : 2 ≤ f) (τ δ : ℝ) (hτ : 0 < τ) (hδ : 0 < δ) : ∃ c₃ : ℝ, 0 < c₃ ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ u : ℕ, δ * p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) ≤ u → (u : ℝ) ≤ (1 - τ) * p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) →
    ∃ κ : ℕ, Gr (k + 1) (f + 3) k u κ ∧
      #(srt (k + 1) (f + 3) (k : ℤ)) + κ + 2 ≤ #(srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) ∧
      (u : ℝ) - κ ≤ (rr (k + 1) (f + 3) k - c₃ / ((k + 1 : ℕ) : ℝ)) * u := by
  obtain ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n0, H⟩ := lv_ex f hf
  set η : ℝ := min (τ / 2) (δ * cP / (4 * (f + 3))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨c, hc, n1, H1⟩ := up_mid f η hη0
  set e : ℝ := min (c / 2) (cb * cP * τ / 4) with he
  have he0 : 0 < e := by positivity
  set c3 : ℝ := e / (4 * CP) with hc3
  have hc30 : 0 < c3 := by positivity
  refine ⟨c3, hc30, n0 + n1 + 1 + ⌈8 * (C + 1) / (cb * cP * τ)⌉₊ + ⌈4 * (1 + C) / e⌉₊ + ⌈8 * (CB + c3)⌉₊
    + ⌈3 / (δ * cP)⌉₊ + ⌈2 * C / (c3 * (δ * cP))⌉₊, fun k hk u hu1 hu2 => ?_⟩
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
  have w1 := ge _ (by omega : ⌈8 * (C + 1) / (cb * cP * τ)⌉₊ ≤ k + 1)
  have w2 := ge _ (by omega : ⌈4 * (1 + C) / e⌉₊ ≤ k + 1)
  have w3 := ge _ (by omega : ⌈8 * (CB + c3)⌉₊ ≤ k + 1)
  have w4 := ge _ (by omega : ⌈3 / (δ * cP)⌉₊ ≤ k + 1)
  have w5 := ge _ (by omega : ⌈2 * C / (c3 * (δ * cP))⌉₊ ≤ k + 1)
  rw [div_le_iff₀ (by positivity)] at w1 w2 w4 w5
  have hb := h.b0
  rw [← hv] at hb
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hCv : C / v ≤ C := div_le_self hC.le h.v1
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  -- `u` is large
  have huV : δ * cP * (V * v) ≤ u := by
    refine le_trans ?_ hu1
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left P0 hδ.le
  have huv : δ * cP * v ≤ u := by
    refine le_trans ?_ huV
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right (h.v1.trans hVv) hv0.le
    linarith
  have huP : (u : ℝ) ≤ CP * (V * v) := by
    refine (hu2.trans ?_).trans P1
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - τ ≤ 1) hPp.le
    linarith
  set κ : ℕ := ⌈(b + c3 / v) * u⌉₊ with hκ
  have k1 : (b + c3 / v) * u ≤ κ := Nat.le_ceil _
  have k2 : (κ : ℝ) < (b + c3 / v) * u + 1 := Nat.ceil_lt_add_one (by positivity)
  have k3 : c3 / v * u ≤ e / 4 * V := by
    calc c3 / v * u ≤ c3 / v * (CP * (V * v)) := mul_le_mul_of_nonneg_left huP (by positivity)
      _ = e / 4 * V := by rw [hc3]; field_simp
  have k4 : (b + c3 / v) * u = b * u + c3 / v * u := by ring
  have g1 : 4 * (1 + C) ≤ e * V := w2.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hVv he0.le)
  have g2 : 8 * (C + 1) ≤ cb * cP * τ * V :=
    w1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hVv (by positivity))
  have g3 : 4 * e * V ≤ cb * cP * τ * V :=
    mul_le_mul_of_nonneg_right (by have := min_le_right (c / 2) (cb * cP * τ / 4); linarith) hV0.le
  refine ⟨κ, ⟨gr_lo h hb0.le ?_, gr_up1 h hC.le hb0.le (E := e * V) ?_ ?_ ?_⟩, ?_, ?_⟩
  · -- lower side
    rw [← hv]
    have : 2 * C / v ≤ c3 / v * u := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hv0]
      have := mul_le_mul_of_nonneg_left huv hc30.le
      linarith
    linarith
  · have h1 : (b + c3 / v) * u ≤ 1 / 8 * u := by
      refine mul_le_mul_of_nonneg_right ?_ u0
      have h2 := h.b1
      rw [← hv] at h2
      have h3 : CB / v + c3 / v ≤ 1 / 8 := by
        rw [← add_div, div_le_iff₀ hv0]; linarith
      linarith
    have h2 : (2 * κ : ℝ) ≤ u := by linarith
    exact_mod_cast h2
  · rw [← hv]; linarith
  · intro A hA h4
    have h4' : (u : ℝ) ≤ 4 * #(upS (k + 1) (f + 3) k A) := by exact_mod_cast h4
    have hAc : (#(upS (k + 1) (f + 3) k A) : ℝ) ≤ (f + 3) * #A := by exact_mod_cast card_upS_le hA
    have hAη : η * (V * v) ≤ #A := by
      have h5 : η * (V * v) ≤ δ * cP / (4 * (f + 3)) * (V * v) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      have h6 : δ * cP * (V * v) ≤ 4 * ((f + 3) * #A) := by linarith
      have h7 : δ * cP / (4 * (f + 3)) * (V * v) ≤ #A := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
      linarith
    have ha2 : (k : ℝ) = v - 1 := by rw [hv]; push_cast; ring
    have hv2 : 2 ≤ v := by rw [hv]; exact_mod_cast (by omega : 2 ≤ k + 1)
    rcases le_or_gt (#A : ℝ) ((1 - η) * p (k + 1) (f + 3) k) with h5 | h5
    · left
      have h6 := H1 (k + 1) (by omega) k (by push_cast; push_cast at hv; linarith) (by
        push_cast; push_cast at hv; have : (0 : ℝ) ≤ f * v := by positivity
        nlinarith) A hA (by rw [← hv, eV]; exact hAη) h5
      have e1 : p (k + 1) (f + 3) ((k : ℤ) + 1) = P := by rw [hPdef]; push_cast; rfl
      have e2 : p (k + 1) (f + 3) (k : ℤ) = (1 - b) * P := h.hP'
      rw [e1, e2, ← hv, ← hV] at h6
      have e3 : P / ((1 - b) * P) = 1 / (1 - b) := by
        have : 1 - b ≠ 0 := by have := h.bh; intro h; linarith
        field_simp
      rw [e3] at h6
      have h7 := gain_mid h.bh (by positivity) h6
      have h8 : e * V ≤ c / 2 * V := mul_le_mul_of_nonneg_right (min_le_left _ _) hV0.le
      linarith
    · right
      have e2 : p (k + 1) (f + 3) (k : ℤ) = (1 - b) * P := h.hP'
      rw [e2] at h5
      have h6 := h.up A hA
      rw [← hv] at h6
      have h7 := gain_big h.v1 hC.le hb hcb h.bh P0 (min_le_left _ _) hτ.le hcP.le hV0.le h5.le h6 hu2
      linarith
  · have h1 : (#(srt (k + 1) (f + 3) (k : ℤ)) : ℝ) + κ + 2 ≤ #(srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) := by
      rw [h.hP, h.hP']
      have h2 := mul_le_mul_of_nonneg_left hu2 hb0.le
      have h3 : cb * cP * τ * V ≤ b * (τ * P) := by
        calc cb * cP * τ * V = cb / v * (τ * (cP * (V * v))) := by field_simp
          _ ≤ _ := mul_le_mul hb (mul_le_mul_of_nonneg_left P0 hτ.le) (by positivity) hb0.le
      have h4 : b * ((1 - τ) * P) = b * P - b * (τ * P) := by ring
      linarith
    exact_mod_cast h1
  · have e1 : rr (k + 1) (f + 3) k = 1 - b := by rw [hbdef]; ring
    rw [e1]
    have : (1 - b - c3 / v) * u = u - (b + c3 / v) * u := by ring
    linarith

end StanleyLmn
