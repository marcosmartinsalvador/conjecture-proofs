import conjectures.stanley_lmn_scd.NC

/-!
# Choosing a good threshold for the top row
-/

namespace StanleyLmn

open Finset

/-- a discrete growth estimate -/
theorem growth {d : ℕ} (hd : 1 ≤ d) {c lam M : ℝ} (hc1 : c ≤ 1) (hl : 0 < lam)
    (hlc : 4 * d * lam ≤ c) (hM : 1 ≤ M) {b : ℕ → ℝ} {W Rm : ℕ} (h0 : 0 ≤ b 0)
    (h1 : ∀ j < W, b j + 1 ≤ b (j + 1))
    (h2 : ∀ j < W, ∀ R : ℕ, 1 ≤ R → R ≤ Rm → M * b (j + 1) ≤ (R : ℝ) ^ d →
      c * b (j + 1) ≤ R * (b (j + 1) - b j))
    (hW : lam * W + 1 ≤ Rm) : ∀ j ≤ W, 1 ≤ j → (lam * j) ^ d ≤ M * b j := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl1 : lam ≤ 1 := by nlinarith
  have hb0 : ∀ j ≤ W, (j : ℝ) ≤ b j := by
    intro j
    induction j with
    | zero => intro _; simpa using h0
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := h1 j (by omega)
      push_cast; linarith
  intro j
  induction j with
  | zero => intro _ h; omega
  | succ j ih =>
    intro hj _
    have hbj := hb0 (j + 1) hj
    have hT : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    set T : ℝ := ((j + 1 : ℕ) : ℝ) with hTd
    have hT1 : (1 : ℝ) ≤ T := by rw [hTd]; push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hb1 : 1 ≤ b (j + 1) := hT1.trans hbj
    rcases le_or_gt (lam * T) 1 with h3 | h3
    · calc (lam * T) ^ d ≤ 1 := pow_le_one₀ (by positivity) h3
        _ ≤ M * b (j + 1) := by nlinarith
    set R : ℕ := ⌈lam * T⌉₊ with hR
    have hR1 : lam * T ≤ R := Nat.le_ceil _
    have hR2 : (R : ℝ) < lam * T + 1 := Nat.ceil_lt_add_one (by positivity)
    rcases lt_or_ge ((R : ℝ) ^ d) (M * b (j + 1)) with h4 | h4
    · exact (pow_le_pow_left₀ (by positivity) hR1 d).trans h4.le
    have hj1 : 1 ≤ j := by
      by_contra h
      have : j = 0 := by omega
      rw [hTd, this] at h3
      simp at h3; linarith
    have hTW : T ≤ W := by rw [hTd]; exact_mod_cast hj
    have hRm : R ≤ Rm := by
      have : (R : ℝ) < Rm + 1 := by
        have := mul_le_mul_of_nonneg_left hTW hl.le
        linarith
      have : R < Rm + 1 := by exact_mod_cast this
      omega
    have hRp : 1 ≤ R := by
      have : (0 : ℝ) < R := by linarith
      have : 0 < R := by exact_mod_cast this
      omega
    have h5 := h2 j (by omega) R hRp hRm h4
    have hb := h1 j (by omega)
    have hbn : 0 ≤ b j := (Nat.cast_nonneg j).trans (hb0 j (by omega))
    -- `b (j+1) (1 - 2d/T) ≥ b j`
    have h6 : 2 * d * b (j + 1) ≤ T * (b (j + 1) - b j) := by
      have h7 : (R : ℝ) * (b (j + 1) - b j) ≤ 2 * (lam * T) * (b (j + 1) - b j) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h8 : 4 * d * lam * b (j + 1) ≤ c * b (j + 1) :=
        mul_le_mul_of_nonneg_right hlc (by linarith)
      have h9 : lam * (2 * d * b (j + 1)) ≤ lam * (T * (b (j + 1) - b j)) := by linarith
      exact le_of_mul_le_mul_left h9 hl
    have hT2 : 2 * (d : ℝ) ≤ T := by
      have : 4 * d * (lam * T) ≤ c * T := by nlinarith
      nlinarith
    have ih' := ih (by omega) hj1
    have hTj : (j : ℝ) = T - 1 := by rw [hTd]; push_cast; ring
    rw [hTj] at ih'
    have h7 : T * b j + 2 * d * b j ≤ T * b (j + 1) := by
      have : 2 * d * b j ≤ 2 * d * b (j + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      linarith
    -- Bernoulli
    have h8 : 1 - d / T ≤ (1 - 1 / T) ^ d := by
      have h := one_add_mul_le_pow (a := -(1 / T)) (by
        have : 1 / T ≤ 1 := by rw [div_le_one hT]; exact hT1
        linarith) d
      calc 1 - d / T = 1 + d * -(1 / T) := by ring
        _ ≤ _ := h
        _ = _ := by ring
    have h9 : (T - 1) ^ d = T ^ d * (1 - 1 / T) ^ d := by
      rw [← mul_pow]; congr 1; field_simp
    have h10 : T ^ d * T ≤ (T - 1) ^ d * (T + 2 * d) := by
      rw [h9, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc T ≤ (1 - d / T) * (T + 2 * d) := by
            have : (1 - d / T) * (T + 2 * d) = T + d * (T - 2 * d) / T := by field_simp; ring
            rw [this]
            have : 0 ≤ d * (T - 2 * d) / T :=
              div_nonneg (mul_nonneg (by linarith) (by linarith)) hT.le
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right h8 (by positivity)
    have h11 : lam ^ d * (T ^ d * T) ≤ M * b (j + 1) * T := by
      calc lam ^ d * (T ^ d * T) ≤ lam ^ d * ((T - 1) ^ d * (T + 2 * d)) :=
            mul_le_mul_of_nonneg_left h10 (by positivity)
        _ = (lam * (T - 1)) ^ d * (T + 2 * d) := by rw [mul_pow]; ring
        _ ≤ M * b j * (T + 2 * d) := mul_le_mul_of_nonneg_right ih' (by positivity)
        _ = M * (T * b j + 2 * d * b j) := by ring
        _ ≤ M * (T * b (j + 1)) := mul_le_mul_of_nonneg_left h7 (by linarith)
        _ = _ := by ring
    rw [mul_pow]
    have : lam ^ d * T ^ d * T ≤ M * b (j + 1) * T := by rw [mul_assoc]; exact h11
    exact le_of_mul_le_mul_right this hT

/-- small sets that are not constant, no ceiling -/
theorem small_gain (e : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ k R : ℕ, ∀ A ⊆ srt (k + 1) (e + 3) k, ¬ Cst A →
    2 * ((e + 3).factorial * #A) ≤ R ^ (e + 2) → (e + 3) * ((e + 3) * R) ≤ k →
    c * #A ≤ R * (#(upS (k + 1) (e + 3) k A) - #A) := by
  set q := e + 3 with hq
  set cf : ℝ := cw (e + 1) with hcf
  have hcfp : 0 < cf := cw_pos _
  have hcf1 : cf ≤ 1 := cw_le_one _
  have hqp : (1 : ℝ) ≤ q := by rw [hq]; push_cast; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  set C4 : ℝ := 2 * (q * (q * q.factorial)) with hC4
  have hfac : (1 : ℝ) ≤ q.factorial := by exact_mod_cast Nat.factorial_pos q
  have hC4p : 1 ≤ C4 := by
    rw [hC4]
    have h1 : 1 ≤ (q : ℝ) * q.factorial := by nlinarith
    nlinarith
  refine ⟨cf / (2 * C4), by positivity, ?_, fun k R A hA hcst hsm hRk => ?_⟩
  · rw [div_le_one (by positivity)]; linarith
  have hs1 : (1 : ℝ) ≤ #(upS (k + 1) (e + 3) k A) - #A := by
    have := one_le_of_not_cst (by push_cast; linarith) hA hcst
    have : (#A : ℝ) + 1 ≤ #(upS (k + 1) (e + 3) k A) := by exact_mod_cast this
    linarith
  set sA : ℝ := #(upS (k + 1) (e + 3) k A) - #A with hsA
  have h1 := iso (Nat.lt_succ_self k) hA hsm hRk (by omega)
  have h2 := flow_bound1 (r := e + 1) (v := k + 1) (k := k) (by push_cast; linarith) hA
  have h4 : cf * Per (k + 1) k A - cf ≤ sA := by
    have h3 : (#A : ℝ) + cf * Per (k + 1) k A ≤ #(upS (k + 1) (e + 3) k A) + cf := h2
    rw [hsA]; linarith
  have h5 : cf * Per (k + 1) k A / 2 ≤ sA := by linarith
  have h7 : (#A : ℝ) ≤ 2 * R * (q * (q * (q.factorial * Per (k + 1) k A))) := by
    exact_mod_cast h1
  have hRn : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  calc cf / (2 * C4) * #A ≤ cf / (2 * C4) * (2 * R * (q * (q * (q.factorial * Per (k + 1) k A)))) :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = R * (cf * Per (k + 1) k A / 2) := by
        have : 2 * (R : ℝ) * (q * (q * (q.factorial * Per (k + 1) k A)))
            = C4 * (R * Per (k + 1) k A) := by rw [hC4]; ring
        rw [this]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 hRn

/-- members with top row below `t` -/
def lowT {q : ℕ} (A : Finset (Fin (q + 1) → ℕ)) (t : ℕ) : Finset (Fin (q + 1) → ℕ) :=
  A.filter fun y => y (Fin.last q) < t

theorem lowT_srt {q v t : ℕ} {k : ℤ} {A : Finset (Fin (q + 1) → ℕ)} (hA : A ⊆ srt v (q + 1) k) :
    lowT A t ⊆ srt (t - 1) (q + 1) k := by
  intro y hy
  rw [lowT, mem_filter] at hy
  have h := mem_srt.1 (hA hy.1)
  refine mem_srt.2 ⟨fun a => ?_, h.2⟩
  have := h.2.2 (Fin.le_last a)
  omega

/-- what the ceiling `t - 1` costs -/
theorem ceil_cost {q v t : ℕ} {k : ℤ} {A : Finset (Fin (q + 1) → ℕ)} (hA : A ⊆ srt v (q + 1) k) :
    #(upS v (q + 1) k (lowT A t)) ≤ #(upS (t - 1) (q + 1) k (lowT A t))
      + #(A.filter fun y => y (Fin.last q) + 1 = t) := by
  classical
  have hA' : lowT A t ⊆ srt v (q + 1) k := (filter_subset _ _).trans hA
  have h : upS v (q + 1) k (lowT A t) ⊆ upS (t - 1) (q + 1) k (lowT A t)
      ∪ (A.filter fun y => y (Fin.last q) + 1 = t).image (fun y => ad y (Fin.last q)) := by
    intro x hx
    obtain ⟨h1, h2, a, ha, hy⟩ := (mem_upS hA').1 hx
    rw [mem_union]
    by_cases h3 : x (Fin.last q) < t
    · left
      refine (mem_upS (lowT_srt hA)).2 ⟨fun b => ?_, h2, a, ha, hy⟩
      have := h2 (Fin.le_last b); omega
    · right
      have hy' := mem_filter.1 hy
      have h4 : a = Fin.last q := by
        by_contra hne
        rw [dn_ne _ (Ne.symm hne)] at hy'
        exact h3 hy'.2
      subst h4
      rw [dn_self] at hy'
      refine mem_image.2 ⟨dn x (Fin.last q), mem_filter.2 ⟨hy'.1, ?_⟩, ad_dn ha.1⟩
      rw [dn_self]
      have := ha.1; omega
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem lowT_succ {q : ℕ} (A : Finset (Fin (q + 1) → ℕ)) (t : ℕ) :
    #(lowT A (t + 1)) = #(lowT A t) + #(A.filter fun y => y (Fin.last q) + 1 = t + 1) := by
  classical
  rw [← card_union_of_disjoint]
  · congr 1
    ext y
    simp only [lowT, mem_union, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : y (Fin.last q) < t
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · exact ⟨h1, by omega⟩
  · rw [disjoint_left]
    intro y h1 h2
    have := (mem_filter.1 h1).2
    have := (mem_filter.1 h2).2
    omega

/-- a constant set never loses -/
theorem cst_nonneg {q v : ℕ} {k : ℤ} {A : Finset (Fin (q + 1) → ℕ)} (hA : A ⊆ srt v (q + 1) k)
    (hk : k < (q + 1 : ℕ) * v) (hc : Cst A) : #A ≤ #(upS v (q + 1) k A) := by
  refine card_le_card_of_injOn (fun y => ad y (Fin.last q)) (fun y hy => ?_) ?_
  · obtain ⟨b, rfl⟩ := hc y hy
    refine ad_mem_upS hA hy (fun c hc => absurd hc (not_lt.2 (Fin.le_last c))) ?_
    have h := (mem_srt.1 (hA hy)).2.1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    by_contra h2
    have h3 : v ≤ b := not_lt.1 h2
    have h4 : (q + 1) * v ≤ (q + 1) * b := Nat.mul_le_mul_left _ h3
    have h5 : (((q + 1) * v : ℕ) : ℤ) ≤ ((q + 1) * b : ℕ) := by exact_mod_cast h4
    rw [h] at h5
    push_cast at h5 hk
    omega
  · intro y _ y' _ e
    have := congrArg (fun u => dn u (Fin.last q)) e
    simpa only [dn_ad] using this

/-- Either some threshold in the window is good, or the part below the window end is large. -/
theorem threshold (e : ℕ) {k t0 W : ℕ} {A : Finset (Fin (e + 3) → ℕ)}
    (hA : A ⊆ srt (k + 1) (e + 3) k) (hk : k < (e + 3) * t0) {c lam : ℝ} (hc1 : c ≤ 1)
    (hl : 0 < lam) (hlc : 8 * (e + 2) * lam ≤ c)
    (hsg : ∀ k R : ℕ, ∀ A ⊆ srt (k + 1) (e + 3) k, ¬ Cst A →
      2 * ((e + 3).factorial * #A) ≤ R ^ (e + 2) → (e + 3) * ((e + 3) * R) ≤ k →
      c * #A ≤ R * (#(upS (k + 1) (e + 3) k A) - #A))
    (hWk : ((e : ℝ) + 3) * ((e + 3) * (lam * W + 2)) ≤ k) (hW1 : 1 ≤ W) :
    (∃ j, 1 ≤ j ∧ j ≤ W ∧ 2 * (#(A.filter fun y => y (Fin.last (e + 2)) + 1 = t0 + j) : ℝ)
      ≤ #(upS (k + 1) (e + 3) k (lowT A (t0 + j))) - #(lowT A (t0 + j))) ∨
    (lam * W) ^ (e + 2) ≤ 2 * (e + 3).factorial * #(lowT A (t0 + W)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hng, hsm⟩ := hcon
  have hen : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hfac : (1 : ℝ) ≤ ((e + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (e + 3)
  set b : ℕ → ℝ := fun j => (#(lowT A (t0 + j)) : ℝ) with hb
  set Rm : ℕ := ⌊lam * W + 2⌋₊ with hRm
  have hRm1 : (Rm : ℝ) ≤ lam * W + 2 := Nat.floor_le (by positivity)
  have hRm2 : lam * W + 1 ≤ Rm := by
    have := Nat.lt_floor_add_one (lam * W + 2); linarith
  have hlow : ∀ t, lowT A t ⊆ srt (k + 1) (e + 3) k := fun t => (filter_subset _ _).trans hA
  -- facts about steps
  have hstep : ∀ j, j < W → 1 ≤ b (j + 1) - b j ∧ ¬ Cst (lowT A (t0 + (j + 1))) ∧
      (#(upS (k + 1) (e + 3) k (lowT A (t0 + (j + 1)))) : ℝ) - #(lowT A (t0 + (j + 1)))
        ≤ 2 * (b (j + 1) - b j) := by
    intro j hj
    have h1 := hng (j + 1) (by omega) hj
    have h2 := lowT_succ A (t0 + j)
    have h3 : b (j + 1) - b j = #(A.filter fun y => y (Fin.last (e + 2)) + 1 = t0 + (j + 1)) := by
      have : (#(lowT A (t0 + j + 1)) : ℝ) = #(lowT A (t0 + j))
          + #(A.filter fun y => y (Fin.last (e + 2)) + 1 = t0 + j + 1) := by exact_mod_cast h2
      simp only [hb, ← add_assoc] at this ⊢
      linarith
    have h4 : ¬ Cst (lowT A (t0 + (j + 1))) ∨
        (#(lowT A (t0 + (j + 1))) : ℝ) ≤ #(upS (k + 1) (e + 3) k (lowT A (t0 + (j + 1)))) := by
      by_cases hc : Cst (lowT A (t0 + (j + 1)))
      · right
        exact_mod_cast cst_nonneg (hlow _) (by push_cast; nlinarith) hc
      · exact Or.inl hc
    have h5 : (1 : ℝ) ≤ b (j + 1) - b j := by
      have h6 : (0 : ℝ) < b (j + 1) - b j := by
        rw [h3]
        rcases h4 with h4 | h4
        · have h7 := one_le_of_not_cst (by push_cast; linarith) (hlow _) h4
          have : (#(lowT A (t0 + (j + 1))) : ℝ) + 1
              ≤ #(upS (k + 1) (e + 3) k (lowT A (t0 + (j + 1)))) := by exact_mod_cast h7
          linarith
        · linarith
      rw [h3] at h6 ⊢
      exact_mod_cast h6
    refine ⟨h5, ?_, by rw [h3]; exact h1.le⟩
    -- a constant tuple has a small top row
    intro hc
    have h6 : 0 < #(A.filter fun y => y (Fin.last (e + 2)) + 1 = t0 + (j + 1)) := by
      have : (0 : ℝ) < #(A.filter fun y => y (Fin.last (e + 2)) + 1 = t0 + (j + 1)) := by
        rw [← h3]; linarith
      exact_mod_cast this
    obtain ⟨y, hy⟩ := card_pos.1 h6
    rw [mem_filter] at hy
    obtain ⟨b', hb'⟩ := hc y (mem_filter.2 ⟨hy.1, by omega⟩)
    have h7 := (mem_srt.1 (hA hy.1)).2.1
    rw [hb'] at h7 hy
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h7
    have h8 : (e + 3) * b' = k := by exact_mod_cast h7
    have h9 : t0 ≤ b' := by
      have : b' + 1 = t0 + (j + 1) := hy.2
      omega
    have := Nat.mul_le_mul_left (e + 3) h9
    omega
  have hg := growth (d := e + 2) (by omega) (c := c / 2) (lam := lam)
    (M := 2 * (e + 3).factorial) (b := b) (W := W) (Rm := Rm) (by linarith) hl
    (by push_cast; linarith) (by linarith) (Nat.cast_nonneg _)
    (fun j hj => by linarith [(hstep j hj).1]) (fun j hj R hR1 hR2 hR3 => ?_) hRm2 W le_rfl hW1
  · exact absurd hg (not_le.2 hsm)
  · obtain ⟨-, s2, s3⟩ := hstep j hj
    have h1 := hsg k R _ (hlow (t0 + (j + 1))) s2 (by
        have : (2 * (e + 3).factorial * #(lowT A (t0 + (j + 1))) : ℝ) ≤ (R : ℝ) ^ (e + 2) := hR3
        have h2 : 2 * (e + 3).factorial * #(lowT A (t0 + (j + 1))) ≤ R ^ (e + 2) := by
          exact_mod_cast this
        rw [mul_assoc] at h2; exact h2) (by
        have h2 : (R : ℝ) ≤ lam * W + 2 := le_trans (by exact_mod_cast hR2) hRm1
        have h3 : ((e : ℝ) + 3) * ((e + 3) * R) ≤ k := by
          refine le_trans ?_ hWk
          gcongr
        exact_mod_cast h3)
    have h4 : (R : ℝ) * (#(upS (k + 1) (e + 3) k (lowT A (t0 + (j + 1))))
        - #(lowT A (t0 + (j + 1)))) ≤ R * (2 * (b (j + 1) - b j)) :=
      mul_le_mul_of_nonneg_left s3 (Nat.cast_nonneg _)
    have h5 : c * b (j + 1) ≤ R * (2 * (b (j + 1) - b j)) := h1.trans h4
    linarith

end StanleyLmn
