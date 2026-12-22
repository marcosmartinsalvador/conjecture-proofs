import conjectures.stanley_lmn_scd.Asm

/-!
# A bounded number of tokens: only sets of bounded size have to be checked
-/

namespace StanleyLmn

open Finset

theorem cst_le_one {q k v : ℕ} {A : Finset (Fin (q + 1) → ℕ)} (hA : A ⊆ srt v (q + 1) k) (h : Cst A) :
    #A ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  obtain ⟨b, rfl⟩ := h x hx
  obtain ⟨b', rfl⟩ := h y hy
  have h1 := (mem_srt.1 (hA hx)).2.1
  have h2 := (mem_srt.1 (hA hy)).2.1
  have h3 : (q + 1) * b = (q + 1) * b' := by
    have : ((∑ _a : Fin (q + 1), b : ℕ) : ℤ) = ((∑ _a : Fin (q + 1), b' : ℕ) : ℤ) := h1.trans h2.symm
    have := Int.natCast_inj.1 this
    simpa using this
  have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) h3
  rw [this]

/-- Small sets of large bounded size grow by as much as we like. -/
theorem sg2 (e : ℕ) (K S : ℝ) (hK : 0 < K) : ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ A ⊆ srt (k + 1) (e + 3) k, M ≤ #A → #A < δ * ((k + 1 : ℕ) : ℝ) ^ (e + 2) →
      K / ((k + 1 : ℕ) : ℝ) * #A ≤ (#(upS (k + 1) (e + 3) k A) : ℝ) - #A ∧
      S ≤ (#(upS (k + 1) (e + 3) k A) : ℝ) - #A := by
  obtain ⟨c, hc, -, H⟩ := small_gain e
  set N : ℕ := (e + 3).factorial with hN
  have hN1 : 1 ≤ N := Nat.factorial_pos _
  have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set κ : ℝ := min (c / K) (1 / (2 * ((e : ℝ) + 3) ^ 2)) with hκ
  have hκp : 0 < κ := by positivity
  set R0 : ℕ := ⌈4 * N * S / c⌉₊ + 1 with hR0
  refine ⟨(κ / 2) ^ (e + 2) / (2 * N), by positivity, R0 ^ (e + 2) + 2, ⌈2 / κ⌉₊ + 1,
    fun k hk A hA hM hAδ => ?_⟩
  set v : ℝ := ((k + 1 : ℕ) : ℝ) with hv
  have hk1 : 1 ≤ k := by omega
  have hv0 : 0 < v := by rw [hv]; positivity
  have w : 2 ≤ κ * v := by
    have h1 : 2 / κ ≤ v := (Nat.le_ceil _).trans (by rw [hv]; exact_mod_cast (by omega : ⌈2 / κ⌉₊ ≤ k + 1))
    have := (div_le_iff₀ hκp).1 h1; linarith
  set R1 : ℕ := ⌊κ * v⌋₊ with hR1
  have r1 : (R1 : ℝ) ≤ κ * v := Nat.floor_le (by positivity)
  have r2 : κ / 2 * v ≤ R1 := by
    have : κ * v < R1 + 1 := Nat.lt_floor_add_one _
    linarith
  have hex : 2 * (N * #A) ≤ R1 ^ (e + 2) := by
    have h1 : 2 * (N * (#A : ℝ)) ≤ (R1 : ℝ) ^ (e + 2) := by
      calc 2 * (N * (#A : ℝ)) ≤ 2 * (N * ((κ / 2) ^ (e + 2) / (2 * N) * v ^ (e + 2))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hAδ.le (by linarith)
        _ = (κ / 2 * v) ^ (e + 2) := by rw [mul_pow]; field_simp
        _ ≤ _ := pow_le_pow_left₀ (by positivity) r2 _
    exact_mod_cast h1
  classical
  have hE : ∃ R : ℕ, 2 * (N * #A) ≤ R ^ (e + 2) := ⟨R1, hex⟩
  set R := Nat.find hE with hR
  have hR2 : 2 * (N * #A) ≤ R ^ (e + 2) := Nat.find_spec hE
  have hRR1 : R ≤ R1 := Nat.find_min' hE hex
  have hRR0 : R0 < R := by
    by_contra h'
    push Not at h'
    have h1 : R ^ (e + 2) ≤ R0 ^ (e + 2) := Nat.pow_le_pow_left h' _
    have h2 : #A ≤ N * #A := Nat.le_mul_of_pos_left _ hN1
    omega
  obtain ⟨t, ht⟩ : ∃ t, R = t + 1 := ⟨R - 1, by omega⟩
  have ht1 : t ^ (e + 2) < 2 * (N * #A) := by
    have := Nat.find_min hE (m := t) (by omega)
    omega
  have ht0 : R0 ≤ t := by omega
  have hncst : ¬ Cst A := fun h => by have := cst_le_one hA h; omega
  have hRk : (e + 3) * ((e + 3) * R) ≤ k := by
    have h1 : (R : ℝ) ≤ κ * v := le_trans (by exact_mod_cast hRR1) r1
    have h2 : κ * v ≤ 1 / (2 * ((e : ℝ) + 3) ^ 2) * v := mul_le_mul_of_nonneg_right (min_le_right _ _) hv0.le
    have h3 : ((e : ℝ) + 3) ^ 2 * R ≤ v / 2 := by
      calc ((e : ℝ) + 3) ^ 2 * R ≤ ((e : ℝ) + 3) ^ 2 * (1 / (2 * ((e : ℝ) + 3) ^ 2) * v) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = v / 2 := by field_simp
    have h4 : v / 2 ≤ k := by
      rw [hv]; push_cast; have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    have h5 : ((e : ℝ) + 3) * (((e : ℝ) + 3) * R) ≤ k := by
      calc _ = ((e : ℝ) + 3) ^ 2 * R := by ring
        _ ≤ _ := h3.trans h4
    exact_mod_cast h5
  have key := H k R A hA hncst hR2 hRk
  set s : ℝ := (#(upS (k + 1) (e + 3) k A) : ℝ) - #A with hs
  have hRp : (0 : ℝ) < R := by rw [ht]; positivity
  have hA0 : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := by
    by_contra h'; push Not at h'
    have := mul_neg_of_pos_of_neg hRp h'
    have : 0 ≤ c * (#A : ℝ) := by positivity
    linarith
  constructor
  · have h1 : (R : ℝ) ≤ c / K * v := by
      calc (R : ℝ) ≤ κ * v := le_trans (by exact_mod_cast hRR1) r1
        _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_left _ _) hv0.le
    have h2 : c * #A ≤ c / K * v * s := key.trans (mul_le_mul_of_nonneg_right h1 hs0)
    have h3 : c * (K / v * #A) ≤ c * s := by
      have h4 : c * (K / v * #A) = K / v * (c * #A) := by ring
      have h5 : K / v * (c / K * v * s) = c * s := by field_simp
      rw [h4, ← h5]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    exact le_of_mul_le_mul_left h3 hc
  · have t0 : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
    have h1 : (t : ℝ) ^ (e + 2) ≤ 2 * (N * #A) := by exact_mod_cast ht1.le
    have h2 : c * (t : ℝ) ^ (e + 2) ≤ 2 * N * (R * s) := by
      calc c * (t : ℝ) ^ (e + 2) ≤ c * (2 * (N * #A)) := mul_le_mul_of_nonneg_left h1 hc.le
        _ = 2 * N * (c * #A) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
    have h3 : (R : ℝ) ≤ 2 * t := by rw [ht]; push_cast; linarith
    have h4 : 2 * N * (R * s) ≤ 2 * N * (2 * t * s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hs0) (by positivity)
    have h5 : c * ((t : ℝ) ^ (e + 1)) ≤ 4 * N * s := by
      have h6 : t * (c * (t : ℝ) ^ (e + 1)) ≤ t * (4 * N * s) := by
        calc t * (c * (t : ℝ) ^ (e + 1)) = c * (t : ℝ) ^ (e + 2) := by ring
          _ ≤ _ := h2.trans h4
          _ = _ := by ring
      exact le_of_mul_le_mul_left h6 (by linarith)
    have h7 : (t : ℝ) ≤ (t : ℝ) ^ (e + 1) := by
      calc (t : ℝ) = (t : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ t0 (by omega)
    have h8 : 4 * N * S / c ≤ t := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (by omega : ⌈4 * N * S / c⌉₊ ≤ t)
    have h9 : 4 * N * S ≤ t * c := (div_le_iff₀ hc).1 h8
    have h10 : c * t ≤ 4 * N * s := (mul_le_mul_of_nonneg_left h7 hc.le).trans h5
    have h11 : 4 * N * S ≤ 4 * N * s := by linarith
    exact le_of_mul_le_mul_left h11 (by positivity)

/-- sets that are neither very small nor large are fine if there are `q` tokens -/
theorem bdd_good {f k q : ℕ} {cb CB cP CP C : ℝ} (hCB : 0 < CB) (hC : 0 < C)
    (hs : LowSize f cb CB cP CP C k) {X Y X' Y' A : Finset (Fin (f + 3) → ℕ)}
    (hX : #X = q) (hY' : #Y' = q) (hk : 4 * CB ≤ ((k + 1 : ℕ) : ℝ))
    (h1 : 4 * CB / ((k + 1 : ℕ) : ℝ) * #A ≤ (#(upS (k + 1) (f + 3) k A) : ℝ) - #A)
    (h2 : 2 * C + 4 * q ≤ (#(upS (k + 1) (f + 3) k A) : ℝ) - #A) :
    Good (k + 1) (f + 3) k X Y X' Y' A := by
  intro _ G hG _ hGA
  have hdn := hs.dn G hG
  have hbh := hs.bh
  have hr0 := hs.r0
  have o1 := card_sdiff_ge (upS (k + 1) (f + 3) k A) X q (by
    rw [← hX]; exact_mod_cast card_le_card inter_subset_right)
  have o2 := card_sdiff_ge (loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G) Y' q (by
    rw [← hY']; exact_mod_cast card_le_card inter_subset_right)
  have hGN : (#G : ℝ) ≤ #(upS (k + 1) (f + 3) k A) := by
    have : #(upS (k + 1) (f + 3) k A \ X) ≤ #(upS (k + 1) (f + 3) k A) := card_le_card sdiff_subset
    exact_mod_cast hGA.trans this
  set v : ℝ := ((k + 1 : ℕ) : ℝ) with hv
  have hv1 : 1 ≤ v := by rw [hv]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hv0 : 0 < v := by linarith
  set n : ℝ := (#(upS (k + 1) (f + 3) k A) : ℝ) with hn
  set r := rr (k + 1) (f + 3) k with hr
  have hCv : C / v ≤ C := div_le_self hC.le hv1
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have e1 : (1 - r) * #G ≤ CB / v * n := by
    rcases le_total 0 (1 - r) with h | h
    · exact mul_le_mul hbh hGN (Nat.cast_nonneg _) (by positivity)
    · have h3 : (1 - r) * (#G : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)
      have : 0 ≤ CB / v * n := by positivity
      linarith
  have e2 : CB / v * n = CB / v * (n - #A) + 1 / 4 * (4 * CB / v * #A) := by ring
  have e3 : CB / v ≤ 1 / 4 := by rw [div_le_div_iff₀ hv0 (by norm_num)]; linarith
  have hs0 : 0 ≤ n - #A := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    linarith
  have e4 : CB / v * (n - #A) ≤ 1 / 4 * (n - #A) := mul_le_mul_of_nonneg_right e3 hs0
  have goal : (#A : ℝ) + #G ≤ #(upS (k + 1) (f + 3) k A \ X)
      + #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y') := by linarith
  unfold Ineq
  exact_mod_cast goal

/-- **A bounded number of tokens.** -/
theorem bdd (f : ℕ) (hf : 2 ≤ f) (q : ℕ) : ∃ M : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ X Y X' Y' : Finset (Fin (f + 3) → ℕ),
    X ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) → X' ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) →
    Y ⊆ srt (k + 1) (f + 3) k → Y' ⊆ srt (k + 1) (f + 3) k →
    #X = q → #X' = q → #Y = q → #Y' = q →
    (∀ A ⊆ srt (k + 1) (f + 3) k, #A ≤ M → Good (k + 1) (f + 3) k X Y X' Y' A) →
    (∀ A ⊆ srt (k + 1) (f + 3) k, #A ≤ M → Good (k + 1) (f + 3) k X' Y' X Y A) →
    SPt (k + 1) (f + 3) k X Y X' Y' := by
  obtain ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n0, H⟩ := low_size f hf
  obtain ⟨δ, hδ, M, n1, H1⟩ := sg2 f (4 * CB) (2 * C + 4 * q) (by positivity)
  obtain ⟨ω, hω, n2, H2⟩ := asm f hf δ hδ
  refine ⟨M, n0 + n1 + n2 + ⌈4 * CB⌉₊ + ⌈q / ω⌉₊, fun k hk X Y X' Y' hX hX' hY hY' cX cX' cY cY' g1 g2 => ?_⟩
  have w1 : 4 * CB ≤ ((k + 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (by omega : ⌈4 * CB⌉₊ ≤ k + 1))
  have w2 : q / ω ≤ ((k + 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (by omega : ⌈q / ω⌉₊ ≤ k + 1))
  have hv1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have w3 : (q : ℝ) ≤ ω * ((k + 1 : ℕ) : ℝ) ^ (f + 1) := by
    have h1 := (div_le_iff₀ hω).1 w2
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (f + 1) := by
      calc ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ hv1 (by omega)
    have h3 := mul_le_mul_of_nonneg_left h2 hω.le
    linarith
  have hs := H k (by omega)
  refine H2 k (by omega) X Y X' Y' hX hX' hY hY' (cX.trans cX'.symm) (cY.trans cY'.symm) ?_ ?_ ?_ ?_
  · intro A hA hAδ
    rcases le_total #A M with h | h
    · exact g1 A hA h
    · obtain ⟨h1, h2⟩ := H1 k (by omega) A hA h hAδ
      exact bdd_good hCB hC hs cX cY' w1 h1 h2
  · intro A hA hAδ
    rcases le_total #A M with h | h
    · exact g2 A hA h
    · obtain ⟨h1, h2⟩ := H1 k (by omega) A hA h hAδ
      exact bdd_good hCB hC hs cX' cY w1 h1 h2
  · intro A _ _
    refine le_trans ?_ w3
    rw [← cX]; exact_mod_cast card_le_card inter_subset_right
  · intro G _ _
    refine le_trans ?_ w3
    rw [← cY']; exact_mod_cast card_le_card inter_subset_right

end StanleyLmn
