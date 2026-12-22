import conjectures.stanley_lmn_scd.Upper

/-!
# Lower shadows
-/

namespace StanleyLmn

open Finset

/-- lower shadow among increasing tuples -/
noncomputable def loS (v q : ℕ) (k : ℤ) (F : Finset (Fin q → ℕ)) : Finset (Fin q → ℕ) :=
  (srt v q (k - 1)).filter fun y => ∃ x ∈ F, y ≤ x

/-- complement in the box -/
def cmp {q : ℕ} (v : ℕ) (x : Fin q → ℕ) : Fin q → ℕ := fun a => v - x (Fin.rev a)

theorem cmp_cmp {q v : ℕ} {x : Fin q → ℕ} (hx : ∀ a, x a ≤ v) : cmp v (cmp v x) = x := by
  funext a
  have := hx a
  simp only [cmp, Fin.rev_rev]; omega

theorem cmp_srt {q v : ℕ} {k : ℤ} {x : Fin q → ℕ} (hx : x ∈ srt v q k) :
    cmp v x ∈ srt v q (q * v - k) := by
  obtain ⟨h1, h2, h3⟩ := mem_srt.1 hx
  refine mem_srt.2 ⟨fun a => Nat.sub_le _ _, ?_, fun a b hab => ?_⟩
  · have e : (∑ a, cmp v x a) + ∑ a, x a = q * v := by
      rw [← Equiv.sum_comp Fin.revPerm x, ← sum_add_distrib]
      rw [sum_congr rfl (g := fun _ => v) (fun a _ => by
        simp only [cmp, Fin.revPerm_apply]; have := h1 (Fin.rev a); omega)]
      simp
    have : ((∑ a, cmp v x a : ℕ) : ℤ) + (∑ a, x a : ℕ) = q * v := by exact_mod_cast e
    omega
  · have := h3 (Fin.rev_le_rev.2 hab)
    simp only [cmp]; omega

theorem cmp_le {q v : ℕ} {x y : Fin q → ℕ} (h : x ≤ y) : cmp v y ≤ cmp v x := by
  intro a
  have h' : x (Fin.rev a) ≤ y (Fin.rev a) := h _
  simp only [cmp]; omega

theorem card_cmp {q v : ℕ} {k : ℤ} {F : Finset (Fin q → ℕ)} (hF : F ⊆ srt v q k) :
    #(F.image (cmp v)) = #F := by
  refine card_image_of_injOn fun x hx y hy h => ?_
  have e : cmp v x = cmp v y := h
  rw [← cmp_cmp (mem_srt.1 (hF hx)).1, ← cmp_cmp (mem_srt.1 (hF hy)).1, e]

theorem img_srt {q v : ℕ} {k : ℤ} {F : Finset (Fin q → ℕ)} (hF : F ⊆ srt v q k) :
    F.image (cmp v) ⊆ srt v q (q * v - k) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  exact cmp_srt (hF hy)

theorem p_symm (v q : ℕ) (k : ℤ) : p v q (q * v - k) = p v q k := by
  have h : ∀ k : ℤ, #(srt v q k) ≤ #(srt v q (q * v - k)) := fun k => by
    rw [← card_cmp (subset_refl (srt v q k))]; exact card_le_card (img_srt (subset_refl _))
  have h1 := h k
  have h2 := h (q * v - k)
  have e : (q : ℤ) * v - (q * v - k) = k := by ring
  rw [e] at h2
  unfold p; exact_mod_cast le_antisymm h2 h1

theorem card_loS {q v : ℕ} {k : ℤ} {F : Finset (Fin q → ℕ)} (hF : F ⊆ srt v q k) :
    #(upS v q (q * v - k) (F.image (cmp v))) ≤ #(loS v q k F) := by
  have hU : upS v q (q * v - k) (F.image (cmp v)) ⊆ srt v q (q * v - k + 1) := filter_subset _ _
  rw [← card_cmp hU]
  refine card_le_card fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  obtain ⟨h1, y, hy, hyx⟩ := mem_filter.1 hx
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hy
  refine mem_filter.2 ⟨?_, w, hw, ?_⟩
  · have := cmp_srt h1
    have e : (q : ℤ) * v - (q * v - k + 1) = k - 1 := by ring
    rwa [e] at this
  · have := cmp_le (v := v) hyx
    rwa [cmp_cmp (mem_srt.1 (hF hw)).1] at this

/-- the main estimate for lower shadows, from level `n` up to the middle -/
theorem lo_all (f : ℕ) (hf : 2 ≤ f) : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i : ℤ,
    (n : ℤ) ≤ i → 2 * i ≤ ((f + 3 : ℕ) : ℤ) * n → ∀ F ⊆ srt n (f + 3) i,
    p n (f + 3) (i - 1) / p n (f + 3) i * #F ≤ #(loS n (f + 3) i F) + C / n := by
  classical
  obtain ⟨C, hC, n1, H1⟩ := up_all f hf
  obtain ⟨C1, hC1, n2, H2⟩ := pr_gg f
  obtain ⟨B, hB, n3, H3⟩ := gg_bound f
  obtain ⟨c, hc, n4, H4⟩ := p_size f 1 one_pos
  refine ⟨2 * C, by positivity, max (max n1 n2) (max (max n3 n4)
    (max 2 (max ⌈2 * (C1 + B)⌉₊ ⌈8 * (C + 1) / c⌉₊))), ?_⟩
  intro n hn i hi1 hi2 F hF
  have m1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have m2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have m0 := le_trans (le_max_right _ _) hn
  have m3 : n3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) m0
  have m4 : n4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) m0
  have m0' := le_trans (le_max_right _ _) m0
  have m5 : 2 ≤ n := le_trans (le_max_left _ _) m0'
  have m6 : 2 * (C1 + B) ≤ n := Nat.ceil_le.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) m0')
  have m7 : 8 * (C + 1) / c ≤ n := Nat.ceil_le.1 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) m0')
  rw [div_le_iff₀ hc] at m7
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast m5
  have hfR : (2 : ℝ) ≤ f := by exact_mod_cast hf
  have hfn : 2 * (n : ℝ) ≤ f * n := mul_le_mul_of_nonneg_right hfR (by linarith)
  have hi1' : (n : ℝ) ≤ i := by exact_mod_cast hi1
  have hi2' : 2 * (i : ℝ) ≤ (f + 3) * n := by
    have : ((2 * i : ℤ) : ℝ) ≤ ((((f + 3 : ℕ) : ℤ) * n : ℤ) : ℝ) := by exact_mod_cast hi2
    push_cast at this; exact this
  -- the ratio
  have k1 : (1 / 2 : ℝ) * n ≤ ((i - 1 : ℤ) : ℝ) := by push_cast; linarith
  have k2 : ((i - 1 : ℤ) : ℝ) ≤ (f + 2) * n := by push_cast; linarith
  have k3 : (1 / 2 : ℝ) * n ≤ i := by linarith
  have k4 : (i : ℝ) ≤ (f + 2) * n := by linarith
  have hnp : (1 : ℝ) ≤ (n : ℝ) ^ (f + 1) := one_le_pow₀ (by linarith)
  have hbig : ∀ k : ℤ, (1 / 2 : ℝ) * n ≤ k → (k : ℝ) ≤ (f + 2) * n → 8 * (C + 1) ≤ p n (f + 3) k := by
    intro k h1 h2
    refine le_trans ?_ (H4 n m4 k h1 h2).1
    calc 8 * (C + 1) ≤ n * c := m7
      _ ≤ n * c * (n : ℝ) ^ (f + 1) := le_mul_of_one_le_right (by positivity) hnp
      _ = _ := by ring
  have hp1 := hbig (i - 1) k1 k2
  have hp2 := hbig i k3 k4
  set P1 := p n (f + 3) (i - 1) with hP1
  set P2 := p n (f + 3) i with hP2
  have hP1' : 0 < P1 := by linarith
  have hP2' : 0 < P2 := by linarith
  have hr : P1 / P2 ≤ 2 := by
    have a1 := (abs_le.1 (H2 n m2 (i - 1) k1 k2)).1
    have a2 := (abs_le.1 (H3 n m3 (i - 1) k1 k2)).1
    have e : i - 1 + 1 = i := by ring
    rw [e, ← hP1, ← hP2] at a1
    have a3 : C1 / (n : ℝ) ^ 2 ≤ C1 / n := by
      gcongr; nlinarith
    have a4 : -(B / n) ≤ gg n (f + 3) (i - 1) := by
      rw [neg_le_iff_add_nonneg, ← mul_nonneg_iff_of_pos_left (show (0 : ℝ) < n by linarith), mul_add]
      have : (n : ℝ) * (B / n) = B := by field_simp
      linarith
    have a5 : C1 / (n : ℝ) + B / n ≤ 1 / 2 := by
      rw [← add_div, div_le_iff₀ (by linarith)]; linarith
    have a6 : (1 : ℝ) / 2 ≤ P2 / P1 := by linarith
    rw [div_le_div_iff₀ (by norm_num) hP1'] at a6
    rw [div_le_iff₀ hP2']; linarith
  have hr0 : 0 ≤ P1 / P2 := by positivity
  have hcn : 0 ≤ C / (n : ℝ) := by positivity
  -- sets that are not almost everything
  have small : ∀ G ⊆ srt n (f + 3) i, (#G : ℝ) ≤ 7 / 8 * P2 →
      P1 / P2 * #G ≤ #(loS n (f + 3) i G) + C / n := by
    intro G hG hG2
    have a1 := H1 n m1 (((f + 3 : ℕ) : ℤ) * n - i) (by push_cast; linarith) (by push_cast; linarith)
      (G.image (cmp n)) (img_srt hG) (by rw [card_cmp hG, p_symm]; exact hG2)
    have e : ((f + 3 : ℕ) : ℤ) * n - i + 1 = ((f + 3 : ℕ) : ℤ) * n - (i - 1) := by ring
    rw [card_cmp hG, e, p_symm, p_symm] at a1
    have a2 : (#(upS n (f + 3) (((f + 3 : ℕ) : ℤ) * n - i) (G.image (cmp n))) : ℝ)
      ≤ #(loS n (f + 3) i G) := by exact_mod_cast card_loS hG
    linarith
  rcases le_or_gt (#F : ℝ) (7 / 8 * P2) with h | h
  · have := small F hF h
    have e : 2 * C / (n : ℝ) = C / n + C / n := by ring
    rw [e]; linarith
  -- almost everything: pass to a half, then to the complement
  obtain ⟨G, hGF, hGc⟩ := exists_subset_card_eq (s := F) (n := ⌈P2 / 2⌉₊) (by
    rw [Nat.ceil_le]; linarith)
  have g1 : P2 / 2 ≤ #G := by rw [hGc]; exact Nat.le_ceil _
  have g2 : (#G : ℝ) ≤ P2 / 2 + 1 := by rw [hGc]; exact (Nat.ceil_lt_add_one (by linarith)).le
  have g3 := small G (hGF.trans hF) (by linarith)
  set A := srt n (f + 3) (i - 1) \ loS n (f + 3) i F with hA
  have hsub : loS n (f + 3) i F ⊆ srt n (f + 3) (i - 1) := filter_subset _ _
  have cA : (#A : ℝ) = P1 - #(loS n (f + 3) i F) := by
    rw [hA, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]; rfl
  have g4 : (#(loS n (f + 3) i G) : ℝ) ≤ #(loS n (f + 3) i F) := by
    refine Nat.cast_le.2 (card_le_card fun y hy => ?_)
    obtain ⟨b1, x, hx, b2⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨b1, x, hGF hx, b2⟩
  have g5 : P1 / 2 ≤ P1 / P2 * #G := by
    calc P1 / 2 = P1 / P2 * (P2 / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left g1 hr0
  have hCn : C / (n : ℝ) ≤ C := div_le_self hC.le (by linarith)
  have a1 := H1 n m1 (i - 1) k1 k2 A sdiff_subset (by rw [cA]; linarith)
  have e : i - 1 + 1 = i := by ring
  rw [e, ← hP1, ← hP2] at a1
  have g6 : (#F : ℝ) + #(upS n (f + 3) (i - 1) A) ≤ P2 := by
    have hd : Disjoint F (upS n (f + 3) (i - 1) A) := by
      rw [disjoint_left]
      intro x hx hx2
      obtain ⟨-, y, hy, hyx⟩ := mem_filter.1 hx2
      obtain ⟨b1, b2⟩ := mem_sdiff.1 hy
      exact b2 (mem_filter.2 ⟨b1, x, hx, hyx⟩)
    have hU : upS n (f + 3) (i - 1) A ⊆ srt n (f + 3) i := by
      have : upS n (f + 3) (i - 1) A ⊆ srt n (f + 3) (i - 1 + 1) := filter_subset _ _
      rwa [e] at this
    have := card_le_card (union_subset hF hU)
    rw [card_union_of_disjoint hd] at this
    rw [hP2]; unfold p; exact_mod_cast this
  have g7 : P1 / P2 * #F ≤ P1 / P2 * (P2 - (P2 / P1 * #A - C / n)) :=
    mul_le_mul_of_nonneg_left (by linarith) hr0
  have g8 : P1 / P2 * (P2 - (P2 / P1 * #A - C / n)) = P1 - #A + P1 / P2 * (C / n) := by
    field_simp; ring
  have g9 : P1 / P2 * (C / n) ≤ 2 * (C / n) := mul_le_mul_of_nonneg_right hr hcn
  have e2 : 2 * C / (n : ℝ) = 2 * (C / n) := by ring
  rw [e2]; linarith

end StanleyLmn
