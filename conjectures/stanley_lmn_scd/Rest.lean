import conjectures.stanley_lmn_scd.Corner

/-!
# The packed corner rests: the step property, uniformly in the size of the corner
-/

namespace StanleyLmn

open Finset

variable {f : ℕ}

/-- a cheap layer of the last gap -/
theorem layer {N : ℕ} (hN : 0 < N) (G : Finset (Fin (f + 3) → ℕ)) :
    ∃ s < N, N * #(G.filter fun g => gp g / 3 = s) ≤ #G := by
  by_contra h
  push Not at h
  have h1 : ∑ s ∈ range N, #(G.filter fun g => gp g / 3 = s) ≤ #G := by
    rw [← card_biUnion]
    · refine card_le_card fun g hg => ?_
      obtain ⟨s, -, hs⟩ := mem_biUnion.1 hg
      exact (mem_filter.1 hs).1
    · intro s _ t _ hst
      rw [Function.onFun, disjoint_left]
      intro g h1 h2
      exact hst ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  have h2 : ∑ s ∈ range N, #G < ∑ s ∈ range N, N * #(G.filter fun g => gp g / 3 = s) :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.2 hN⟩ fun s hs => h s (mem_range.1 hs)
  rw [← mul_sum, sum_const, card_range, smul_eq_mul] at h2
  exact absurd (Nat.mul_le_mul_left N h1) (not_le.2 h2)

/-- cutting at the layer `s` -/
theorem cut {k s : ℕ} {G : Finset (Fin (f + 3) → ℕ)} (hG : G ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ))
    (Y : Finset (Fin (f + 3) → ℕ)) (hgap : ∀ y ∈ Y, y (r1 f) + 3 * s < y (rL f)) :
    #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) (G.filter fun g => gp g < 3 * s)) +
      #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) (G.filter fun g => 3 * s + 3 ≤ gp g) \ Y)
        ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y) := by
  classical
  have hmon : ∀ g ∈ G, g (r1 f) ≤ g (rL f) := fun g hg => (mem_srt.1 (hG hg)).2.2 (Fin.le_last _)
  have h12 := r1_ne (f := f)
  have sub1 : G.filter (fun g => gp g < 3 * s) ⊆ G := filter_subset _ _
  have sub2 : G.filter (fun g => 3 * s + 3 ≤ gp g) ⊆ G := filter_subset _ _
  have l1 : ∀ y ∈ loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) (G.filter fun g => gp g < 3 * s),
      y (rL f) ≤ y (r1 f) + 3 * s := by
    intro y hy
    obtain ⟨a, ha⟩ := mem_loS_ad (sub1.trans hG) hy
    obtain ⟨h1, h2⟩ := mem_filter.1 ha
    have h3 := hmon _ h1
    unfold gp at h2
    by_cases e1 : rL f = a
    · subst e1; rw [ad_self, ad_ne _ h12] at h2; omega
    · by_cases e2 : r1 f = a
      · subst e2; rw [ad_self, ad_ne _ h12.symm] at h2 h3; omega
      · rw [ad_ne _ e1, ad_ne _ e2] at h2; omega
  have l2 : ∀ y ∈ loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) (G.filter fun g => 3 * s + 3 ≤ gp g),
      y (r1 f) + 3 * s + 2 ≤ y (rL f) := by
    intro y hy
    obtain ⟨a, ha⟩ := mem_loS_ad (sub2.trans hG) hy
    obtain ⟨h1, h2⟩ := mem_filter.1 ha
    have h3 := hmon _ h1
    unfold gp at h2
    by_cases e1 : rL f = a
    · subst e1; rw [ad_self, ad_ne _ h12] at h2; omega
    · by_cases e2 : r1 f = a
      · subst e2; rw [ad_self, ad_ne _ h12.symm] at h2 h3; omega
      · rw [ad_ne _ e1, ad_ne _ e2] at h2; omega
  have mono : ∀ G' ⊆ G, loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G' ⊆ loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G := by
    intro G' hG' y hy
    obtain ⟨h3, x, hx, hyx⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h3, x, hG' hx, hyx⟩
  rw [← card_union_of_disjoint]
  · refine card_le_card (union_subset ?_ (sdiff_subset_sdiff (mono _ sub2) subset_rfl))
    intro y hy
    refine mem_sdiff.2 ⟨mono _ sub1 hy, fun hyY => ?_⟩
    have h1 := l1 y hy
    have h2 := hgap y hyY
    omega
  · rw [disjoint_left]
    intro y hy1 hy2
    have h1 := l1 y hy1
    have h2 := l2 y (mem_sdiff.1 hy2).1
    omega

/-- all lower shadows, one side resting far from the last row -/
theorem rest_def (f : ℕ) (hf : 2 ≤ f) : ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ X Y : Finset (Fin (f + 3) → ℕ), (∀ y ∈ Y, ad y (rL f) ∈ X) →
    (∀ y ∈ Y, 2 * y (r1 f) + (k + 1) < 2 * y (rL f)) →
    ∀ G ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ), Disjoint G X →
      (#G : ℝ) ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y) + C / ((k + 1 : ℕ) : ℝ) * (#G + 1) := by
  obtain ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n0, H⟩ := low_size f hf
  refine ⟨CB + C + 12, by positivity, n0 + 12, fun k hk X Y hrest hgap G hG hGX => ?_⟩
  have hs := H k (by omega)
  set v : ℝ := ((k + 1 : ℕ) : ℝ) with hv
  have hv0 : 0 < v := by rw [hv]; positivity
  obtain ⟨s, hsN, hs2⟩ := layer (f := f) (N := (k + 1) / 6) (by omega) G
  have hNv : v ≤ 12 * (((k + 1) / 6 : ℕ) : ℝ) := by
    rw [hv]; exact_mod_cast (by omega : k + 1 ≤ 12 * ((k + 1) / 6))
  set G1 := G.filter fun g => gp g < 3 * s with hG1
  set G2 := G.filter fun g => 3 * s + 3 ≤ gp g with hG2
  set G0 := G.filter fun g => gp g / 3 = s with hG0
  have hcut := cut hG Y (s := s) fun y hy => by have := hgap y hy; omega
  have hcard : #G ≤ #G1 + #G2 + #G0 := by
    have : G ⊆ (G1 ∪ G2) ∪ G0 := by
      intro g hg
      by_cases h1 : gp g < 3 * s
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hg, h1⟩))
      · by_cases h2 : 3 * s + 3 ≤ gp g
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hg, h2⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨hg, by omega⟩)
    exact (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have e2 : #G2 ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G2 \ Y) := by
    have hsub : G2 ⊆ G := filter_subset _ _
    have hreml : ∀ g ∈ G2, rem g (rL f) := fun g hg =>
      remL (mem_srt.1 (hG (hsub hg))).2.2 (by have := (mem_filter.1 hg).2; unfold gp at this; omega)
    have hT : Set.InjOn (fun g : Fin (f + 3) → ℕ => dn g (rL f)) G2 := by
      intro a ha b hb h
      have := congrArg (fun c => ad c (rL f)) h
      simpa [ad_dn (hreml a ha).1, ad_dn (hreml b hb).1] using this
    rw [← card_image_of_injOn hT]
    refine card_le_card fun b hb => ?_
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hb
    refine mem_sdiff.2 ⟨dn_mem_loS (hsub.trans hG) hg (hreml g hg), fun h => ?_⟩
    have := hrest _ h
    rw [ad_dn (hreml g hg).1] at this
    exact disjoint_left.1 hGX (hsub hg) this
  have e1 := hs.dn G1 ((filter_subset _ _).trans hG)
  have hbh := hs.bh
  have c1 : (#G1 : ℝ) ≤ #G := by exact_mod_cast card_le_card (filter_subset _ _)
  have h0 : (0 : ℝ) ≤ #G1 := Nat.cast_nonneg _
  have b1 : (1 - rr (k + 1) (f + 3) k) * #G1 ≤ CB / v * #G := by
    calc _ ≤ CB / v * #G1 := mul_le_mul_of_nonneg_right hbh h0
      _ ≤ _ := mul_le_mul_of_nonneg_left c1 (by positivity)
  have b2 : (#G0 : ℝ) ≤ 12 / v * #G := by
    have h1 : (((k + 1) / 6 : ℕ) : ℝ) * #G0 ≤ #G := by exact_mod_cast hs2
    have h2 : v * #G0 ≤ 12 * #G := by
      calc v * #G0 ≤ 12 * (((k + 1) / 6 : ℕ) : ℝ) * #G0 := mul_le_mul_of_nonneg_right hNv (Nat.cast_nonneg _)
        _ = 12 * ((((k + 1) / 6 : ℕ) : ℝ) * #G0) := by ring
        _ ≤ _ := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hv0]; linarith
  have r1 : (#G : ℝ) ≤ #G1 + #G2 + #G0 := by exact_mod_cast hcard
  have r2 : (#G2 : ℝ) ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G2 \ Y) := by exact_mod_cast e2
  have r3 : (#(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G1) : ℝ) +
      #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G2 \ Y) ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y) := by
    exact_mod_cast hcut
  have r4 : (CB + C + 12) / v * (#G + 1) = CB / v * #G + C / v + 12 / v * #G + (C / v * #G + CB / v + 12 / v) := by
    ring
  have r5 : 0 ≤ C / v * #G + CB / v + 12 / v := by positivity
  rw [r4]
  linarith

/-- the corner in short coordinates -/
noncomputable def Tl (f a : ℕ) : Finset (Fin (f + 2) → ℕ) := by
  classical exact (srt a (f + 3) (a : ℤ)).image shr

theorem mem_Tl {a : ℕ} {y : Fin (f + 2) → ℕ} : y ∈ Tl f a ↔ Monotone y ∧ (∑ b, y b) + y (sL f) ≤ a := by
  classical
  unfold Tl
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := mem_image.1 h
    have h1 := shr_sum hz
    have h2 : z (sL f).castSucc ≤ z (rL f) := (mem_srt.1 hz).2.2 (Fin.le_last _)
    refine ⟨fun b c hbc => (mem_srt.1 hz).2.2 (Fin.castSucc_le_castSucc_iff.2 hbc), ?_⟩
    have h3 : shr z (sL f) = z (sL f).castSucc := rfl
    omega
  · rintro ⟨h1, h2⟩
    exact mem_image.2 ⟨tl a y, tl_mem h1 h2 le_rfl, shr_tl a y⟩

theorem card_Tl (f a : ℕ) : (#(Tl f a) : ℝ) = p a (f + 3) a := by
  classical
  unfold Tl p
  rw [card_image_of_injOn]
  intro z hz z' hz' h
  rw [← tl_shr hz, ← tl_shr hz', h]

/-- the surface of the corner -/
theorem surf (f a : ℕ) : #((Tl f a).filter fun y => a ≤ (∑ b, y b) + y (sL f) + 1) ≤ 2 * (a + 1) ^ (f + 1) := by
  classical
  have key : #((Tl f a).filter fun y => a ≤ (∑ b, y b) + y (sL f) + 1) ≤
      #((Fintype.piFinset fun _ : Fin (f + 1) => range (a + 1)) ×ˢ range 2) := by
    refine card_le_card_of_injOn
      (fun y => (fun b : Fin (f + 1) => y b.castSucc, (∑ b, y b) + y (sL f) + 1 - a)) ?_ ?_
    · intro y hy
      obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨-, h3⟩ := mem_Tl.1 h1
      refine mem_product.2 ⟨Fintype.mem_piFinset.2 fun b => ?_, mem_range.2 (by simp only; omega)⟩
      have : y b.castSucc ≤ ∑ b, y b := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
      have h4 : y b.castSucc < a + 1 := by omega
      exact mem_range.2 h4
    · intro y hy z hz h
      obtain ⟨-, h2⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨-, h2'⟩ := mem_filter.1 (mem_coe.1 hz)
      have e1 := (Prod.ext_iff.1 h).1
      have e2 := (Prod.ext_iff.1 h).2
      simp only at e1 e2
      have e3 : ∀ b : Fin (f + 1), y b.castSucc = z b.castSucc := fun b => congrFun e1 b
      have e5 : ∑ b, y b = (∑ b : Fin (f + 1), y b.castSucc) + y (sL f) := Fin.sum_univ_castSucc _
      have e6 : ∑ b, z b = (∑ b : Fin (f + 1), z b.castSucc) + z (sL f) := Fin.sum_univ_castSucc _
      have e7 : ∑ b : Fin (f + 1), y b.castSucc = ∑ b : Fin (f + 1), z b.castSucc := sum_congr rfl fun b _ => e3 b
      have e4 : y (sL f) = z (sL f) := by omega
      funext b
      refine Fin.lastCases e4 (fun b => e3 b) b
  refine key.trans (le_of_eq ?_)
  rw [card_product, Fintype.card_piFinset, prod_const, card_range, card_range, card_univ, Fintype.card_fin]
  ring

end StanleyLmn
