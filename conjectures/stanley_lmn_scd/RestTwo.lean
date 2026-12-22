import conjectures.stanley_lmn_scd.Rest

/-!
# The packed corner at all levels above a constant times its size
-/

namespace StanleyLmn

open Finset

variable {f : ℕ}

theorem corner_up {k a : ℕ} {A : Finset (Fin (f + 3) → ℕ)} (hA : A ⊆ srt (k + 1) (f + 3) k)
    (hAY : Disjoint A ((Tl f a).image (tl k))) :
    upS (k + 1) (f + 3) k A ∩ (Tl f a).image (tl (k + 1)) = ∅ := by
  classical
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_inter.1 hx
  obtain ⟨y, hy, rfl⟩ := mem_image.1 h2
  obtain ⟨-, z, hz, hzx⟩ := mem_filter.1 h1
  obtain ⟨hy1, hy2⟩ := mem_Tl.1 hy
  have hz1 := mem_srt.1 (hA hz)
  have hle : shr z ≤ y := by
    intro b
    have := hzx b.castSucc
    rwa [tl_cast] at this
  refine disjoint_left.1 hAY hz (mem_image.2 ⟨shr z, mem_Tl.2 ⟨fun b c hbc => hz1.2.2
    (Fin.castSucc_le_castSucc_iff.2 hbc), ?_⟩, tl_shr (hA hz)⟩)
  have h3 : ∑ b, shr z b ≤ ∑ b, y b := sum_le_sum fun b _ => hle b
  have h4 : shr z (sL f) ≤ y (sL f) := hle _
  omega

theorem corner_lo {k a : ℕ} {G : Finset (Fin (f + 3) → ℕ)} (hG : G ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ))
    (hGX : Disjoint G ((Tl f a).image (tl (k + 1)))) :
    #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G ∩ (Tl f a).image (tl k)) ≤ 2 * (a + 1) ^ (f + 1) := by
  classical
  refine le_trans ?_ (surf f a)
  refine le_trans (card_le_card ?_) (card_image_le (f := tl k))
  intro x hx
  obtain ⟨h1, h2⟩ := mem_inter.1 hx
  obtain ⟨y, hy, rfl⟩ := mem_image.1 h2
  obtain ⟨b, hb⟩ := mem_loS_ad hG h1
  refine mem_image.2 ⟨y, mem_filter.2 ⟨hy, ?_⟩, rfl⟩
  by_contra hcon
  push Not at hcon
  have hg := mem_srt.1 (hG hb)
  refine disjoint_left.1 hGX hb (mem_image.2 ⟨shr (ad (tl k y) b), mem_Tl.2 ⟨fun c d hcd => hg.2.2
    (Fin.castSucc_le_castSucc_iff.2 hcd), ?_⟩, tl_shr (hG hb)⟩)
  induction b using Fin.lastCases with
  | last =>
    have : shr (ad (tl k y) (Fin.last (f + 2))) = y := by
      funext c
      have h3 : ad (tl k y) (Fin.last (f + 2)) c.castSucc = tl k y c.castSucc :=
        ad_ne _ (Fin.castSucc_lt_last c).ne
      show ad (tl k y) (Fin.last (f + 2)) c.castSucc = y c
      rw [h3, tl_cast]
    rw [this]; omega
  | cast b =>
    rw [shr_ad, shr_tl, sum_ad]
    have : ad y b (sL f) ≤ y (sL f) + 1 := by
      by_cases h : sL f = b
      · rw [← h, ad_self]
      · rw [ad_ne _ h]; exact Nat.le_succ _
    omega

/-- **The resting corner.** -/
theorem rest_spt (f : ℕ) (hf : 2 ≤ f) : ∃ η : ℝ, 0 < η ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ a : ℕ,
    (a : ℝ) ≤ η * ((k + 1 : ℕ) : ℝ) → 4 * a ≤ k ∧
      SPt (k + 1) (f + 3) k ((Tl f a).image (tl (k + 1))) ((Tl f a).image (tl k))
        ((Tl f a).image (tl (k + 1))) ((Tl f a).image (tl k)) := by
  classical
  obtain ⟨C, hC, n1, H1⟩ := rest_def f hf
  obtain ⟨δ, hδ, M, n2, H2⟩ := sg2 f (4 * C) 1 (by positivity)
  obtain ⟨ω, hω, n3, H3⟩ := asm f hf δ hδ
  set η : ℝ := min (1 / 8) (ω / 4) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η, hη0, n1 + n2 + n3 + 12 + ⌈1 / η⌉₊ + ⌈C * ((f + 3) * M + 1)⌉₊ + ⌈4 * C⌉₊, fun k hk a ha => ?_⟩
  set v : ℝ := ((k + 1 : ℕ) : ℝ) with hv
  have hv0 : 0 < v := by rw [hv]; positivity
  have w1 : 1 / η ≤ v := (Nat.le_ceil _).trans (by rw [hv]; exact_mod_cast (by omega : ⌈1 / η⌉₊ ≤ k + 1))
  have w2 : C * ((f + 3) * M + 1) < v := (Nat.le_ceil _).trans_lt
    (by rw [hv]; exact_mod_cast (by omega : ⌈C * (((f : ℝ) + 3) * M + 1)⌉₊ < k + 1))
  have w3 : 4 * C ≤ v := (Nat.le_ceil _).trans (by rw [hv]; exact_mod_cast (by omega : ⌈4 * C⌉₊ ≤ k + 1))
  have w4 : 1 ≤ η * v := by have := (div_le_iff₀ hη0).1 w1; linarith
  have ha8 : 8 * a ≤ k + 1 := by
    have h1 : (a : ℝ) ≤ 1 / 8 * v := ha.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hv0.le)
    have h2 : 8 * (a : ℝ) ≤ v := by linarith
    rw [hv] at h2; exact_mod_cast h2
  refine ⟨by omega, ?_⟩
  set X := (Tl f a).image (tl (k + 1)) with hX
  set Y := (Tl f a).image (tl k) with hY
  have tsub : ∀ {j v : ℕ}, a ≤ j → j ≤ v → (Tl f a).image (tl j) ⊆ srt v (f + 3) (j : ℤ) := by
    intro j v hj hv z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨h1, h2⟩ := mem_Tl.1 hy
    exact tl_mem h1 (h2.trans hj) hv
  have sX : X ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) := tsub (by omega) le_rfl
  have sY : Y ⊆ srt (k + 1) (f + 3) k := tsub (by omega) (Nat.le_succ k)
  have hrest : ∀ y ∈ Y, ad y (rL f) ∈ X := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    rw [ad_tl (by have := (mem_Tl.1 hy).2; omega)]
    exact mem_image_of_mem _ hy
  have hgap : ∀ y ∈ Y, 2 * y (r1 f) + (k + 1) < 2 * y (rL f) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    have := (mem_Tl.1 hy).2
    rw [tl_r1, tl_last]; omega
  have good : ∀ A ⊆ srt (k + 1) (f + 3) k, #A < δ * v ^ (f + 2) → Good (k + 1) (f + 3) k X Y X Y A := by
    intro A hA hAδ hAY G hG hGX hGA
    have e0 : upS (k + 1) (f + 3) k A \ X = upS (k + 1) (f + 3) k A :=
      sdiff_eq_self_of_disjoint (disjoint_iff_inter_eq_empty.2 (corner_up hA hAY))
    unfold Ineq
    rw [e0] at hGA ⊢
    have h1 := H1 k (by omega) X Y hrest hgap G hG hGX
    have hp : #A ≤ #(upS (k + 1) (f + 3) k A) := peck (by nlinarith) hA
    have hGAr : (#G : ℝ) ≤ #(upS (k + 1) (f + 3) k A) := by exact_mod_cast hGA
    rw [← hv] at h1
    by_cases hM : M ≤ #A
    · obtain ⟨h2, h3⟩ := H2 k (by omega) A hA hM hAδ
      rw [← hv] at h2
      set n : ℝ := (#(upS (k + 1) (f + 3) k A) : ℝ) with hn
      have h4 : C / v ≤ 1 / 4 := by rw [div_le_iff₀ hv0]; linarith
      have h5 : C / v * #A ≤ (n - #A) / 4 := by
        have : 4 * C / v * #A = 4 * (C / v * #A) := by ring
        linarith
      have h6 : C / v * (#G + 1) ≤ C / v * (n + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h7 : C / v * (n - #A + 1) ≤ 1 / 4 * (n - #A + 1) :=
        mul_le_mul_of_nonneg_right h4 (by linarith)
      have h8 : C / v * (n + 1) = C / v * #A + C / v * (n - #A + 1) := by ring
      have h9 : (#A : ℝ) + #G ≤ n + #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y) := by linarith
      rw [hn] at h9; exact_mod_cast h9
    · have h2 : #G ≤ (f + 3) * M := hGA.trans ((card_upS_le hA).trans (Nat.mul_le_mul_left _ (not_le.1 hM).le))
      have h3 : (#G : ℝ) ≤ (f + 3) * M := by exact_mod_cast h2
      have h4 : C / v * (#G + 1) < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one hv0]
        have := mul_le_mul_of_nonneg_left (by linarith : (#G : ℝ) + 1 ≤ (f + 3) * M + 1) hC.le
        linarith
      have h5 : (#G : ℝ) < #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y) + 1 := by linarith
      have h6 : #G < #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y) + 1 := by exact_mod_cast h5
      omega
  refine H3 k (by omega) X Y X Y sX sX sY sY rfl rfl good good ?_ ?_
  · intro A hA hAY
    rw [corner_up hA hAY, card_empty, Nat.cast_zero]; positivity
  · intro G hG hGX
    have h1 : (#(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G ∩ Y) : ℝ) ≤ 2 * ((a : ℝ) + 1) ^ (f + 1) := by
      exact_mod_cast corner_lo hG hGX
    refine h1.trans ?_
    have h2 : (a : ℝ) + 1 ≤ 2 * η * v := by linarith
    have h3 : ((a : ℝ) + 1) ^ (f + 1) ≤ (2 * η * v) ^ (f + 1) := pow_le_pow_left₀ (by positivity) h2 _
    have h4 : 2 * η ≤ 1 := by have := min_le_left (1 / 8) (ω / 4); linarith
    have h5 : (2 * η) ^ (f + 1) ≤ 2 * η := by
      calc (2 * η) ^ (f + 1) = (2 * η) ^ f * (2 * η) := pow_succ _ _
        _ ≤ 1 * (2 * η) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) h4) (by positivity)
        _ = _ := one_mul _
    have h6 : 4 * η ≤ ω := by have := min_le_right (1 / 8) (ω / 4); linarith
    rw [mul_pow] at h3
    have h7 : (0 : ℝ) ≤ v ^ (f + 1) := by positivity
    have h8 := mul_le_mul_of_nonneg_right h5 h7
    have h9 := mul_le_mul_of_nonneg_right h6 h7
    linarith

/-- enumeration of the corner -/
noncomputable def en (f a : ℕ) : Fin #(Tl f a) → Fin (f + 2) → ℕ := fun o => ((Tl f a).equivFin.symm o).1

theorem en_inj (f a : ℕ) : Function.Injective (en f a) := fun _ _ h =>
  (Tl f a).equivFin.symm.injective (Subtype.ext h)

theorem en_mem (f a : ℕ) (o : Fin #(Tl f a)) : en f a o ∈ Tl f a := ((Tl f a).equivFin.symm o).2

theorem en_sur {f a : ℕ} {y : Fin (f + 2) → ℕ} (h : y ∈ Tl f a) : ∃ o, en f a o = y :=
  ⟨(Tl f a).equivFin ⟨y, h⟩, by simp [en]⟩

theorem en_img (f a : ℕ) : univ.image (en f a) = Tl f a := by
  ext y
  constructor
  · intro h
    obtain ⟨o, -, rfl⟩ := mem_image.1 h
    exact en_mem f a o
  · intro h
    obtain ⟨o, rfl⟩ := en_sur h
    exact mem_image_of_mem _ (mem_univ _)

/-- **States with the corner flexible**, from the level `a / η` on. -/
theorem corner_rest (f : ℕ) (hf : 2 ≤ f) : ∃ η : ℝ, 0 < η ∧ ∃ i₀ : ℕ, ∀ a : ℕ, ∀ i ≥ i₀,
    (a : ℝ) ≤ η * i → ∃ N, ∀ n ≥ N, Fc n i (en f a) (en f a)
      ((alternatingGroup (Fin #(Tl f a)) : Subgroup (Equiv.Perm (Fin #(Tl f a)))) : Set _) := by
  obtain ⟨η, hη, k0, H⟩ := rest_spt f hf
  refine ⟨η, hη, k0, fun a i hi ha => ?_⟩
  obtain ⟨I, hI⟩ := corner f hf (en f a) (en_inj f a) (fun o => (mem_Tl.1 (en_mem f a o)).1) (by
    intro o y hy hle
    obtain ⟨-, h2⟩ := mem_Tl.1 (en_mem f a o)
    refine en_sur (mem_Tl.2 ⟨hy, ?_⟩)
    have h3 : ∑ b, y b ≤ ∑ b, en f a o b := sum_le_sum fun b _ => hle b
    have h4 : y (sL f) ≤ en f a o (sL f) := hle _
    omega)
  obtain ⟨N, hN⟩ := hI (i + I) (by omega)
  refine ⟨N + i + I, fun n hn => ?_⟩
  have key : ∀ t, t ≤ I → Fc n (i + t) (en f a) (en f a)
      ((alternatingGroup (Fin #(Tl f a)) : Subgroup (Equiv.Perm (Fin #(Tl f a)))) : Set _) → Fc n i (en f a) (en f a)
      ((alternatingGroup (Fin #(Tl f a)) : Subgroup (Equiv.Perm (Fin #(Tl f a)))) : Set _) := by
    intro t
    induction t with
    | zero => intro _ h; exact h
    | succ t ih =>
      intro ht h
      refine ih (by omega) ?_
      have h' : Fc n (i + t + 1) (en f a) (en f a)
        ((alternatingGroup (Fin #(Tl f a)) : Subgroup (Equiv.Perm (Fin #(Tl f a)))) : Set _) := h
      clear h ih
      generalize hj : i + t = j at h' ⊢
      obtain ⟨hc, hc', hFl⟩ := h'
      have ha' : (a : ℝ) ≤ η * ((j + 1 : ℕ) : ℝ) := by
        refine ha.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
        exact_mod_cast (by omega : i ≤ j + 1)
      obtain ⟨h4, hSP⟩ := H j (by omega) a ha'
      have md : ∀ o, tl j (en f a o) ∈ srt n (f + 3) (j : ℤ) := fun o => by
        obtain ⟨h1, h2⟩ := mem_Tl.1 (en_mem f a o)
        exact tl_mem h1 (by omega) (by omega)
      have ij : Function.Injective (fun o => (⟨tl j (en f a o), md o⟩ : Sl n (f + 3) j)) :=
        fun o o' hh => en_inj f a (tl_inj (congrArg Subtype.val hh))
      have key := fl_step (G := {1}) (by nlinarith) ⟨1, Subgroup.one_mem _⟩ hFl ij ij (by
        intro γ hγ o
        rw [Set.mem_singleton_iff.1 hγ]
        exact tl_le le_rfl (Nat.le_succ _)) (fun o => tl_le le_rfl (Nat.le_succ _)) (by
        rw [pos_tl, pos_tl, en_img]
        exact spt_congr le_rfl (by omega) hSP)
      rw [set_one] at key
      exact ⟨md, md, key⟩
  exact key I le_rfl (hN n (by omega))

end StanleyLmn
