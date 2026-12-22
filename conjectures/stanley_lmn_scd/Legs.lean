import conjectures.stanley_lmn_scd.Leg

/-!
# The step property for a bounded number of tokens, one of them active
-/

namespace StanleyLmn

open Finset

theorem card_upS_le {v q k : ℕ} {A : Finset (Fin q → ℕ)} (hA : A ⊆ srt v q k) :
    #(upS v q k A) ≤ q * #A := by
  classical
  have h1 : upS v q k A ⊆ (univ ×ˢ A).image fun c : Fin q × (Fin q → ℕ) => ad c.2 c.1 := by
    intro x hx
    obtain ⟨h1, h2, a, ha, hy⟩ := (mem_upS hA).1 hx
    exact mem_image.2 ⟨(a, dn x a), mem_product.2 ⟨mem_univ _, hy⟩, ad_dn ha.1⟩
  have h2 := (card_le_card h1).trans card_image_le
  rwa [card_product, card_univ, Fintype.card_fin] at h2

variable {f : ℕ}

/-- `X → Y` is a harmless step: all tokens rest, or all but one. -/
def Leg0 (f M k : ℕ) (X Y : Finset (Fin (f + 3) → ℕ)) : Prop :=
  X ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) ∧ Y ⊆ srt (k + 1) (f + 3) k ∧
  (∀ y' ∈ Y, y' (r1 f) + (3 * M + 1) ≤ y' (rL f)) ∧
  (((∀ x' ∈ X, dn x' (rL f) ∈ Y) ∧ ∀ y' ∈ Y, ad y' (rL f) ∈ X) ∨
   ∃ x y : Fin (f + 3) → ℕ, (∀ x' ∈ X, x' ≠ x → dn x' (rL f) ∈ Y) ∧ (∀ y' ∈ Y, y' ≠ y → ad y' (rL f) ∈ X) ∧
    x (r1 f) + (2 * M + 3) ≤ x (rL f) ∧ (∀ t, 1 ≤ t → t ≤ M + 1 → upl x (r1 f) t ∉ X) ∧
    (∀ b < r2 f, y b + (M + 2) ≤ y (r2 f)) ∧ M + 2 ≤ y (r2 f) ∧
    ∀ t, 1 ≤ t → t ≤ M + 1 → dol y (r2 f) t ∉ Y)

theorem leg0_up {M k : ℕ} {X Y A : Finset (Fin (f + 3) → ℕ)} (h : Leg0 f M k X Y)
    (hA : A ⊆ srt (k + 1) (f + 3) k) (hAY : Disjoint A Y) (hM : #A ≤ M) :
    #A ≤ #(upS (k + 1) (f + 3) k A \ X) := by
  obtain ⟨-, -, -, ⟨h1, -⟩ | ⟨x, y, h1, -, h2, h3, -⟩⟩ := h
  · exact rest_up hA hAY h1
  · exact leg_up hA hAY hM h1 h2 h3

theorem leg0_dn {M k : ℕ} {X Y G : Finset (Fin (f + 3) → ℕ)} (h : Leg0 f M k X Y)
    (hG : G ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) (hGX : Disjoint G X) (hM : #G ≤ M)
    (hsm : ∀ G' ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ), #G' ≤ M →
      #G' ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G')) :
    #G ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y) := by
  obtain ⟨-, -, h0, ⟨-, h1⟩ | ⟨x, y, -, h1, -, -, h2, h3, h4⟩⟩ := h
  · exact rest_dn hG hGX hM hsm h1 h0
  · exact leg_dn hG hGX hM hsm h1 h0 h2 h3 h4

/-- sets of bounded size have no smaller lower shadow, at high levels -/
theorem lo_small (f : ℕ) (hf : 2 ≤ f) (M : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ G ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ), #G ≤ M →
      #G ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G) := by
  obtain ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n0, H⟩ := low_size f hf
  refine ⟨n0 + (⌈CB * M + C⌉₊ + 1), fun k hk G hG hM => ?_⟩
  have hs := H k (by omega)
  have h1 := hs.dn G hG
  have h2 := hs.bh
  have w : CB * M + C < ((k + 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans_lt
    (by exact_mod_cast (by omega : ⌈CB * M + C⌉₊ < k + 1))
  set v : ℝ := ((k + 1 : ℕ) : ℝ) with hv
  have hv0 : 0 < v := by rw [hv]; positivity
  have h3 : (1 - rr (k + 1) (f + 3) k) * #G ≤ CB / v * M := by
    have hMR : (#G : ℝ) ≤ M := by exact_mod_cast hM
    calc _ ≤ CB / v * #G := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hMR (by positivity)
  have h4 : CB / v * M + C / v < 1 := by
    rw [div_mul_eq_mul_div, ← add_div, div_lt_one hv0]; exact w
  have h5 : (#G : ℝ) < #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G) + 1 := by linarith
  have h6 : #G < #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G) + 1 := by exact_mod_cast h5
  omega

/-- **Harmless steps of a bounded number of tokens.** -/
theorem legs (f : ℕ) (hf : 2 ≤ f) (q : ℕ) : ∃ M : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ X Y X' Y' : Finset (Fin (f + 3) → ℕ), Leg0 f M k X Y → Leg0 f M k X' Y' →
    #X = q → #X' = q → #Y = q → #Y' = q → SPt (k + 1) (f + 3) k X Y X' Y' := by
  obtain ⟨M, k1, H⟩ := bdd f hf q
  obtain ⟨k2, H2⟩ := lo_small f hf ((f + 3) * M)
  have hMM : M ≤ (f + 3) * M := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨(f + 3) * M, max k1 k2, fun k hk X Y X' Y' h h' cX cX' cY cY' => ?_⟩
  have m1 : k1 ≤ k := le_trans (le_max_left _ _) hk
  have m2 : k2 ≤ k := le_trans (le_max_right _ _) hk
  have key : ∀ X Y X' Y' : Finset (Fin (f + 3) → ℕ), Leg0 f ((f + 3) * M) k X Y →
      Leg0 f ((f + 3) * M) k X' Y' → ∀ A ⊆ srt (k + 1) (f + 3) k, #A ≤ M →
      Good (k + 1) (f + 3) k X Y X' Y' A := by
    intro X Y X' Y' h h' A hA hM hAY G hG hGX hGA
    have h1 := leg0_up h hA hAY (hM.trans hMM)
    have h2 : #G ≤ (f + 3) * M := by
      calc #G ≤ #(upS (k + 1) (f + 3) k A \ X) := hGA
        _ ≤ #(upS (k + 1) (f + 3) k A) := card_le_card sdiff_subset
        _ ≤ (f + 3) * #A := card_upS_le hA
        _ ≤ _ := Nat.mul_le_mul_left _ hM
    have h3 := leg0_dn h' hG hGX h2 (H2 k m2)
    unfold Ineq; omega
  exact H k m1 X Y X' Y' h.1 h'.1 h.2.1 h'.2.1 cX cX' cY cY' (key X Y X' Y' h h') (key X' Y' X Y h' h)

end StanleyLmn
