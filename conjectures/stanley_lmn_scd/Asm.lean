import conjectures.stanley_lmn_scd.LowSize

/-!
# The step property for levels with prescribed tokens, from the case of small sets
-/

namespace StanleyLmn

open Finset

/-- the inequality for one set `A` below and one set `G` above -/
def Ineq (v q k : ℕ) (X Y' A G : Finset (Fin q → ℕ)) : Prop :=
  #A + #G ≤ #(upS v q k A \ X) + #(loS v q ((k + 1 : ℕ) : ℤ) G \ Y')

/-- `A` is fine, for all `G` -/
def Good (v q k : ℕ) (X Y X' Y' A : Finset (Fin q → ℕ)) : Prop :=
  Disjoint A Y → ∀ G ⊆ srt v q ((k + 1 : ℕ) : ℤ), Disjoint G X' → #G ≤ #(upS v q k A \ X) →
    Ineq v q k X Y' A G

/-- step property with tokens `X → Y` below and `X' → Y'` above -/
def SPt (v q k : ℕ) (X Y X' Y' : Finset (Fin q → ℕ)) : Prop :=
  ∀ A ⊆ srt v q k, Good v q k X Y X' Y' A

theorem up_disj {v q k : ℕ} {A G : Finset (Fin q → ℕ)} (hA : A ⊆ srt v q k)
    (h : Disjoint A (loS v q ((k + 1 : ℕ) : ℤ) G)) : Disjoint (upS v q k A) G := by
  rw [disjoint_left] at h ⊢
  intro x hx hxG
  obtain ⟨-, y, hy, hyx⟩ := mem_filter.1 hx
  refine h hy (mem_filter.2 ⟨?_, x, hxG, hyx⟩)
  have e : (((k + 1 : ℕ) : ℤ) - 1) = k := by push_cast; ring
  rw [e]; exact hA hy

theorem lo_disj {v q k : ℕ} {A G : Finset (Fin q → ℕ)} (hG : G ⊆ srt v q ((k + 1 : ℕ) : ℤ))
    (h : Disjoint (upS v q k A) G) : Disjoint (loS v q ((k + 1 : ℕ) : ℤ) G) A := by
  rw [disjoint_left] at h ⊢
  intro y hy hyA
  obtain ⟨-, x, hx, hyx⟩ := mem_filter.1 hy
  exact h (mem_filter.2 ⟨hG hx, y, hyA, hyx⟩) hx

theorem loS_sub {v q k : ℕ} (G : Finset (Fin q → ℕ)) : loS v q ((k + 1 : ℕ) : ℤ) G ⊆ srt v q k := by
  have e : (((k + 1 : ℕ) : ℤ) - 1) = k := by push_cast; ring
  intro y hy
  have := (mem_filter.1 hy).1
  rwa [e] at this

theorem upS_sub {v q k : ℕ} (A : Finset (Fin q → ℕ)) : upS v q k A ⊆ srt v q ((k + 1 : ℕ) : ℤ) :=
  filter_subset _ _

/-- Duality: it is enough that the complement of the lower shadow of `G` is fine. -/
theorem dual {v q k : ℕ} {X Y X' Y' A G : Finset (Fin q → ℕ)}
    (hX : X ⊆ srt v q ((k + 1 : ℕ) : ℤ)) (hX' : X' ⊆ srt v q ((k + 1 : ℕ) : ℤ))
    (hY : Y ⊆ srt v q k) (hY' : Y' ⊆ srt v q k) (hXX : #X = #X') (hYY : #Y = #Y')
    (hA : A ⊆ srt v q k) (hAY : Disjoint A Y)
    (hG : G ⊆ srt v q ((k + 1 : ℕ) : ℤ)) (hGX : Disjoint G X')
    (hGA : #G ≤ #(upS v q k A \ X))
    (h : Good v q k X' Y' X Y ((srt v q k \ Y') \ loS v q ((k + 1 : ℕ) : ℤ) G)) :
    Ineq v q k X Y' A G := by
  set K : ℤ := ((k + 1 : ℕ) : ℤ) with hK
  set A2 := (srt v q k \ Y') \ loS v q K G with hA2
  set U2 := (srt v q K \ X) \ upS v q k A with hU2
  have hA2s : A2 ⊆ srt v q k := sdiff_subset.trans sdiff_subset
  have hU2s : U2 ⊆ srt v q K := sdiff_subset.trans sdiff_subset
  have hA2Y : Disjoint A2 Y' := by
    rw [disjoint_left]; intro y hy hy'
    exact (mem_sdiff.1 (mem_sdiff.1 hy).1).2 hy'
  -- sizes
  have c1 : #A2 + #(loS v q K G \ Y') = #(srt v q k) - #Y' := by
    rw [← card_sdiff_of_subset hY']
    have : loS v q K G \ Y' = (srt v q k \ Y') ∩ loS v q K G := by
      ext y; simp only [mem_sdiff, mem_inter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨loS_sub G h1, h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    rw [this, hA2, card_sdiff_add_card_inter]
  have c2 : #U2 + #(upS v q k A \ X) = #(srt v q K) - #X := by
    rw [← card_sdiff_of_subset hX]
    have : upS v q k A \ X = (srt v q K \ X) ∩ upS v q k A := by
      ext y; simp only [mem_sdiff, mem_inter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨upS_sub A h1, h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    rw [this, hU2, card_sdiff_add_card_inter]
  have hA2G : Disjoint (upS v q k A2) G := up_disj hA2s (by
    rw [disjoint_left]; intro y hy; exact (mem_sdiff.1 hy).2)
  have c3 : #(upS v q k A2 \ X') + #G ≤ #(srt v q K) - #X' := by
    rw [← card_sdiff_of_subset hX', ← card_union_of_disjoint (disjoint_of_subset_left sdiff_subset hA2G)]
    refine card_le_card (union_subset (sdiff_subset_sdiff (upS_sub _) subset_rfl) ?_)
    intro x hx; exact mem_sdiff.2 ⟨hG hx, disjoint_left.1 hGX hx⟩
  have hU2A : Disjoint (loS v q K U2) A := lo_disj hU2s (by
    rw [disjoint_right]; intro y hy; exact (mem_sdiff.1 hy).2)
  have c4 : #(loS v q K U2 \ Y) + #A ≤ #(srt v q k) - #Y := by
    rw [← card_sdiff_of_subset hY, ← card_union_of_disjoint (disjoint_of_subset_left sdiff_subset hU2A)]
    refine card_le_card (union_subset (sdiff_subset_sdiff (loS_sub _) subset_rfl) ?_)
    intro x hx; exact mem_sdiff.2 ⟨hA hx, disjoint_left.1 hAY hx⟩
  have hU2X : Disjoint U2 X := by
    rw [disjoint_left]; intro y hy; exact (mem_sdiff.1 (mem_sdiff.1 hy).1).2
  have d1 := card_le_card hY
  have d2 := card_le_card hX
  show #A + #G ≤ #(upS v q k A \ X) + #(loS v q K G \ Y')
  rcases le_total #U2 #(upS v q k A2 \ X') with hc | hc
  · have : #A2 + #U2 ≤ #(upS v q k A2 \ X') + #(loS v q K U2 \ Y) := h hA2Y U2 hU2s hU2X hc
    omega
  · obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq hc
    have h1 : #A2 + #U ≤ #(upS v q k A2 \ X') + #(loS v q K U \ Y) :=
      h hA2Y U (hU.trans hU2s) (disjoint_of_subset_left hU hU2X) hUc.le
    have h2 : #(loS v q K U \ Y) ≤ #(loS v q K U2 \ Y) := by
      apply card_le_card
      refine sdiff_subset_sdiff ?_ subset_rfl
      intro y hy
      obtain ⟨h3, x, hx, hyx⟩ := mem_filter.1 hy
      exact mem_filter.2 ⟨h3, x, hU hx, hyx⟩
    omega

theorem card_sdiff_ge {α : Type*} [DecidableEq α] (S T : Finset α) (l : ℝ) (h : (#(S ∩ T) : ℝ) ≤ l) :
    (#S : ℝ) ≤ #(S \ T) + l := by
  have := card_sdiff_add_card_inter S T
  have h2 : (#(S \ T) : ℝ) + #(S ∩ T) = #S := by exact_mod_cast this
  linarith

/-- numbers, `A` of middle size -/
theorem asm_mid {a g n nx l ly r c C v V : ℝ} (hv1 : 1 ≤ v) (hV1 : 1 ≤ V) (hc : 0 < c)
    (r0 : 1 / 2 ≤ r) (w1 : 4 * C / c ≤ v) (h1 : 1 / r * a + c * V ≤ n) (hdn : r * g ≤ l + C / v)
    (hGr : (1 - r) * g ≤ (1 - r) * n) (o1 : n ≤ nx + c / 8 * V) (o2 : l ≤ ly + c / 8 * V) :
    a + g ≤ nx + ly := by
  have hv0 : 0 < v := by linarith
  have h2 : a + r * (c * V) ≤ r * n := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ r)
    have e : r * (1 / r * a + c * V) = a + r * (c * V) := by
      have : r ≠ 0 := by linarith
      field_simp
    rwa [e] at this
  have h3 : 1 / 2 * (c * V) ≤ r * (c * V) := mul_le_mul_of_nonneg_right r0 (by positivity)
  have h4 : C / v ≤ c / 4 * V := by
    rw [div_le_iff₀ hv0]
    have h5 : 4 * C ≤ v * c := (div_le_iff₀ hc).1 w1
    have h6 : c / 4 * V * v ≥ c / 4 * 1 * v := by
      apply mul_le_mul_of_nonneg_right _ hv0.le
      exact mul_le_mul_of_nonneg_left hV1 (by positivity)
    linarith
  linarith

/-- numbers, `A` almost everything -/
theorem asm_big {a a2 g n nx l ly r cb CB CP C v V δ η P0 P1 : ℝ} (hv1 : 1 ≤ v) (hV1 : 1 ≤ V)
    (hcb : 0 < cb) (hCB : 0 < CB) (hCP : 0 < CP) (hδ : 0 < δ) (p0 : 0 < P0) (hη : η ≤ δ / (4 * CP))
    (hmono : P0 ≤ P1) (hhi : P1 ≤ CP * (V * v)) (hr1 : r ≤ 1) (rmul : r * P1 = P0)
    (hbl : cb / v ≤ 1 - r) (hbh : 1 - r ≤ CB / v) (w2 : 8 * C / (cb * δ) ≤ v) (w3 : 4 * (CP * CB) / δ ≤ v)
    (hup : a ≤ r * n + C / v) (hdn : r * g ≤ l + C / v) (hbig : (1 - η) * P0 ≤ a) (h2 : a ≤ n)
    (hsA2 : δ * (V * v) ≤ a2) (h1 : a2 + g ≤ P1)
    (o1 : n ≤ nx + cb * δ / 16 * V) (o2 : l ≤ ly + cb * δ / 16 * V) : a + g ≤ nx + ly := by
  have hv0 : 0 < v := by linarith
  have p1 : 0 < P1 := by linarith
  have h3 : P1 - P0 ≤ CB * CP * V := by
    have h4 : P1 - P0 = (1 - r) * P1 := by rw [sub_mul, rmul]; ring
    have h5 : (1 - r) * P1 ≤ CB / v * P1 := mul_le_mul_of_nonneg_right hbh p1.le
    have h6 : CB / v * P1 ≤ CB / v * (CP * (V * v)) := mul_le_mul_of_nonneg_left hhi (by positivity)
    have h7 : CB / v * (CP * (V * v)) = CB * CP * V := by field_simp
    linarith
  have h4 : CB * CP * V ≤ δ / 4 * (V * v) := by
    have h5 : 4 * (CP * CB) ≤ v * δ := (div_le_iff₀ hδ).1 w3
    have h6 : 4 * (CP * CB) * V ≤ v * δ * V := mul_le_mul_of_nonneg_right h5 (by linarith)
    linarith
  have h5 : η * P0 ≤ δ / 4 * (V * v) := by
    have h6 : η * P0 ≤ δ / (4 * CP) * P0 := mul_le_mul_of_nonneg_right hη p0.le
    have h7 : δ / (4 * CP) * P0 ≤ δ / (4 * CP) * (CP * (V * v)) :=
      mul_le_mul_of_nonneg_left (hmono.trans hhi) (by positivity)
    have h8 : δ / (4 * CP) * (CP * (V * v)) = δ / 4 * (V * v) := by field_simp
    linarith
  have h6 : δ / 2 * (V * v) ≤ n - g := by
    have : (1 - η) * P0 = P0 - η * P0 := by ring
    have e : δ * (V * v) = 2 * (δ / 4 * (V * v)) + δ / 2 * (V * v) := by ring
    linarith
  have h7 : cb * δ / 2 * V ≤ (1 - r) * (n - g) := by
    have h8 : cb / v * (δ / 2 * (V * v)) ≤ (1 - r) * (n - g) :=
      mul_le_mul hbl h6 (by positivity) (by linarith)
    have h9 : cb / v * (δ / 2 * (V * v)) = cb * δ / 2 * V := by field_simp
    linarith
  have h8 : C / v ≤ cb * δ / 8 * V := by
    rw [div_le_iff₀ hv0]
    have h5 : 8 * C ≤ v * (cb * δ) := (div_le_iff₀ (by positivity)).1 w2
    have h6 : cb * δ / 8 * 1 * v ≤ cb * δ / 8 * V * v := by
      apply mul_le_mul_of_nonneg_right _ hv0.le
      exact mul_le_mul_of_nonneg_left hV1 (by positivity)
    linarith
  have h9 : (1 - r) * (n - g) = (1 - r) * n - (1 - r) * g := by ring
  have h10 : 0 < cb * δ * V := by positivity
  linarith

/-- **Assembly.** If the step property holds for all small sets `A` (on both sides), and the tokens
have small surfaces, then it holds for all sets. -/
theorem asm (f : ℕ) (hf : 2 ≤ f) (δ : ℝ) (hδ : 0 < δ) : ∃ ω : ℝ, 0 < ω ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
    ∀ X Y X' Y' : Finset (Fin (f + 3) → ℕ),
    X ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) → X' ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) →
    Y ⊆ srt (k + 1) (f + 3) k → Y' ⊆ srt (k + 1) (f + 3) k → #X = #X' → #Y = #Y' →
    (∀ A ⊆ srt (k + 1) (f + 3) k, #A < δ * ((k + 1 : ℕ) : ℝ) ^ (f + 2) → Good (k + 1) (f + 3) k X Y X' Y' A) →
    (∀ A ⊆ srt (k + 1) (f + 3) k, #A < δ * ((k + 1 : ℕ) : ℝ) ^ (f + 2) → Good (k + 1) (f + 3) k X' Y' X Y A) →
    (∀ A ⊆ srt (k + 1) (f + 3) k, Disjoint A Y →
      (#(upS (k + 1) (f + 3) k A ∩ X) : ℝ) ≤ ω * ((k + 1 : ℕ) : ℝ) ^ (f + 1)) →
    (∀ G ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ), Disjoint G X' →
      (#(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G ∩ Y') : ℝ) ≤ ω * ((k + 1 : ℕ) : ℝ) ^ (f + 1)) →
    SPt (k + 1) (f + 3) k X Y X' Y' := by
  obtain ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n0, H⟩ := low_size f hf
  set η : ℝ := min (δ / 2) (δ / (4 * CP)) with hη
  have hηp : 0 < η := by positivity
  obtain ⟨c, hc, n1, H1⟩ := up_mid f η hηp
  refine ⟨min (c / 8) (cb * δ / 16), by positivity,
    n0 + n1 + ⌈4 * C / c⌉₊ + ⌈8 * C / (cb * δ)⌉₊ + ⌈4 * (CP * CB) / δ⌉₊ + 1, fun k hk => ?_⟩
  intro X Y X' Y' hX hX' hY hY' hXX hYY s1 s2 o1 o2 A hA hAY G hG hGX hGA
  have hs := H k (by omega)
  have hmid := H1 (k + 1) (by omega) k
  have w1 : 4 * C / c ≤ ((k + 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (by omega : ⌈4 * C / c⌉₊ ≤ k + 1))
  have w2 : 8 * C / (cb * δ) ≤ ((k + 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (by omega : ⌈8 * C / (cb * δ)⌉₊ ≤ k + 1))
  have w3 : 4 * (CP * CB) / δ ≤ ((k + 1 : ℕ) : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (by omega : ⌈4 * (CP * CB) / δ⌉₊ ≤ k + 1))
  have hk1 : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkm : 2 * k < (f + 3) * (k + 1) := by nlinarith
  by_cases hsA : (#A : ℝ) < δ * ((k + 1 : ℕ) : ℝ) ^ (f + 2)
  · exact s1 A hA hsA hAY G hG hGX hGA
  set A2 := (srt (k + 1) (f + 3) k \ Y') \ loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G with hA2
  have hA2s : A2 ⊆ srt (k + 1) (f + 3) k := sdiff_subset.trans sdiff_subset
  by_cases hsA2 : (#A2 : ℝ) < δ * ((k + 1 : ℕ) : ℝ) ^ (f + 2)
  · exact dual hX hX' hY hY' hXX hYY hA hAY hG hGX hGA (s2 A2 hA2s hsA2)
  have a1 : (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ ((k : ℤ) : ℝ) := by push_cast; linarith
  have a2 : ((k : ℤ) : ℝ) ≤ (f + 2) * ((k + 1 : ℕ) : ℝ) := by
    push_cast
    have : (0 : ℝ) ≤ f * (k + 1) := by positivity
    nlinarith
  have eK : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
  have o1' := card_sdiff_ge _ _ _ (o1 A hA hAY)
  have o2' := card_sdiff_ge _ _ _ (o2 G hG hGX)
  have hup := hs.up A hA
  have hdn := hs.dn G hG
  have hm := hmid a1 a2 A hA
  rw [← eK] at hm
  obtain ⟨p0, p1, hlo, hmono, hhi, r0, rmul, hbl, hbh, -, -⟩ := hs
  have hpk : (k + 1 : ℕ) = k + 1 := rfl
  set v : ℝ := ((k + 1 : ℕ) : ℝ) with hv
  have hv1 : 1 ≤ v := by rw [hv]; push_cast; linarith
  have hv0 : 0 < v := by linarith
  set V : ℝ := v ^ (f + 1) with hV
  have hV1 : 1 ≤ V := one_le_pow₀ hv1
  have hVv : v ^ (f + 2) = V * v := by rw [hV, pow_succ]
  rw [hVv] at hsA hsA2 hhi hm hlo
  push Not at hsA hsA2
  set N := upS (k + 1) (f + 3) k A with hN
  set L := loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G with hL
  set r := rr (k + 1) (f + 3) k with hr
  set P0 := p (k + 1) (f + 3) k with hP0
  set P1 := p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) with hP1
  have hrdef : P1 / P0 = 1 / r := by
    rw [← rmul]; have : r ≠ 0 := by linarith
    field_simp
  have hr1 : r ≤ 1 := by
    have : 0 < cb / v := by positivity
    linarith
  have hGN : (#G : ℝ) ≤ #N := by
    have : #(N \ X) ≤ #N := card_le_card sdiff_subset
    exact_mod_cast hGA.trans this
  have ω1 : min (c / 8) (cb * δ / 16) * V ≤ c / 8 * V := by
    apply mul_le_mul_of_nonneg_right (min_le_left _ _); linarith
  have ω2 : min (c / 8) (cb * δ / 16) * V ≤ cb * δ / 16 * V := by
    apply mul_le_mul_of_nonneg_right (min_le_right _ _); linarith
  have hGr : (1 - r) * (#G : ℝ) ≤ (1 - r) * #N := mul_le_mul_of_nonneg_left hGN (by linarith)
  have goal : (#A : ℝ) + #G ≤ #(N \ X) + #(L \ Y') := by
    by_cases hbig : (#A : ℝ) ≤ (1 - η) * P0
    · have h1 := hm (by
        have : η ≤ δ := (min_le_left _ _).trans (by linarith)
        calc η * (V * v) ≤ δ * (V * v) := mul_le_mul_of_nonneg_right this (by positivity)
          _ ≤ _ := hsA) hbig
      rw [hrdef] at h1
      exact asm_mid hv1 hV1 hc r0 w1 h1 hdn hGr (o1'.trans (by linarith)) (o2'.trans (by linarith))
    · push Not at hbig
      -- the lower shadow of `G` misses many points, so `G` is far from being everything
      have hA2G : Disjoint (upS (k + 1) (f + 3) k A2) G := up_disj hA2s (by
        rw [disjoint_left]; intro y hy; exact (mem_sdiff.1 hy).2)
      have h1 : (#A2 : ℝ) + #G ≤ P1 := by
        have h2 := peck (q := f + 3) (n := k + 1) (k := k) hkm hA2s
        have h3 : #(upS (k + 1) (f + 3) k A2) + #G ≤ #(srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) := by
          rw [← card_union_of_disjoint hA2G]
          exact card_le_card (union_subset (upS_sub _) hG)
        have h4 : #A2 + #G ≤ #(srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) := by omega
        rw [hP1]; unfold p; exact_mod_cast h4
      have h2 : (#A : ℝ) ≤ #N := by
        exact_mod_cast peck (q := f + 3) (n := k + 1) (k := k) hkm hA
      exact asm_big hv1 hV1 hcb hCB hCP hδ p0 (min_le_right _ _) hmono hhi hr1 rmul hbl hbh w2 w3 hup hdn
        hbig.le h2 hsA2 h1 (o1'.trans (by linarith)) (o2'.trans (by linarith))
  show #A + #G ≤ #(N \ X) + #(L \ Y')
  exact_mod_cast goal

end StanleyLmn
