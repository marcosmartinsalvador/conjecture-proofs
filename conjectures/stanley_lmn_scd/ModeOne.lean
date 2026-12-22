import conjectures.stanley_lmn_scd.Gate

/-!
# Steps of tokens near the corner: every small set has one to spare
-/

namespace StanleyLmn

open Finset

variable {f : ℕ}

theorem ad_mem' {k : ℕ} {A : Finset (Fin (f + 3) → ℕ)} (hA : A ⊆ srt (k + 1) (f + 3) k)
    {a : Fin (f + 3) → ℕ} (ha : a ∈ A) {b : Fin (f + 3)} (hb : can a b) : ad a b ∈ upS (k + 1) (f + 3) k A := by
  refine ad_mem_upS hA ha hb ?_
  have h := (mem_srt.1 (hA ha)).2.1
  have h2 : a b ≤ ∑ b, a b := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  have h3 : ∑ b, a b = k := by exact_mod_cast h
  omega

theorem can_r1 {a : Fin (f + 3) → ℕ} (h : a (r1 f) < a (rL f)) : can a (r1 f) := by
  intro b hb
  have hbL : b = rL f := by
    apply Fin.ext
    have h4 : f + 1 < b.val := hb
    have h5 := b.2
    show b.val = f + 2; omega
  rw [hbL]; exact h

theorem can_r2 {a : Fin (f + 3) → ℕ} (h : a (r2 f) < a (r1 f)) (h' : a (r1 f) ≤ a (rL f)) : can a (r2 f) := by
  intro b hb
  have h4 : f < b.val := hb
  have h5 := b.2
  by_cases h6 : b.val = f + 1
  · have : b = r1 f := Fin.ext h6
    rw [this]; exact h
  · have : b = rL f := Fin.ext (by show b.val = f + 2; omega)
    rw [this]; omega

/-- the end of a column gives a new point -/
theorem colm {k M : ℕ} {A : Finset (Fin (f + 3) → ℕ)} (hA : A ⊆ srt (k + 1) (f + 3) k) (hM : #A ≤ M)
    {a0 : Fin (f + 3) → ℕ} (h0 : a0 ∈ A) (hg : a0 (r1 f) + (2 * M + 1) ≤ a0 (rL f)) :
    ∃ w ∈ upS (k + 1) (f + 3) k A, (∀ a ∈ A, ad a (rL f) ≠ w) ∧ (∀ b < r1 f, w b = a0 b) ∧
      a0 (r1 f) < w (r1 f) := by
  have h12 := r1_ne (f := f)
  set z : ℕ → Fin (f + 3) → ℕ := fun t => upl a0 (r1 f) t with hz
  have z1 : ∀ t, z t (r1 f) = a0 (r1 f) + t := fun t => by simp [hz, upl]
  have zL : ∀ t, z t (rL f) = a0 (rL f) - t := fun t => by simp [hz, upl, h12.symm]
  have zo : ∀ t b, b ≠ r1 f → b ≠ rL f → z t b = a0 b := fun t b h h' => by simp [hz, upl, h, h']
  have z0 : z 0 = a0 := by
    funext b
    by_cases h1 : b = r1 f
    · rw [h1, z1]; rfl
    · by_cases h2 : b = rL f
      · rw [h2, zL]; rfl
      · exact zo 0 b h1 h2
  obtain ⟨t, htM, ht1, ht2⟩ : ∃ t, t < M ∧ z t ∈ A ∧ z (t + 1) ∉ A := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ t ≤ M, z t ∈ A := by
      intro t
      induction t with
      | zero => intro _; rw [z0]; exact h0
      | succ t ih => intro ht; exact hcon t (by omega) (ih (by omega))
    have h1 : #(range (M + 1)) ≤ #A := by
      refine card_le_card_of_injOn z (fun t ht => hall t (by have := mem_range.1 (mem_coe.1 ht); omega)) ?_
      intro s _ t _ h
      have := congrFun h (r1 f)
      rw [z1, z1] at this; omega
    rw [card_range] at h1; omega
  have hcan : can (z t) (r1 f) := can_r1 (by rw [z1, zL]; omega)
  refine ⟨ad (z t) (r1 f), ad_mem' hA ht1 hcan, ?_, ?_, ?_⟩
  · intro a ha he
    have : a = z (t + 1) := by
      funext b
      by_cases h1 : b = r1 f
      · have := congrFun he b
        rw [h1, ad_ne _ h12, ad_self, z1] at this
        rw [h1, z1]; omega
      · by_cases h2 : b = rL f
        · have := congrFun he b
          rw [h2, ad_self, ad_ne _ h12.symm, zL] at this
          rw [h2, zL]; omega
        · have := congrFun he b
          rw [ad_ne _ h2, ad_ne _ h1, zo t b h1 h2] at this
          rw [this, zo _ b h1 h2]
    exact ht2 (this ▸ ha)
  · intro b hb
    have hbL : b ≠ rL f := fun h => by
      have h4 : b.val < f + 1 := hb
      have h5 : b.val = f + 2 := congrArg Fin.val h
      omega
    rw [ad_ne _ hb.ne, zo t b hb.ne hbL]
  · rw [ad_self, z1]; omega

/-- `X → Y`: at most one active token `x → y`, the places in good position for the last three rows -/
def Leg1 (f M k : ℕ) (X Y : Finset (Fin (f + 3) → ℕ)) : Prop :=
  X ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) ∧ Y ⊆ srt (k + 1) (f + 3) k ∧
  (∀ x' ∈ X, x' (r1 f) + (2 * M + 3) ≤ x' (rL f)) ∧ (∀ y' ∈ Y, y' (r1 f) + (3 * M + 1) ≤ y' (rL f)) ∧
  (∃ x y : Fin (f + 3) → ℕ, (∀ x' ∈ X, x' ≠ x → dn x' (rL f) ∈ Y) ∧ (∀ y' ∈ Y, y' ≠ y → ad y' (rL f) ∈ X) ∧
    x (r2 f) < x (r1 f) ∧ (∀ w ∈ X, (∀ b < r1 f, w b = x b) → w (r1 f) ≤ x (r1 f)) ∧
    ∀ w ∈ X, (∀ b < r2 f, w b = x b) → w (r2 f) = x (r2 f) + 1 → w (r1 f) < x (r1 f)) ∧
  ∀ p ∈ srt (k + 1) (f + 3) k, p ∉ Y → ad p (r1 f) ∈ X → p (r2 f) < p (r1 f) ∧ ad p (r2 f) ∉ X

theorem r21_lt : r2 f < r1 f := by show f < f + 1; omega

/-- **One to spare.** -/
theorem leg1_up {M k : ℕ} {X Y A : Finset (Fin (f + 3) → ℕ)} (h : Leg1 f M k X Y) (hk : ¬ (f + 3) ∣ k)
    (hA : A ⊆ srt (k + 1) (f + 3) k) (hAY : Disjoint A Y) (hM : #A ≤ M) (hne : A.Nonempty) :
    #A + 1 ≤ #(upS (k + 1) (f + 3) k A \ X) := by
  classical
  obtain ⟨-, -, gX, -, ⟨x, y, hrest, -, hx1, hx2, hx3⟩, hC⟩ := h
  have h12 := r1_ne (f := f)
  have h21 := r21_ne (f := f)
  have h2L := r2_ne (f := f)
  have hmon : ∀ a ∈ A, Monotone a := fun a ha => (mem_srt.1 (hA ha)).2.2
  have hTi : Set.InjOn (fun a : Fin (f + 3) → ℕ => ad a (rL f)) A := by
    intro a _ b _ h
    have := congrArg (fun c => dn c (rL f)) h
    simpa [dn_ad] using this
  have hTX : ∀ a ∈ A, ad a (rL f) ∈ X → ad a (rL f) = x := by
    intro a ha h
    by_contra hx
    have := hrest _ h hx
    rw [dn_ad] at this
    exact disjoint_left.1 hAY ha this
  set T := A.image fun a : Fin (f + 3) → ℕ => ad a (rL f) with hT
  have cT : #T = #A := card_image_of_injOn hTi
  have hTN : T ⊆ upS (k + 1) (f + 3) k A := by
    intro w hw
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hw
    exact ad_last_mem hA ha
  by_cases hxTX : x ∈ T ∧ x ∈ X
  · obtain ⟨hxT, hxX⟩ := hxTX
    obtain ⟨a0, ha0, ha0x⟩ := mem_image.1 hxT
    have xo : ∀ b, b ≠ rL f → x b = a0 b := fun b hb => by rw [← ha0x]; exact ad_ne _ hb
    have xL : x (rL f) = a0 (rL f) + 1 := by rw [← ha0x]; exact ad_self _ _
    have x1 := xo _ h12
    have x2 := xo _ h2L
    have lt1L : ∀ b, b < r1 f → b ≠ rL f := fun b hb h => by
      have h4 : b.val < f + 1 := hb
      have h5 : b.val = f + 2 := congrArg Fin.val h
      omega
    · have hgx := gX x hxX
      obtain ⟨w1, a1, a2, a3, a4⟩ := colm hA hM ha0 (by omega)
      have w1X : w1 ∉ X := fun h => by
        have := hx2 w1 h fun b hb => by rw [a3 b hb, xo b (lt1L b hb)]
        omega
      have hw2 : ∃ w2 ∈ upS (k + 1) (f + 3) k A, (∀ a ∈ A, ad a (rL f) ≠ w2) ∧ w2 ∉ X ∧
          w2 (r2 f) = a0 (r2 f) + 1 := by
        set b0 : Fin (f + 3) → ℕ := upl a0 (r2 f) 1 with hb0
        have b2 : b0 (r2 f) = a0 (r2 f) + 1 := by simp [hb0, upl]
        have b1 : b0 (r1 f) = a0 (r1 f) := by simp [hb0, upl, h21.symm, h12]
        have bL : b0 (rL f) = a0 (rL f) - 1 := by simp [hb0, upl, h2L.symm]
        have bo : ∀ b, b ≠ r2 f → b ≠ rL f → b0 b = a0 b := fun b h h' => by simp [hb0, upl, h, h']
        by_cases hbA : b0 ∈ A
        · obtain ⟨w, c1, c2, c3, c4⟩ := colm hA hM hbA (by omega)
          refine ⟨w, c1, c2, fun h => ?_, by rw [c3 _ r21_lt, b2]⟩
          have := hx3 w h (fun b hb => by
            rw [c3 b (hb.trans r21_lt), bo b hb.ne (lt1L b (hb.trans r21_lt)), xo b (lt1L b (hb.trans r21_lt))])
            (by rw [c3 _ r21_lt, b2, x2])
          omega
        · refine ⟨ad a0 (r2 f), ad_mem' hA ha0 (can_r2 (by omega) (by omega)), ?_, fun h => ?_, ad_self _ _⟩
          · intro a ha he
            have : a = b0 := by
              funext b
              have := congrFun he b
              by_cases h1 : b = r2 f
              · rw [h1, ad_ne _ h2L, ad_self] at this; rw [h1, b2, this]
              · by_cases h2 : b = rL f
                · rw [h2, ad_self, ad_ne _ h2L.symm] at this; rw [h2, bL]; omega
                · rw [ad_ne _ h2, ad_ne _ h1] at this; rw [bo b h1 h2, this]
            exact hbA (this ▸ ha)
          · have := hx3 _ h (fun b hb => by
              rw [ad_ne _ hb.ne, xo b (lt1L b (hb.trans r21_lt))]) (by rw [ad_self, x2])
            rw [ad_ne _ h21.symm] at this
            omega
      obtain ⟨w2, c1, c2, c3, c4⟩ := hw2
      have w12 : w1 ≠ w2 := fun h => by
        have := a3 _ r21_lt
        rw [h, c4] at this; omega
      have n1 : w1 ∉ T := fun h => by obtain ⟨a, ha, he⟩ := mem_image.1 h; exact a2 a ha he
      have n2 : w2 ∉ T := fun h => by obtain ⟨a, ha, he⟩ := mem_image.1 h; exact c2 a ha he
      have hsub : insert w1 (insert w2 (T.erase x)) ⊆ upS (k + 1) (f + 3) k A \ X := by
        intro w hw
        rcases mem_insert.1 hw with rfl | hw
        · exact mem_sdiff.2 ⟨a1, w1X⟩
        rcases mem_insert.1 hw with rfl | hw
        · exact mem_sdiff.2 ⟨c1, c3⟩
        obtain ⟨hwx, hwT⟩ := mem_erase.1 hw
        refine mem_sdiff.2 ⟨hTN hwT, fun h => hwx ?_⟩
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hwT
        exact hTX a ha h
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [w12, n1]), card_insert_of_notMem (by simp [n2]),
        card_erase_of_mem hxT, cT] at hc
      have : 0 < #A := card_pos.2 hne
      omega
  · have hTd : ∀ w ∈ T, w ∉ X := by
      intro w hw h
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hw
      have := hTX a ha h
      rw [this] at hw h
      exact hxTX ⟨hw, h⟩
    -- one new point
    obtain ⟨w, w1, w2, w3⟩ : ∃ w ∈ upS (k + 1) (f + 3) k A, w ∉ T ∧ w ∉ X := by
      obtain ⟨p0, hp0, hmax0⟩ := exists_max_image A (fun a => a (r1 f)) hne
      obtain ⟨p, hp, hmax⟩ := exists_max_image (A.filter fun a => a (r1 f) = p0 (r1 f)) (fun a => a (r2 f))
        ⟨p0, mem_filter.2 ⟨hp0, rfl⟩⟩
      obtain ⟨hpA, hp1⟩ := mem_filter.1 hp
      have hpY : p ∉ Y := fun h => disjoint_left.1 hAY hpA h
      have hpm := hmon p hpA
      have hle : p (r1 f) ≤ p (rL f) := hpm (Fin.le_last _)
      rcases hle.eq_or_lt with heq | hlt
      · -- no gap
        have hex : (univ.filter fun c => p c < p (rL f)).Nonempty := by
          by_contra hcon
          rw [not_nonempty_iff_eq_empty] at hcon
          have hall : ∀ c, p c = p (rL f) := by
            intro c
            refine le_antisymm (hpm (Fin.le_last _)) (not_lt.1 fun h => ?_)
            have : c ∈ univ.filter fun c => p c < p (rL f) := mem_filter.2 ⟨mem_univ _, h⟩
            rw [hcon] at this; exact absurd this (notMem_empty _)
          have hs : ∑ c, p c = k := by exact_mod_cast (mem_srt.1 (hA hpA)).2.1
          rw [sum_congr rfl fun c _ => hall c] at hs
          simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
          exact hk ⟨_, hs.symm⟩
        obtain ⟨c, hc, hcmax⟩ := exists_max_image _ (fun c : Fin (f + 3) => c) hex
        have hc' : p c < p (rL f) := (mem_filter.1 hc).2
        have hcan : can p c := by
          intro b hb
          by_contra hcon
          have : b ∈ univ.filter fun c => p c < p (rL f) := mem_filter.2 ⟨mem_univ _, by omega⟩
          exact absurd (hcmax b this) (not_le.2 hb)
        have n1 : r1 f ≠ c := fun h => by rw [← h, heq] at hc'; exact lt_irrefl _ hc'
        have nL : rL f ≠ c := fun h => by rw [← h] at hc'; exact lt_irrefl _ hc'
        refine ⟨ad p c, ad_mem' hA hpA hcan, fun h => ?_, fun h => ?_⟩
        · obtain ⟨a, ha, he⟩ := mem_image.1 h
          have e1 := congrFun he (r1 f)
          have e2 := congrFun he (rL f)
          rw [ad_ne _ h12, ad_ne _ n1] at e1
          rw [ad_self, ad_ne _ nL] at e2
          have : a (r1 f) ≤ a (rL f) := hmon a ha (Fin.le_last _)
          omega
        · have := gX _ h
          rw [ad_ne _ n1, ad_ne _ nL] at this; omega
      · have hcan := can_r1 hlt
        have t1 : ad p (r1 f) ∉ T := fun h => by
          obtain ⟨a, ha, he⟩ := mem_image.1 h
          have e1 := congrFun he (r1 f)
          rw [ad_ne _ h12, ad_self] at e1
          have := hmax0 a ha
          omega
        by_cases hX : ad p (r1 f) ∈ X
        · obtain ⟨c1, c2⟩ := hC p (hA hpA) hpY hX
          refine ⟨ad p (r2 f), ad_mem' hA hpA (can_r2 c1 hle), fun h => ?_, c2⟩
          obtain ⟨a, ha, he⟩ := mem_image.1 h
          have e1 := congrFun he (r1 f)
          have e2 := congrFun he (r2 f)
          rw [ad_ne _ h12, ad_ne _ h21.symm] at e1
          rw [ad_ne _ h2L, ad_self] at e2
          have := hmax a (mem_filter.2 ⟨ha, by omega⟩)
          omega
        · exact ⟨_, ad_mem' hA hpA hcan, t1, hX⟩
    have hsub : insert w T ⊆ upS (k + 1) (f + 3) k A \ X := by
      intro u hu
      rcases mem_insert.1 hu with rfl | hu
      · exact mem_sdiff.2 ⟨w1, w3⟩
      · exact mem_sdiff.2 ⟨hTN hu, hTd u hu⟩
    have hc := card_le_card hsub
    rwa [card_insert_of_notMem w2, cT] at hc

/-- at most one is lost below -/
theorem leg1_dn {M k : ℕ} {X Y G : Finset (Fin (f + 3) → ℕ)} (h : Leg1 f M k X Y)
    (hG : G ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) (hGX : Disjoint G X) (hM : #G ≤ M)
    (hsm : ∀ G' ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ), #G' ≤ M →
      #G' ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G')) :
    #G ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y) + 1 := by
  classical
  obtain ⟨-, -, -, hgap, ⟨x, y, -, hrest, -⟩, -⟩ := h
  obtain ⟨G1, G2, h1, h2, hc, h3, -, h5⟩ := shell hG hM Y hgap
  have s1 := hsm G1 (h1.trans hG) ((card_le_card h1).trans hM)
  have hG2 := h2.trans hG
  have hreml : ∀ g ∈ G2, rem g (rL f) := fun g hg =>
    remL (mem_srt.1 (hG2 hg)).2.2 (by have := h3 g hg; omega)
  have hT : Set.InjOn (fun g : Fin (f + 3) → ℕ => dn g (rL f)) G2 := by
    intro a ha b hb h
    have := congrArg (fun c => ad c (rL f)) h
    simpa [ad_dn (hreml a ha).1, ad_dn (hreml b hb).1] using this
  have s2 : #G2 ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G2 \ Y) + 1 := by
    rw [← card_image_of_injOn hT]
    have hsub : (G2.image fun g : Fin (f + 3) → ℕ => dn g (rL f)).erase y ⊆
        loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G2 \ Y := by
      intro b hb
      obtain ⟨hby, hb⟩ := mem_erase.1 hb
      obtain ⟨g, hg, rfl⟩ := mem_image.1 hb
      refine mem_sdiff.2 ⟨dn_mem_loS hG2 hg (hreml g hg), fun h => ?_⟩
      have := hrest _ h hby
      rw [ad_dn (hreml g hg).1] at this
      exact disjoint_left.1 hGX (h2 hg) this
    have := card_le_card hsub
    have := pred_card_le_card_erase (s := G2.image fun g : Fin (f + 3) → ℕ => dn g (rL f)) (a := y)
    omega
  omega

/-- **Steps with one to spare.** -/
theorem legs1 (f : ℕ) (hf : 2 ≤ f) (q : ℕ) : ∃ M : ℕ, ∃ k₀ : ℕ, ∀ k ≥ k₀, ¬ (f + 3) ∣ k →
    ∀ X Y X' Y' : Finset (Fin (f + 3) → ℕ), Leg1 f M k X Y → Leg1 f M k X' Y' →
    #X = q → #X' = q → #Y = q → #Y' = q → SPt (k + 1) (f + 3) k X Y X' Y' := by
  obtain ⟨M, k1, H⟩ := bdd f hf q
  obtain ⟨k2, H2⟩ := lo_small f hf ((f + 3) * M)
  have hMM : M ≤ (f + 3) * M := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨(f + 3) * M, max k1 k2, fun k hk hdv X Y X' Y' h h' cX cX' cY cY' => ?_⟩
  have m1 : k1 ≤ k := le_trans (le_max_left _ _) hk
  have m2 : k2 ≤ k := le_trans (le_max_right _ _) hk
  have key : ∀ X Y X' Y' : Finset (Fin (f + 3) → ℕ), Leg1 f ((f + 3) * M) k X Y →
      Leg1 f ((f + 3) * M) k X' Y' → ∀ A ⊆ srt (k + 1) (f + 3) k, #A ≤ M →
      Good (k + 1) (f + 3) k X Y X' Y' A := by
    intro X Y X' Y' h h' A hA hM hAY G hG hGX hGA
    have h2' : #(upS (k + 1) (f + 3) k A \ X) ≤ (f + 3) * #A :=
      (card_le_card sdiff_subset).trans (card_upS_le hA)
    rcases A.eq_empty_or_nonempty with h0 | hne
    · have : #G = 0 := by rw [h0, card_empty, Nat.mul_zero] at h2'; rw [h0] at hGA; omega
      unfold Ineq; rw [h0, card_empty, this]; exact Nat.zero_le _
    have h1 := leg1_up h hdv hA hAY (hM.trans hMM) hne
    have h2 : #G ≤ (f + 3) * M := hGA.trans (h2'.trans (Nat.mul_le_mul_left _ hM))
    have h3 := leg1_dn h' hG hGX h2 (H2 k m2)
    unfold Ineq; omega
  exact H k m1 X Y X' Y' h.1 h'.1 h.2.1 h'.2.1 cX cX' cY cY' (key X Y X' Y' h h') (key X' Y' X Y h' h)

end StanleyLmn
