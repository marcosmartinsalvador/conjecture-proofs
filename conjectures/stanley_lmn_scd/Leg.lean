import conjectures.stanley_lmn_scd.Bdd

/-!
# One active token, all others resting
-/

namespace StanleyLmn

open Finset

/-- A counting lemma: the map `T` sends `A` into `N`, only `z 0` may be sent into the forbidden set
`X`, and then the line `z` gives another point. -/
theorem core {α β : Type*} [DecidableEq α] [DecidableEq β] {A : Finset α} {N X : Finset β} {T : α → β}
    (hT : Set.InjOn T A) (hN : ∀ a ∈ A, T a ∈ N) {M : ℕ} (hM : #A ≤ M) {z : ℕ → α}
    (hz : Set.InjOn z (range (M + 1))) (hX : ∀ a ∈ A, T a ∈ X → a = z 0)
    (hu : ∀ t, t < M → z t ∈ A → z (t + 1) ∉ A → ∃ w ∈ N, w ∉ X ∧ ∀ a ∈ A, T a ≠ w) :
    #A ≤ #(N \ X) := by
  classical
  by_cases h0 : z 0 ∈ A
  · obtain ⟨t, htM, ht1, ht2⟩ : ∃ t, t < M ∧ z t ∈ A ∧ z (t + 1) ∉ A := by
      by_contra h
      push Not at h
      have h1 : ∀ t, t ≤ M → z t ∈ A := by
        intro t
        induction t with
        | zero => intro _; exact h0
        | succ t ih => intro ht; exact h t (by omega) (ih (by omega))
      have h2 : (range (M + 1)).image z ⊆ A := by
        intro a ha
        obtain ⟨t, ht, rfl⟩ := mem_image.1 ha
        exact h1 t (by have := mem_range.1 ht; omega)
      have h3 := card_le_card h2
      rw [card_image_of_injOn hz, card_range] at h3
      omega
    obtain ⟨w, hwN, hwX, hw⟩ := hu t htM ht1 ht2
    have h1 : insert w ((A.erase (z 0)).image T) ⊆ N \ X := by
      intro b hb
      rcases mem_insert.1 hb with rfl | hb
      · exact mem_sdiff.2 ⟨hwN, hwX⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
        obtain ⟨ha1, ha2⟩ := mem_erase.1 ha
        exact mem_sdiff.2 ⟨hN a ha2, fun h => ha1 (hX a ha2 h)⟩
    have h2 := card_le_card h1
    rw [card_insert_of_notMem, card_image_of_injOn (hT.mono (by exact_mod_cast erase_subset _ _)),
      card_erase_of_mem h0] at h2
    · have := card_pos.2 ⟨_, h0⟩; omega
    · intro h
      obtain ⟨a, ha, he⟩ := mem_image.1 h
      exact hw a (mem_of_mem_erase ha) he
  · have h1 : A.image T ⊆ N \ X := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
      exact mem_sdiff.2 ⟨hN a ha, fun h => h0 (hX a ha h ▸ ha)⟩
    have h2 := card_le_card h1
    rwa [card_image_of_injOn hT] at h2

variable {f : ℕ}

/-- the last row -/
abbrev rL (f : ℕ) : Fin (f + 3) := Fin.last (f + 2)
/-- the last row but one -/
def r1 (f : ℕ) : Fin (f + 3) := ⟨f + 1, by omega⟩
/-- the last row but two -/
def r2 (f : ℕ) : Fin (f + 3) := ⟨f, by omega⟩

theorem r1_ne : r1 f ≠ rL f := by intro h; have := congrArg Fin.val h; simp [r1] at this
theorem r2_ne : r2 f ≠ rL f := by intro h; have := congrArg Fin.val h; simp [r2] at this
theorem r21_ne : r2 f ≠ r1 f := by intro h; have := congrArg Fin.val h; simp [r1, r2] at this

/-- move `t` boxes from the last row to row `a` -/
def upl (x : Fin (f + 3) → ℕ) (a : Fin (f + 3)) (t : ℕ) : Fin (f + 3) → ℕ :=
  fun b => if b = a then x b + t else if b = rL f then x b - t else x b

/-- move `t` boxes from row `a` to the last row -/
def dol (x : Fin (f + 3) → ℕ) (a : Fin (f + 3)) (t : ℕ) : Fin (f + 3) → ℕ :=
  fun b => if b = a then x b - t else if b = rL f then x b + t else x b

theorem ad_can_last {q : ℕ} (y : Fin (q + 1) → ℕ) : can y (Fin.last q) := fun _ h =>
  absurd (Fin.le_last _) (not_le.2 h)

theorem ad_last_mem {k : ℕ} {A : Finset (Fin (f + 3) → ℕ)} (hA : A ⊆ srt (k + 1) (f + 3) k)
    {a : Fin (f + 3) → ℕ} (ha : a ∈ A) : ad a (rL f) ∈ upS (k + 1) (f + 3) k A := by
  refine ad_mem_upS hA ha (ad_can_last a) ?_
  have h := (mem_srt.1 (hA ha)).2.1
  have h2 : a (rL f) ≤ ∑ b, a b := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
  have h3 : ∑ b, a b = k := by exact_mod_cast h
  omega

/-- upper shadow, one active token `x` -/
theorem leg_up {k M : ℕ} {X Y A : Finset (Fin (f + 3) → ℕ)} {x : Fin (f + 3) → ℕ}
    (hA : A ⊆ srt (k + 1) (f + 3) k) (hAY : Disjoint A Y) (hM : #A ≤ M)
    (hrest : ∀ x' ∈ X, x' ≠ x → dn x' (rL f) ∈ Y)
    (hgap : x (r1 f) + (2 * M + 3) ≤ x (rL f))
    (hline : ∀ t, 1 ≤ t → t ≤ M + 1 → upl x (r1 f) t ∉ X) :
    #A ≤ #(upS (k + 1) (f + 3) k A \ X) := by
  have h12 := r1_ne (f := f)
  have e0 : ∀ t, t ≤ M → ad (upl (dn x (rL f)) (r1 f) t) (r1 f) = upl x (r1 f) (t + 1) := by
    intro t ht; funext b
    by_cases h1 : b = r1 f
    · subst h1; rw [ad_self]; simp only [upl, ite_true]; rw [dn_ne _ h12]; ring
    · rw [ad_ne _ h1]
      by_cases h2 : b = rL f
      · subst h2; simp only [upl, h1, ite_false, ite_true, dn_self]; omega
      · simp only [upl, h1, h2, ite_false]; rw [dn_ne _ h2]
  have e1 : ∀ t, t ≤ M → ad (upl (dn x (rL f)) (r1 f) t) (rL f) = upl x (r1 f) t := by
    intro t ht; funext b
    by_cases h2 : b = rL f
    · subst h2; rw [ad_self]; simp only [upl, h12.symm, ite_false, ite_true, dn_self]; omega
    · rw [ad_ne _ h2]
      by_cases h1 : b = r1 f
      · subst h1; simp only [upl, ite_true]; rw [dn_ne _ h12]
      · simp only [upl, h1, h2, ite_false]; rw [dn_ne _ h2]
  have hz0 : upl (dn x (rL f)) (r1 f) 0 = dn x (rL f) := by
    funext b; simp only [upl]; split_ifs <;> simp
  refine core (T := fun a => ad a (rL f)) (z := fun t => upl (dn x (rL f)) (r1 f) t) ?_ ?_ hM ?_ ?_ ?_
  · intro a _ b _ h
    have := congrArg (fun c => dn c (rL f)) h
    simpa [dn_ad] using this
  · intro a ha; exact ad_last_mem hA ha
  · intro s _ t _ h
    have := congrFun h (r1 f)
    simp only [upl, ite_true] at this; omega
  · intro a ha h
    show a = upl (dn x (rL f)) (r1 f) 0
    rw [hz0]
    by_cases hx : ad a (rL f) = x
    · rw [← hx, dn_ad]
    · exfalso
      have := hrest _ h hx
      rw [dn_ad] at this
      exact disjoint_left.1 hAY ha this
  · intro t ht h1 h2
    have h3 := mem_srt.1 (hA h1)
    refine ⟨upl x (r1 f) (t + 1), ?_, hline (t + 1) (by omega) (by omega), ?_⟩
    · rw [← e0 t (by omega)]
      refine ad_mem_upS hA h1 ?_ ?_
      · intro b hb
        have hbL : b = rL f := by
          apply Fin.ext
          have h4 : (r1 f).val < b.val := hb
          have h5 := b.2
          simp only [r1] at h4
          show b.val = f + 2; omega
        subst hbL
        simp only [upl, ite_true, h12.symm, ite_false, dn_self]
        rw [dn_ne _ h12]; omega
      · have h4 : upl (dn x (rL f)) (r1 f) t (r1 f) ≤ upl (dn x (rL f)) (r1 f) t (rL f) := h3.2.2 (Fin.le_last _)
        have h5 : upl (dn x (rL f)) (r1 f) t (r1 f) + upl (dn x (rL f)) (r1 f) t (rL f)
            ≤ ∑ b, upl (dn x (rL f)) (r1 f) t b := by
          rw [← add_sum_erase _ _ (mem_univ (r1 f))]
          exact Nat.add_le_add_left (single_le_sum (f := upl (dn x (rL f)) (r1 f) t)
            (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨h12.symm, mem_univ _⟩)) _
        have h6 : ∑ b, upl (dn x (rL f)) (r1 f) t b = k := by exact_mod_cast h3.2.1
        omega
    · intro a ha he
      rw [← e1 (t + 1) (by omega)] at he
      have := congrArg (fun c => dn c (rL f)) he
      simp only [dn_ad] at this
      exact h2 (this ▸ ha)

/-- upper shadow, all tokens resting -/
theorem rest_up {k : ℕ} {X Y A : Finset (Fin (f + 3) → ℕ)}
    (hA : A ⊆ srt (k + 1) (f + 3) k) (hAY : Disjoint A Y) (hrest : ∀ x' ∈ X, dn x' (rL f) ∈ Y) :
    #A ≤ #(upS (k + 1) (f + 3) k A \ X) := by
  have hT : Set.InjOn (fun a : Fin (f + 3) → ℕ => ad a (rL f)) A := by
    intro a _ b _ h
    have := congrArg (fun c => dn c (rL f)) h
    simpa [dn_ad] using this
  rw [← card_image_of_injOn hT]
  refine card_le_card fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
  refine mem_sdiff.2 ⟨ad_last_mem hA ha, fun h => ?_⟩
  have := hrest _ h
  rw [dn_ad] at this
  exact disjoint_left.1 hAY ha this

theorem dn_mem_loS {q v k : ℕ} {G : Finset (Fin q → ℕ)} (hG : G ⊆ srt v q ((k + 1 : ℕ) : ℤ))
    {g : Fin q → ℕ} (hg : g ∈ G) {a : Fin q} (h : rem g a) : dn g a ∈ loS v q ((k + 1 : ℕ) : ℤ) G := by
  obtain ⟨h1, h2, h3⟩ := mem_srt.1 (hG hg)
  have hle : dn g a ≤ g := by
    intro b
    by_cases hb : b = a
    · subst hb; rw [dn_self]; exact Nat.sub_le _ _
    · rw [dn_ne _ hb]
  refine mem_filter.2 ⟨mem_srt.2 ⟨fun b => (hle b).trans (h1 b), ?_, (dn_mono h3 h.1).2 h⟩, g, hg, hle⟩
  have h4 := sum_ad (dn g a) a
  rw [ad_dn h.1] at h4
  have h5 : ∑ b, g b = k + 1 := by exact_mod_cast h2
  have h6 : ∑ b, dn g a b = k := by omega
  rw [h6]; push_cast; ring

theorem mem_loS_ad {q v k : ℕ} {G : Finset (Fin q → ℕ)} (hG : G ⊆ srt v q ((k + 1 : ℕ) : ℤ))
    {y : Fin q → ℕ} (hy : y ∈ loS v q ((k + 1 : ℕ) : ℤ) G) : ∃ a, ad y a ∈ G := by
  obtain ⟨h1, x, hx, hyx⟩ := mem_filter.1 hy
  have h2 := (mem_srt.1 h1).2.1
  have h3 := (mem_srt.1 (hG hx)).2.1
  obtain ⟨a, rfl⟩ := exists_ad hyx (by
    have : ((∑ a, x a : ℕ) : ℤ) = (∑ a, y a : ℕ) + 1 := by rw [h2, h3]; push_cast; ring
    exact_mod_cast this)
  exact ⟨a, hx⟩

theorem lt_r1 {b : Fin (f + 3)} (hb : b < rL f) : b ≤ r1 f := by
  have h4 : b.val < f + 2 := hb
  show b.val ≤ f + 1; omega

theorem remL {g : Fin (f + 3) → ℕ} (hg : Monotone g) (h : g (r1 f) < g (rL f)) : rem g (rL f) :=
  ⟨by omega, fun b hb => (hg (lt_r1 hb)).trans_lt h⟩

/-- the gap between the two last rows -/
def gp (g : Fin (f + 3) → ℕ) : ℕ := g (rL f) - g (r1 f)

/-- cut `G` where the last gap has a value that does not occur -/
theorem shell {k M : ℕ} {G : Finset (Fin (f + 3) → ℕ)} (hG : G ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ))
    (hM : #G ≤ M) (Y : Finset (Fin (f + 3) → ℕ)) (hgap : ∀ y ∈ Y, y (r1 f) + (3 * M + 1) ≤ y (rL f)) :
    ∃ G1 G2 : Finset (Fin (f + 3) → ℕ), G1 ⊆ G ∧ G2 ⊆ G ∧ #G = #G1 + #G2 ∧
      (∀ g ∈ G2, g (r1 f) + 3 ≤ g (rL f)) ∧ (∀ g ∈ G, (g ∈ G2 ∨ g (rL f) < g (r1 f) + 3 * M + 3)) ∧
      #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G1) + #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G2 \ Y)
        ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y) := by
  classical
  obtain ⟨s, hs, hs2⟩ : ∃ s ∈ range (M + 1), s ∉ G.image fun g => gp g / 3 := by
    by_contra h
    push Not at h
    have h1 := card_le_card (show range (M + 1) ⊆ _ from fun s hs => h s hs)
    have h2 := card_image_le (s := G) (f := fun g => gp g / 3)
    rw [card_range] at h1; omega
  have hsM : s ≤ M := by have := mem_range.1 hs; omega
  have hsg : ∀ g ∈ G, gp g < 3 * s ∨ 3 * s + 3 ≤ gp g := by
    intro g hg
    by_contra h
    push Not at h
    exact hs2 (mem_image.2 ⟨g, hg, by omega⟩)
  have hmon : ∀ g ∈ G, g (r1 f) ≤ g (rL f) := fun g hg => (mem_srt.1 (hG hg)).2.2 (Fin.le_last _)
  have h12 := r1_ne (f := f)
  have sub1 : G.filter (fun g => gp g < 3 * s) ⊆ G := filter_subset _ _
  have sub2 : G.filter (fun g => ¬ gp g < 3 * s) ⊆ G := filter_subset _ _
  -- lower shadows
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
  have l2 : ∀ y ∈ loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) (G.filter fun g => ¬ gp g < 3 * s),
      y (r1 f) + 3 * s + 2 ≤ y (rL f) := by
    intro y hy
    obtain ⟨a, ha⟩ := mem_loS_ad (sub2.trans hG) hy
    obtain ⟨h1, h2⟩ := mem_filter.1 ha
    have h3 := hmon _ h1
    have h4 := hsg _ h1
    unfold gp at h2 h4
    by_cases e1 : rL f = a
    · subst e1; rw [ad_self, ad_ne _ h12] at h2 h4; omega
    · by_cases e2 : r1 f = a
      · subst e2; rw [ad_self, ad_ne _ h12.symm] at h2 h3 h4; omega
      · rw [ad_ne _ e1, ad_ne _ e2] at h2 h4; omega
  have mono : ∀ G' ⊆ G, loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G' ⊆ loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G := by
    intro G' hG' y hy
    obtain ⟨h3, x, hx, hyx⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h3, x, hG' hx, hyx⟩
  refine ⟨_, _, sub1, sub2, (card_filter_add_card_filter_not _).symm, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨h1, h2⟩ := mem_filter.1 hg
    have := hsg g h1
    unfold gp at this h2; omega
  · intro g hg
    by_cases h : gp g < 3 * s
    · right; have := hmon g hg; unfold gp at h; omega
    · left; exact mem_filter.2 ⟨hg, h⟩
  · rw [← card_union_of_disjoint]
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

/-- lower shadow, one active token `y` -/
theorem leg_dn {k M : ℕ} {X Y G : Finset (Fin (f + 3) → ℕ)} {y : Fin (f + 3) → ℕ}
    (hG : G ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) (hGX : Disjoint G X) (hM : #G ≤ M)
    (hsm : ∀ G' ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ), #G' ≤ M →
      #G' ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G'))
    (hrest : ∀ y' ∈ Y, y' ≠ y → ad y' (rL f) ∈ X)
    (hgap : ∀ y' ∈ Y, y' (r1 f) + (3 * M + 1) ≤ y' (rL f))
    (hgap2 : ∀ b < r2 f, y b + (M + 2) ≤ y (r2 f)) (hgapr : M + 2 ≤ y (r2 f))
    (hline : ∀ t, 1 ≤ t → t ≤ M + 1 → dol y (r2 f) t ∉ Y) :
    #G ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y) := by
  obtain ⟨G1, G2, h1, h2, hc, h3, -, h5⟩ := shell hG hM Y hgap
  refine hc.le.trans ((Nat.add_le_add (hsm G1 (h1.trans hG) ((card_le_card h1).trans hM)) ?_).trans h5)
  have hr2 := r2_ne (f := f)
  have hr21 := r21_ne (f := f)
  have hG2 := h2.trans hG
  have hmon : ∀ g ∈ G2, Monotone g := fun g hg => (mem_srt.1 (hG2 hg)).2.2
  have hreml : ∀ g ∈ G2, rem g (rL f) := fun g hg => remL (hmon g hg) (by have := h3 g hg; omega)
  have hz0 : dol (ad y (rL f)) (r2 f) 0 = ad y (rL f) := by
    funext b; simp only [dol]; split_ifs <;> simp
  have e0 : ∀ t, t ≤ M → dn (dol (ad y (rL f)) (r2 f) t) (r2 f) = dol y (r2 f) (t + 1) := by
    intro t ht; funext b
    by_cases h1 : b = r2 f
    · subst h1; rw [dn_self]; simp only [dol, ite_true]; rw [ad_ne _ hr2]; omega
    · rw [dn_ne _ h1]
      by_cases h2 : b = rL f
      · subst h2; simp only [dol, h1, ite_false, ite_true, ad_self]; omega
      · simp only [dol, h1, h2, ite_false]; rw [ad_ne _ h2]
  have e1 : ∀ t, dn (dol (ad y (rL f)) (r2 f) t) (rL f) = dol y (r2 f) t := by
    intro t; funext b
    by_cases h2 : b = rL f
    · subst h2; rw [dn_self]; simp only [dol, hr2.symm, ite_false, ite_true, ad_self]; omega
    · rw [dn_ne _ h2]
      by_cases h1 : b = r2 f
      · subst h1; simp only [dol, ite_true]; rw [ad_ne _ hr2]
      · simp only [dol, h1, h2, ite_false]; rw [ad_ne _ h2]
  refine core (T := fun g => dn g (rL f)) (z := fun t => dol (ad y (rL f)) (r2 f) t) (M := M)
    ?_ ?_ ((card_le_card h2).trans hM) ?_ ?_ ?_
  · intro a ha b hb h
    have := congrArg (fun c => ad c (rL f)) h
    simpa [ad_dn (hreml a ha).1, ad_dn (hreml b hb).1] using this
  · intro g hg; exact dn_mem_loS hG2 hg (hreml g hg)
  · intro s hs t ht h
    have := congrFun h (rL f)
    simp only [dol, hr2.symm, ite_true, ite_false] at this; omega
  · intro g hg h
    show g = dol (ad y (rL f)) (r2 f) 0
    rw [hz0]
    by_cases hx : dn g (rL f) = y
    · rw [← hx, ad_dn (hreml g hg).1]
    · exfalso
      have := hrest _ h hx
      rw [ad_dn (hreml g hg).1] at this
      exact disjoint_left.1 hGX (h2 hg) this
  · intro t ht h6 h7
    refine ⟨dol y (r2 f) (t + 1), ?_, hline (t + 1) (by omega) (by omega), ?_⟩
    · rw [← e0 t (by omega)]
      refine dn_mem_loS hG2 h6 ⟨?_, fun b hb => ?_⟩
      · simp only [dol, ite_true]; rw [ad_ne _ hr2]; omega
      · have hb2 : b ≠ r2 f := ne_of_lt hb
        have hbL : b ≠ rL f := by
          intro h; subst h; exact absurd (Fin.le_last (r2 f)) (not_le.2 hb)
        simp only [dol, hb2, hbL, ite_true, ite_false]
        rw [ad_ne _ hr2, ad_ne _ hbL]
        have := hgap2 b hb; omega
    · intro g hg he
      rw [← e1 (t + 1)] at he
      have := congrArg (fun c => ad c (rL f)) he
      simp only [ad_dn (hreml g hg).1] at this
      rw [ad_dn (by simp only [dol, hr2.symm, ite_true, ite_false, ad_self]; omega)] at this
      exact h7 (this ▸ hg)

/-- lower shadow, all tokens resting -/
theorem rest_dn {k M : ℕ} {X Y G : Finset (Fin (f + 3) → ℕ)}
    (hG : G ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) (hGX : Disjoint G X) (hM : #G ≤ M)
    (hsm : ∀ G' ⊆ srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ), #G' ≤ M →
      #G' ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G'))
    (hrest : ∀ y' ∈ Y, ad y' (rL f) ∈ X)
    (hgap : ∀ y' ∈ Y, y' (r1 f) + (3 * M + 1) ≤ y' (rL f)) :
    #G ≤ #(loS (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) G \ Y) := by
  obtain ⟨G1, G2, h1, h2, hc, h3, -, h5⟩ := shell hG hM Y hgap
  refine hc.le.trans ((Nat.add_le_add (hsm G1 (h1.trans hG) ((card_le_card h1).trans hM)) ?_).trans h5)
  have hG2 := h2.trans hG
  have hreml : ∀ g ∈ G2, rem g (rL f) := fun g hg =>
    remL (mem_srt.1 (hG2 hg)).2.2 (by have := h3 g hg; omega)
  have hT : Set.InjOn (fun g : Fin (f + 3) → ℕ => dn g (rL f)) G2 := by
    intro a ha b hb h
    have := congrArg (fun c => ad c (rL f)) h
    simpa [ad_dn (hreml a ha).1, ad_dn (hreml b hb).1] using this
  rw [← card_image_of_injOn hT]
  refine card_le_card fun b hb => ?_
  obtain ⟨g, hg, rfl⟩ := mem_image.1 hb
  refine mem_sdiff.2 ⟨dn_mem_loS hG2 hg (hreml g hg), fun h => ?_⟩
  have := hrest _ h
  rw [ad_dn (hreml g hg).1] at this
  exact disjoint_left.1 hGX (h2 hg) this

end StanleyLmn
