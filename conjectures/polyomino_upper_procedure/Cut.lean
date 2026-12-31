import conjectures.polyomino_upper_procedure.Shapes

/-! A connected set of size `D` can be cut in two connected parts in `D` ways, and what follows for the
generating functions `V k` of the polyominoes of size about `2 ^ k`. -/

namespace KlarnerRivest
open scoped ENNReal

theorem ds_adj {p u v : Cell} (h : Adj u v) : ds p v ≤ ds p u + 1 := by
  have := h.le; rw [abs_le, abs_le] at this; unfold ds; omega

theorem ds_tri (p u v : Cell) : ds p v ≤ ds p u + ds u v := by unfold ds; omega

section
open Classical

/-- The part of `Z` that is joined to `a`. -/
noncomputable def comp (Z : Finset Cell) (a : Cell) : Finset Cell := Z.filter fun b => Reach Z a b

theorem comp_sub (Z : Finset Cell) (a : Cell) : comp Z a ⊆ Z := Finset.filter_subset _ _

theorem comp_reach {Z : Finset Cell} {a b : Cell} (h : Reach Z a b) : Reach (comp Z a) a b := by
  induction h with
  | refl => exact .refl
  | tail h1 h2 ih => exact .tail ih ⟨h2.1, Finset.mem_filter.2 ⟨h2.2, .tail h1 h2⟩⟩

theorem self_comp {Z : Finset Cell} {a : Cell} (h : a ∈ Z) : a ∈ comp Z a := Finset.mem_filter.2 ⟨h, .refl⟩

theorem comp_adj {Z : Finset Cell} {a b c : Cell} (h : b ∈ comp Z a) (hc : c ∈ Z) (hbc : Adj b c) :
    c ∈ comp Z a := Finset.mem_filter.2 ⟨hc, .tail (Finset.mem_filter.1 h).2 ⟨hbc, hc⟩⟩

theorem comp_conn {Z : Finset Cell} {a : Cell} (h : a ∈ Z) : Connected (comp Z a) :=
  connected_of_reach (self_comp h) fun _ hb => comp_reach (Finset.mem_filter.1 hb).2

theorem cut {X : Finset Cell} (hX : Connected X) (hne : X.Nonempty) : ∃ A B : ℕ → Finset Cell,
    (∀ r < D X, Connected (A r) ∧ Connected (B r) ∧ (A r).Nonempty ∧ (B r).Nonempty ∧ A r ∪ B r = X ∧
      (A r).card + (B r).card = X.card ∧ r ≤ D (A r) ∧ D X ≤ D (B r) + r + 1) ∧
    ∀ r r', r < r' → r' < D X → A r ≠ A r' := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_ds hne
  let U : ℕ → Finset Cell := fun r => X.filter fun c => ds p c ≤ r
  let Z : ℕ → Finset Cell := fun r => comp (U r) p
  let B : ℕ → Finset Cell := fun r => comp (X \ Z r) q
  have hpU : ∀ r, p ∈ U r := fun r => Finset.mem_filter.2 ⟨hp, by simp [ds]⟩
  have hpZ : ∀ r, p ∈ Z r := fun r => self_comp (hpU r)
  have hZX : ∀ r, Z r ⊆ X := fun r => (comp_sub _ _).trans (Finset.filter_subset _ _)
  have hBX : ∀ r, B r ⊆ X \ Z r := fun r => comp_sub _ _
  have hZd : ∀ r, ∀ c ∈ Z r, ds p c ≤ r := fun r c hc => (Finset.mem_filter.1 (comp_sub _ _ hc)).2
  have hqZ : ∀ r < D X, q ∉ Z r := fun r hr h => by have := hZd r q h; omega
  have hqB : ∀ r < D X, q ∈ B r := fun r hr => self_comp (Finset.mem_sdiff.2 ⟨hq, hqZ r hr⟩)
  -- a cell of `Z r` at distance `r`
  have h3 : ∀ r < D X, ∃ z ∈ Z r, ds p z = r := by
    intro r hr
    have key : ∀ c, Reach X p c → c ∈ Z r ∨ ∃ z ∈ Z r, ds p z = r := by
      intro c hc
      induction hc with
      | refl => exact Or.inl (hpZ r)
      | @tail b c _ h2 ih =>
        rcases ih with h | h
        · by_cases hc : ds p c ≤ r
          · exact Or.inl (comp_adj h (Finset.mem_filter.2 ⟨h2.2, hc⟩) h2.1)
          · exact Or.inr ⟨b, h, by have := hZd r b h; have := ds_adj (p := p) h2.1; omega⟩
        · exact Or.inr h
    exact (key q (hX p hp q hq)).resolve_left (hqZ r hr)
  -- a cell of `B r` next to `Z r`
  have h4 : ∀ r < D X, ∃ z ∈ B r, ds p z = r + 1 ∧ ∃ c ∈ Z r, Adj c z := by
    intro r hr
    have key : ∀ c, Reach X q c → c ∈ B r ∨ ∃ z ∈ B r, ds p z = r + 1 ∧ ∃ c ∈ Z r, Adj c z := by
      intro c hc
      induction hc with
      | refl => exact Or.inl (hqB r hr)
      | @tail b c _ h2 ih =>
        rcases ih with h | h
        · by_cases hc : c ∈ Z r
          · refine Or.inr ⟨b, h, ?_, c, hc, h2.1.symm⟩
            have hb := Finset.mem_sdiff.1 (hBX r h)
            have h5 : ¬ ds p b ≤ r := fun h5 =>
              hb.2 (comp_adj hc (Finset.mem_filter.2 ⟨hb.1, h5⟩) h2.1.symm)
            have := hZd r c hc; have := ds_adj (p := p) h2.1.symm; omega
          · exact Or.inl (comp_adj h (Finset.mem_sdiff.2 ⟨h2.2, hc⟩) h2.1)
        · exact Or.inr h
    refine (key p (hX q hq p hp)).resolve_left fun h => ?_
    exact (Finset.mem_sdiff.1 (hBX r h)).2 (hpZ r)
  have hZA : ∀ r, Z r ⊆ X \ B r := fun r c hc =>
    Finset.mem_sdiff.2 ⟨hZX r hc, fun h => (Finset.mem_sdiff.1 (hBX r h)).2 hc⟩
  have hBX' : ∀ r, B r ⊆ X := fun r => (hBX r).trans Finset.sdiff_subset
  refine ⟨fun r => X \ B r, B, ?_, ?_⟩
  · intro r hr
    refine ⟨?_, comp_conn (Finset.mem_sdiff.2 ⟨hq, hqZ r hr⟩), ⟨p, hZA r (hpZ r)⟩, ⟨q, hqB r hr⟩,
      Finset.sdiff_union_of_subset (hBX' r), Finset.card_sdiff_add_card_eq_card (hBX' r), ?_, ?_⟩
    · have key : ∀ c, Reach X p c → c ∈ B r ∨ Reach (X \ B r) p c := by
        intro c hc
        induction hc with
        | refl => exact Or.inr .refl
        | @tail b c _ h2 ih =>
          by_cases hc : c ∈ B r
          · exact Or.inl hc
          · right
            rcases ih with h | h
            · have hcZ : c ∈ Z r := by
                by_contra hcZ
                exact hc (comp_adj h (Finset.mem_sdiff.2 ⟨h2.2, hcZ⟩) h2.1)
              exact Reach.mono (hZA r) (comp_reach (Finset.mem_filter.1 hcZ).2)
            · exact .tail h ⟨h2.1, Finset.mem_sdiff.2 ⟨h2.2, hc⟩⟩
      refine connected_of_reach (hZA r (hpZ r)) fun c hc => ?_
      rw [Finset.mem_sdiff] at hc
      exact (key c (hX p hp c hc.1)).resolve_left hc.2
    · obtain ⟨z, hz, h⟩ := h3 r hr
      exact h.symm.le.trans (ds_le (hZA r (hpZ r)) (hZA r hz))
    · obtain ⟨z, hz, h, -⟩ := h4 r hr
      have := ds_tri p z q
      have := ds_le hz (hqB r hr)
      omega
  · intro r r' h1 h2 e
    obtain ⟨z, hz, h, c, hc, hcz⟩ := h4 r (by omega)
    have hzX := hBX' r hz
    have hcZ : c ∈ Z r' := by
      have hU : U r ⊆ U r' := fun x hx => by
        have := Finset.mem_filter.1 hx
        exact Finset.mem_filter.2 ⟨this.1, by omega⟩
      have := Finset.mem_filter.1 hc
      exact Finset.mem_filter.2 ⟨hU this.1, Reach.mono hU this.2⟩
    have hzZ : z ∈ Z r' := comp_adj hcZ (Finset.mem_filter.2 ⟨hzX, by omega⟩) hcz
    have := hZA r' hzZ
    simp only at e
    rw [← e, Finset.mem_sdiff] at this
    exact this.2 hz

end

/-- The generating function of the placed polyominoes of size between `2 ^ k` and `2 ^ (k + 1)`. -/
noncomputable def Sg (k : ℕ) (y : ℝ≥0∞) : ℝ≥0∞ := ∑ X ∈ ClF k, y ^ X.card

noncomputable def V (k : ℕ) (y : ℝ≥0∞) : ℝ≥0∞ := 2 ^ k * Sg k y

theorem sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ≥0∞) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]; exact le_self_add

theorem cut_sum (j : ℕ) (y : ℝ≥0∞) :
    2 ^ j * Sg (j + 2) y ≤ 256 * 4 ^ j * (Sg j y + Sg (j + 1) y + Sg (j + 2) y) ^ 2 := by
  classical
  choose! A B hAB hne using fun X (h : Connected X ∧ X.Nonempty) => cut h.1 h.2
  choose! nu hnu using fun X (h : Connected X ∧ X.Nonempty) => exists_placed h.1 h.2
  let N : Finset Cell → Finset Cell := fun X => tr (-nu X) X
  let U := ClF j ∪ ClF (j + 1) ∪ ClF (j + 2)
  let M : ℤ := 2 ^ (j + 3)
  let Bx : Finset Cell := Finset.Ioo (-M) M ×ˢ Finset.Ioo (-M) M
  let I := ClF (j + 2) ×ˢ Finset.Ico (2 ^ j) (2 ^ (j + 1))
  let f : Finset Cell × ℕ → (Finset Cell × Finset Cell) × Cell := fun p =>
    ((N (A p.1 p.2), N (B p.1 p.2)), nu (B p.1 p.2) - nu (A p.1 p.2))
  have p1 : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have p2 : (2 : ℕ) ^ (j + 2) = 4 * 2 ^ j := by ring
  have p3 : (2 : ℕ) ^ (j + 2 + 1) = 8 * 2 ^ j := by ring
  have hI : ∀ p ∈ I, Placed p.1 ∧ 4 * 2 ^ j ≤ D p.1 ∧ D p.1 < 8 * 2 ^ j ∧ 2 ^ j ≤ p.2 ∧ p.2 < 2 * 2 ^ j := by
    intro p hp
    simp only [I, Finset.mem_product, mem_ClF, Finset.mem_Ico, p1, p2, p3] at hp
    tauto
  have hU : ∀ X, Connected X → X.Nonempty → 2 ^ j ≤ D X → D X < 8 * 2 ^ j → N X ∈ U := by
    intro X h1 h2 h3 h4
    have h5 := (hnu X ⟨h1, h2⟩).2
    have h6 : D (N X) = D X := D_tr _
    simp only [U, Finset.mem_union, mem_ClF, p1, p2, p3]
    rw [h6]
    rcases lt_or_ge (D X) (2 * 2 ^ j) with h | h
    · exact Or.inl (Or.inl ⟨h5, h3, h⟩)
    · rcases lt_or_ge (D X) (4 * 2 ^ j) with h' | h'
      · exact Or.inl (Or.inr ⟨h5, h, h'⟩)
      · exact Or.inr ⟨h5, h', h4⟩
  have hf : ∀ p ∈ I, f p ∈ (U ×ˢ U) ×ˢ Bx := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI p hp
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hAB p.1 ⟨h1.1, h1.nonempty⟩ p.2 (by omega)
    have sA : A p.1 p.2 ⊆ p.1 := Finset.subset_union_left.trans (le_of_eq c5)
    have sB : B p.1 p.2 ⊆ p.1 := Finset.subset_union_right.trans (le_of_eq c5)
    have dA := D_mono sA
    have dB := D_mono sB
    refine Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hU _ c1 c3 (by omega) (by omega),
      hU _ c2 c4 (by omega) (by omega)⟩, ?_⟩
    have e := ds_le (sB (hnu _ ⟨c2, c4⟩).1) (sA (hnu _ ⟨c1, c3⟩).1)
    have hM : M = 8 * 2 ^ j := by simp only [M]; ring
    have h3' : (D p.1 : ℤ) < 8 * 2 ^ j := by exact_mod_cast h3
    simp only [ds] at e
    simp only [Bx, f, Finset.mem_product, Finset.mem_Ioo, Prod.fst_sub, Prod.snd_sub, hM]
    omega
  have hinj : Set.InjOn f I := by
    rintro ⟨X, r⟩ hp ⟨X', r'⟩ hp' e
    obtain ⟨h1, h2, h3, h4, h5⟩ := hI _ hp
    obtain ⟨h1', h2', h3', h4', h5'⟩ := hI _ hp'
    simp only at h1 h2 h3 h4 h5 h1' h2' h3' h4' h5'
    have cc := hAB X ⟨h1.1, h1.nonempty⟩ r (by omega)
    have cc' := hAB X' ⟨h1'.1, h1'.nonempty⟩ r' (by omega)
    simp only [f, N, Prod.mk.injEq] at e
    obtain ⟨⟨e1, e2⟩, e3⟩ := e
    set a := nu (A X r)
    set b := nu (B X r)
    set a' := nu (A X' r')
    set b' := nu (B X' r')
    have g1 : A X r = tr (a - a') (A X' r') := by
      have := congrArg (tr a) e1
      rw [tr_tr, tr_tr] at this
      simpa [tr, sub_eq_add_neg] using this
    have g2 : B X r = tr (a - a') (B X' r') := by
      have := congrArg (tr b) e2
      rw [tr_tr, tr_tr] at this
      have e4 : b + -b' = a - a' := by
        have : b - b' = a - a' := by rw [sub_eq_sub_iff_add_eq_add] at e3 ⊢; rw [e3]; abel
        rw [← this]; abel
      rw [e4] at this
      simpa [tr] using this
    have g3 : X = tr (a - a') X' := by
      rw [← cc.2.2.2.2.1, ← cc'.2.2.2.2.1, tr_union, g1, g2]
    have g4 := placed_unique h1' (g3 ▸ h1)
    have g5 : X = X' := by rw [g3, g4]; simp [tr]
    subst g5
    have g6 : A X r = A X r' := by rw [g1, g4]; simp [tr]
    have := hne X ⟨h1.1, h1.nonempty⟩
    rcases lt_trichotomy r r' with h | h | h
    · exact absurd g6 (this r r' h (by omega))
    · rw [h]
    · exact absurd g6.symm (this r' r h (by omega))
  have hBx : (Bx.card : ℝ≥0∞) ≤ 256 * 4 ^ j := by
    have hM : M = 8 * 2 ^ j := by simp only [M]; ring
    have : Bx.card ≤ (16 * 2 ^ j) * (16 * 2 ^ j) := by
      rw [Finset.card_product, Int.card_Ioo, hM]
      have : (8 * 2 ^ j - -(8 * 2 ^ j) - 1 : ℤ).toNat ≤ 16 * 2 ^ j := by
        rw [Int.toNat_le]; push_cast; omega
      exact Nat.mul_le_mul this this
    calc (Bx.card : ℝ≥0∞) ≤ (((16 * 2 ^ j) * (16 * 2 ^ j) : ℕ) : ℝ≥0∞) := by exact_mod_cast this
      _ = _ := by push_cast; rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_pow]; ring
  calc 2 ^ j * Sg (j + 2) y = ∑ p ∈ I, y ^ p.1.card := by
        rw [Finset.sum_product, Sg, Finset.mul_sum]
        refine Finset.sum_congr rfl fun X _ => ?_
        dsimp only
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        congr 1
        rw [show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by omega]; push_cast; rfl
    _ = ∑ p ∈ I, y ^ (f p).1.1.card * y ^ (f p).1.2.card := by
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨h1, h2, h3, h4, h5⟩ := hI p hp
        rw [← pow_add, ← (hAB p.1 ⟨h1.1, h1.nonempty⟩ p.2 (by omega)).2.2.2.2.2.1]
        simp only [f, N, card_tr]
    _ = ∑ z ∈ I.image f, y ^ z.1.1.card * y ^ z.1.2.card :=
        (Finset.sum_image (f := fun z : (Finset Cell × Finset Cell) × Cell => y ^ z.1.1.card * y ^ z.1.2.card) hinj).symm
    _ ≤ ∑ z ∈ (U ×ˢ U) ×ˢ Bx, y ^ z.1.1.card * y ^ z.1.2.card :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 hf)
    _ = Bx.card * (∑ X ∈ U, y ^ X.card) ^ 2 := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_product, sq, Finset.sum_mul_sum]
    _ ≤ 256 * 4 ^ j * (Sg j y + Sg (j + 1) y + Sg (j + 2) y) ^ 2 := by
        refine mul_le_mul' hBx (pow_le_pow_left₀ zero_le ?_ 2)
        exact (sum_union_le _ _ _).trans (add_le_add (sum_union_le _ _ _) le_rfl)

/-- **The recursion.** -/
theorem V_le (j : ℕ) (y : ℝ≥0∞) : V (j + 2) y ≤ 1024 * (V j y + V (j + 1) y + V (j + 2) y) ^ 2 := by
  have h := cut_sum j y
  calc V (j + 2) y = 4 * (2 ^ j * Sg (j + 2) y) := by rw [V, pow_add]; ring
    _ ≤ 4 * (256 * 4 ^ j * (Sg j y + Sg (j + 1) y + Sg (j + 2) y) ^ 2) := mul_le_mul_right h _
    _ = 1024 * (2 ^ j * (Sg j y + Sg (j + 1) y + Sg (j + 2) y)) ^ 2 := by
        rw [show (4 : ℝ≥0∞) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]; ring
    _ ≤ _ := by
        refine mul_le_mul_right (pow_le_pow_left₀ zero_le ?_ 2) _
        rw [mul_add, mul_add]
        refine add_le_add (add_le_add le_rfl ?_) ?_
        · exact mul_le_mul_left (pow_le_pow_right₀ (by norm_num) (by omega)) _
        · exact mul_le_mul_left (pow_le_pow_right₀ (by norm_num) (by omega)) _

end KlarnerRivest
