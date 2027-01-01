import conjectures.almost_disjoint_triangles.Key

/-! # Two triangles of the family that share at most one corner -/

namespace AlmostDisjoint

open Finset

variable {q : ℝ} {L : ℕ}

/-- the two triangles share the corner `v` -/
theorem share_one {A B : Finset ℕ} {c : ℕ → ℝ} (hA3 : A.card = 3) (hB3 : B.card = 3)
    {v : ℕ} (hv : A ∩ B = {v}) (hS : Ok L (A ∪ B)) (hq : 24 * (L : ℝ) < q) (hL : L % 2 = 0)
    (gA : Good L (∑ x ∈ A, x)) (gB : Good L (∑ x ∈ B, x)) (hc : Dep q L (A ∪ B) c)
    (hp : ∀ x ∈ A, x ∉ B → 0 ≤ c x) (hn : ∀ x ∈ B, x ∉ A → c x ≤ 0) :
    ∀ x ∈ A ∪ B, c x = 0 := by
  have h5 : (A ∪ B).card = 5 := by
    have := card_union_add_card_inter A B
    rw [hv, card_singleton] at this
    omega
  have vA : v ∈ A := (mem_inter.1 (hv ▸ mem_singleton_self v)).1
  have vB : v ∈ B := (mem_inter.1 (hv ▸ mem_singleton_self v)).2
  have only : ∀ x ∈ A, x ∈ B → x = v := fun x h1 h2 => by
    have := mem_inter.2 ⟨h1, h2⟩
    rw [hv] at this
    exact mem_singleton.1 this
  by_cases h0 : ∃ x ∈ A ∪ B, c x = 0
  · obtain ⟨x, hx, hx0⟩ := h0
    exact dep5_zero h5 hS hq hL hc hx hx0
  · push Not at h0
    exfalso
    have pA : ∀ x ∈ A, x ∉ B → 0 < c x := fun x h1 h2 =>
      lt_of_le_of_ne (hp x h1 h2) (h0 x (mem_union_left B h1)).symm
    have nB : ∀ x ∈ B, x ∉ A → c x < 0 := fun x h1 h2 =>
      lt_of_le_of_ne (hn x h1 h2) (h0 x (mem_union_right A h1))
    rcases lt_or_gt_of_ne (h0 v (mem_union_left B vA)) with hv0 | hv0
    · refine key5 h5 hS hq hL hc.neg subset_union_right hB3 gB (fun x hx => ?_) fun x hx hxB => ?_
      · by_cases hxA : x ∈ A
        · rw [only x hxA hx]; linarith
        · have := nB x hx hxA; linarith
      · have := pA x ((mem_union.1 hx).resolve_right hxB) hxB; linarith
    · refine key5 h5 hS hq hL hc subset_union_left hA3 gA (fun x hx => ?_) fun x hx hxA => ?_
      · by_cases hxB : x ∈ B
        · rw [only x hx hxB]; exact hv0
        · exact pA x hx hxB
      · exact nB x ((mem_union.1 hx).resolve_left hxA) hxA

/-- Moving along a second dependence until one more coefficient vanishes. -/
theorem slide {S : Finset ℕ} {f g : ℕ → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) (hg : ∃ x ∈ S, g x < 0) :
    ∃ t : ℝ, (∀ x ∈ S, 0 ≤ f x + t * g x) ∧ ∃ x ∈ S, g x < 0 ∧ f x + t * g x = 0 := by
  obtain ⟨y, hy, hy0⟩ := hg
  obtain ⟨z, hz, hmin⟩ := (S.filter fun x => g x < 0).exists_min_image (fun x => f x / -g x)
    ⟨y, mem_filter.2 ⟨hy, hy0⟩⟩
  rw [mem_filter] at hz
  have hz0 : 0 < -g z := by linarith [hz.2]
  refine ⟨f z / -g z, fun x hx => ?_, z, hz.1, hz.2, ?_⟩
  · rcases lt_or_ge (g x) 0 with h | h
    · have h1 := hmin x (mem_filter.2 ⟨hx, h⟩)
      have h2 : 0 < -g x := by linarith
      have h3 : f z / -g z * -g x ≤ f x := (le_div_iff₀ h2).1 h1
      linarith
    · have := mul_nonneg (div_nonneg (hf z hz.1) hz0.le) h
      linarith [hf x hx]
  · have h := hz0.ne'
    have : f z / -g z * -g z = f z := div_mul_cancel₀ _ h
    linarith

/-- the two triangles have no common corner -/
theorem share_none {A B : Finset ℕ} {c : ℕ → ℝ} (hA3 : A.card = 3) (hB3 : B.card = 3)
    (hv : Disjoint A B) (hS : Ok L (A ∪ B)) (hq : 24 * (L : ℝ) < q) (hL : L % 2 = 0)
    (gA : Good L (∑ x ∈ A, x)) (gB : Good L (∑ x ∈ B, x)) (hc : Dep q L (A ∪ B) c)
    (hp : ∀ x ∈ A, 0 ≤ c x) (hn : ∀ x ∈ B, c x ≤ 0) : ∀ x ∈ A ∪ B, c x = 0 := by
  have h6 : (A ∪ B).card = 6 := by rw [card_union_of_disjoint hv, hA3, hB3]
  have nAB : ∀ x ∈ A, x ∉ B := fun _ h => disjoint_left.1 hv h
  by_contra hne
  push Not at hne
  obtain ⟨x, hx, hx0⟩ := hne
  have h5 : ((A ∪ B).erase x).card = 5 := by rw [card_erase_of_mem hx, h6]
  obtain ⟨m, hm, hm0⟩ := exists_dep5 h5 (fun y hy => hS y (mem_of_mem_erase hy)) hq hL
  let m' : ℕ → ℝ := fun y => if y = x then 0 else m y
  have hm' : Dep q L (A ∪ B) m' := by
    have : Dep q L ((A ∪ B).erase x) m' := by
      have e : ∀ y ∈ (A ∪ B).erase x, m' y = m y := fun y hy => by
        simp [m', ne_of_mem_erase hy]
      constructor
      · rw [sum_congr rfl e]; exact hm.one
      · rw [sum_congr rfl fun y hy => by rw [e y hy]]; exact hm.idx
      · rw [sum_congr rfl fun y hy => by rw [e y hy]]; exact hm.fst
      · rw [sum_congr rfl fun y hy => by rw [e y hy]]; exact hm.snd
    refine this.mono (erase_subset _ _) fun y hy hy' => ?_
    have : y = x := by
      by_contra h
      exact hy' (mem_erase.2 ⟨h, hy⟩)
    simp [m', this]
  have hm'x : m' x = 0 := by simp [m']
  have hm'0 : ∀ y ∈ A ∪ B, y ≠ x → m' y ≠ 0 := fun y hy h => by
    simpa [m', h] using hm0 y (mem_erase.2 ⟨h, hy⟩)
  let σ : ℕ → ℝ := fun y => if y ∈ A then 1 else -1
  have σA : ∀ y ∈ A, σ y = 1 := fun y hy => by simp [σ, hy]
  have σB : ∀ y ∈ B, σ y = -1 := fun y hy => by
    have : y ∉ A := fun h => nAB y h hy
    simp [σ, this]
  have σ2 : ∀ y, σ y * σ y = 1 := fun y => by by_cases h : y ∈ A <;> simp [σ, h]
  have hf : ∀ y ∈ A ∪ B, 0 ≤ σ y * c y := fun y hy => by
    rcases mem_union.1 hy with h | h
    · rw [σA y h, one_mul]; exact hp y h
    · rw [σB y h]; linarith [hn y h]
  -- a second dependence, with its sign chosen so that something decreases
  obtain ⟨d, hd, hdx, y, hy, hy0⟩ : ∃ d : ℕ → ℝ, Dep q L (A ∪ B) d ∧ d x = 0 ∧
      ∃ y ∈ A ∪ B, σ y * d y < 0 := by
    obtain ⟨y, hy⟩ : ((A ∪ B).erase x).Nonempty := by rw [← card_pos, h5]; norm_num
    have hyx := ne_of_mem_erase hy
    have hyS := mem_of_mem_erase hy
    have hne : σ y * m' y ≠ 0 := mul_ne_zero (fun h => by
      have := σ2 y; rw [h] at this; norm_num at this) (hm'0 y hyS hyx)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨m', hm', hm'x, y, hyS, h⟩
    · exact ⟨fun z => -m' z, hm'.neg, by simp [hm'x], y, hyS, by
        show σ y * -m' y < 0
        linarith⟩
  obtain ⟨t, ht, z, hz, hz0, hzt⟩ := slide (g := fun w => σ w * d w) hf ⟨y, hy, hy0⟩
  have hc' := hc.add hd t
  set c' : ℕ → ℝ := fun w => c w + t * d w with hc'def
  have hsig : ∀ w, σ w * c w + t * (σ w * d w) = σ w * c' w := fun w => by
    simp only [hc'def]; ring
  have hc'z : c' z = 0 := by
    rw [hsig] at hzt
    have : σ z ≠ 0 := fun h => by have := σ2 z; rw [h] at this; norm_num at this
    exact (mul_eq_zero.1 hzt).resolve_left this
  have hzx : z ≠ x := fun h => by rw [h, hdx, mul_zero] at hz0; exact lt_irrefl _ hz0
  have hc'x : c' x ≠ 0 := by simp only [hc'def, hdx, mul_zero, add_zero]; exact hx0
  have pA : ∀ w ∈ A, 0 ≤ c' w := fun w hw => by
    have := ht w (mem_union_left B hw)
    rw [hsig, σA w hw, one_mul] at this; exact this
  have nB : ∀ w ∈ B, c' w ≤ 0 := fun w hw => by
    have := ht w (mem_union_right A hw)
    rw [hsig, σB w hw] at this; linarith
  have hz5 : ((A ∪ B).erase z).card = 5 := by rw [card_erase_of_mem hz, h6]
  have hSz : Ok L ((A ∪ B).erase z) := fun w hw => hS w (mem_of_mem_erase hw)
  have hdz : Dep q L ((A ∪ B).erase z) c' := hc'.anti (erase_subset _ _) fun w hw hw' => by
    have : w = z := by
      by_contra h
      exact hw' (mem_erase.2 ⟨h, hw⟩)
    rw [this, hc'z]
  have nz : ∀ w ∈ (A ∪ B).erase z, c' w ≠ 0 := fun w hw h =>
    hc'x (dep5_zero hz5 hSz hq hL hdz hw h x (mem_erase.2 ⟨hzx.symm, hx⟩))
  rcases mem_union.1 hz with hzA | hzB
  · -- the corner `z` of `A` is gone: `B` is crossed
    have zB := nAB z hzA
    refine key5 hz5 hSz hq hL hdz.neg (A := B) (fun w hw => mem_erase.2
      ⟨fun h => zB (h ▸ hw), mem_union_right A hw⟩) hB3 gB (fun w hw => ?_) fun w hw hwB => ?_
    · have := lt_of_le_of_ne (nB w hw) (nz w (mem_erase.2
        ⟨fun h => zB (h ▸ hw), mem_union_right A hw⟩))
      linarith
    · have := lt_of_le_of_ne (pA w ((mem_union.1 (mem_of_mem_erase hw)).resolve_right hwB))
        (nz w hw).symm
      linarith
  · have zA : z ∉ A := fun h => nAB z h hzB
    refine key5 hz5 hSz hq hL hdz (A := A) (fun w hw => mem_erase.2
      ⟨fun h => zA (h ▸ hw), mem_union_left B hw⟩) hA3 gA (fun w hw => ?_) fun w hw hwA => ?_
    · exact lt_of_le_of_ne (pA w hw) (nz w (mem_erase.2
        ⟨fun h => zA (h ▸ hw), mem_union_left B hw⟩)).symm
    · exact lt_of_le_of_ne (nB w ((mem_union.1 (mem_of_mem_erase hw)).resolve_left hwA)) (nz w hw)

end AlmostDisjoint
