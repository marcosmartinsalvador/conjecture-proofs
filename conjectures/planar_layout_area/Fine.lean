import conjectures.planar_layout_area.Line

/-! Partitions of a rectangle in rectangles; cutting until all parts are small. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0}

/-- `F` is a partition of the set `Z` of cells in rectangles -/
structure Part (Z : Finset Cell) (F : Finset Rct) : Prop where
  un : F.biUnion Rct.cells = Z
  dj : ∀ S ∈ F, ∀ S' ∈ F, S ≠ S' → Disjoint S.cells S'.cells
  ne : ∀ S ∈ F, S.x0 < S.x1 ∧ S.y0 < S.y1

theorem Rct.ne_cells {T : Rct} (h : T.x0 < T.x1 ∧ T.y0 < T.y1) : (T.x0, T.y0) ∈ T.cells := Rct.mem_cells.2 ⟨⟨le_rfl, h.1⟩, le_rfl, h.2⟩

theorem Part.single {T : Rct} (h : T.x0 < T.x1 ∧ T.y0 < T.y1) : Part T.cells {T} := by
  refine ⟨by simp, ?_, ?_⟩
  · intro S hS S' hS' hn; rw [Finset.mem_singleton] at hS hS'; exact absurd (hS.trans hS'.symm) hn
  · intro S hS; rw [Finset.mem_singleton] at hS; rwa [hS]

theorem Part.sub {Z : Finset Cell} {F : Finset Rct} (h : Part Z F) {S : Rct} (hS : S ∈ F) : S.cells ⊆ Z := by
  rw [← h.un]; exact Finset.subset_biUnion_of_mem _ hS

theorem Part.fdisj {Z1 Z2 : Finset Cell} {F1 F2 : Finset Rct} (h1 : Part Z1 F1) (h2 : Part Z2 F2) (h : Disjoint Z1 Z2) : Disjoint F1 F2 := by
  rw [Finset.disjoint_left]; intro S a b
  exact Finset.disjoint_left.1 h (h1.sub a (Rct.ne_cells (h1.ne S a))) (h2.sub b (Rct.ne_cells (h1.ne S a)))

theorem Part.join {Z1 Z2 : Finset Cell} {F1 F2 : Finset Rct} (h1 : Part Z1 F1) (h2 : Part Z2 F2) (h : Disjoint Z1 Z2) : Part (Z1 ∪ Z2) (F1 ∪ F2) := by
  refine ⟨by rw [Finset.union_biUnion, h1.un, h2.un], ?_, ?_⟩
  · intro S hS S' hS' hn
    rcases Finset.mem_union.1 hS with a | a <;> rcases Finset.mem_union.1 hS' with b | b
    · exact h1.dj S a S' b hn
    · exact Finset.disjoint_of_subset_left (h1.sub a) (Finset.disjoint_of_subset_right (h2.sub b) h)
    · exact Finset.disjoint_of_subset_left (h2.sub a) (Finset.disjoint_of_subset_right (h1.sub b) h.symm)
    · exact h2.dj S a S' b hn
  · intro S hS
    rcases Finset.mem_union.1 hS with a | a
    · exact h1.ne S a
    · exact h2.ne S a

theorem Part.sum {Z : Finset Cell} {F : Finset Rct} (h : Part Z F) (f : Cell → ℝ) : ∑ S ∈ F, ∑ x ∈ S.cells, f x = ∑ x ∈ Z, f x := by
  rw [← h.un, Finset.sum_biUnion]
  intro S hS S' hS' hn; exact h.dj S hS S' hS' hn

theorem Rct.card_cells' {T : Rct} (h : T.x0 < T.x1 ∧ T.y0 < T.y1) : (T.cells.card : ℝ) = T.ar := by
  have h1 : ((T.x1 - T.x0).toNat : ℝ) = T.x1 - T.x0 := by
    have : ((T.x1 - T.x0).toNat : ℤ) = T.x1 - T.x0 := Int.toNat_of_nonneg (by linarith [h.1])
    exact_mod_cast this
  have h2 : ((T.y1 - T.y0).toNat : ℝ) = T.y1 - T.y0 := by
    have : ((T.y1 - T.y0).toNat : ℤ) = T.y1 - T.y0 := Int.toNat_of_nonneg (by linarith [h.2])
    exact_mod_cast this
  rw [cells, Finset.card_product, Int.card_Ico, Int.card_Ico]; push_cast; rw [h1, h2]; rfl

theorem Rct.side_pos {T : Rct} (h : T.x0 < T.x1 ∧ T.y0 < T.y1) : 1 ≤ T.wd ∧ 1 ≤ T.ht := by
  have h1 : (T.x0 : ℝ) + 1 ≤ T.x1 := by exact_mod_cast h.1
  have h2 : (T.y0 : ℝ) + 1 ≤ T.y1 := by exact_mod_cast h.2
  unfold wd ht; constructor <;> linarith

theorem Rct.ar_pos' {T : Rct} (h : T.x0 < T.x1 ∧ T.y0 < T.y1) : 1 ≤ T.ar := by
  obtain ⟨a, b⟩ := T.side_pos h; unfold ar; nlinarith

theorem Rct.lg_ge {T : Rct} (h : T.x0 < T.x1 ∧ T.y0 < T.y1) {t : ℝ} (ht : t ^ 2 ≤ T.ar) : t ≤ T.lg := by
  obtain ⟨a, b⟩ := T.side_pos h
  by_contra hh
  have hh := not_le.1 hh
  have h1 : T.wd < t := (le_max_left _ _).trans_lt hh
  have h2 : T.ht < t := (le_max_right _ _).trans_lt hh
  have : T.wd * T.ht < t * t := mul_lt_mul'' h1 h2 (by linarith) (by linarith)
  unfold ar at ht; nlinarith

theorem Rct.lg_le {T : Rct} (h : T.Ok) {t : ℝ} (ht : T.ar ≤ t ^ 2) (h0 : 0 ≤ t) : T.lg ≤ 2 * t := by
  have a := h.wd_le; have b := h.ht_le; have c := h.wd_pos; have d := h.ht_pos
  unfold ar at ht
  refine max_le ?_ ?_ <;> refine le_of_sq_le_sq ?_ (by linarith) <;> nlinarith

/-- a thin rectangle has a large area -/
theorem Rct.thin {T : Rct} (hn : T.x0 < T.x1 ∧ T.y0 < T.y1) (h : ¬ T.Ok) {d : ℝ} (hd : 0 ≤ d) (h1 : d ≤ T.wd) (h2 : d ≤ T.ht) : 3 * d ^ 2 < T.ar := by
  have : 3 * T.ht < T.wd ∨ 3 * T.wd < T.ht := by
    by_contra hh
    push_neg at hh
    apply h
    refine ⟨hn.1, hn.2, ?_, ?_⟩
    · have : ((T.x1 - T.x0 : ℤ) : ℝ) ≤ ((3 * (T.y1 - T.y0) : ℤ) : ℝ) := by push_cast; exact hh.1
      exact_mod_cast this
    · have : ((T.y1 - T.y0 : ℤ) : ℝ) ≤ ((3 * (T.x1 - T.x0) : ℤ) : ℝ) := by push_cast; exact hh.2
      exact_mod_cast this
  obtain ⟨a, b⟩ := T.side_pos hn
  unfold ar
  rcases this with k | k <;> nlinarith

/-- **Cut until all parts are small.** -/
theorem fine0 (hC : 0 ≤ C0) {t z d : ℝ} (ht : 12 ≤ t) (n : ℕ) : ∀ T : Rct, T.cells.card ≤ n → T.x0 < T.x1 ∧ T.y0 < T.y1 → C0 * (4 * P.s T.cells / t + 1) ≤ z → (T.Ok ∨ (d ≤ T.wd ∧ d ≤ T.ht)) →
    ∃ F, Part T.cells F ∧ (∀ S ∈ F, S.ar ≤ t ^ 2 ∧ (S.Ok ∨ (d ≤ S.wd ∧ d ≤ S.ht))) ∧ ∑ S ∈ F, (P.X S.cells : ℝ) ≤ P.X T.cells + 2 * (F.card - 1) * z ∧ (F.card : ℝ) ≤ max 1 (3 * T.ar / t ^ 2) := by
  have t2 : 0 < t ^ 2 := by positivity
  induction n with
  | zero =>
    intro T h hn
    exact absurd (Finset.card_pos.2 ⟨_, Rct.ne_cells hn⟩) (by omega)
  | succ n ih =>
    intro T h hn hz hO
    rcases le_or_gt T.ar (t ^ 2) with hA | hA
    · refine ⟨{T}, Part.single hn, ?_, by simp, by simp⟩
      intro S hS; rw [Finset.mem_singleton] at hS; rw [hS]; exact ⟨hA, hO⟩
    · have hlg := Rct.lg_ge hn hA.le
      obtain ⟨T1, T2, H⟩ := cut_any (P := P) hC hn.1 hn.2 (ht.trans hlg)
      have c1 : T1.cells.card + T2.cells.card = T.cells.card := by rw [← H.cl, Finset.card_union_of_disjoint H.dj]
      have p1 := Finset.card_pos.2 ⟨_, Rct.ne_cells H.ne1⟩
      have p2 := Finset.card_pos.2 ⟨_, Rct.ne_cells H.ne2⟩
      have hz' : C0 * (4 * P.s T.cells / T.lg + 1) ≤ z := by
        refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC) hz
        exact div_le_div_of_nonneg_left (by have := P.s_nonneg T.cells; positivity) (by linarith) hlg
      have mono : ∀ S : Rct, S.cells ⊆ T.cells → C0 * (4 * P.s S.cells / t + 1) ≤ z := by
        intro S hS
        refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC) hz
        exact div_le_div_of_nonneg_right (by linarith [P.s_mono hS]) (by linarith)
      have hsh : (T1.Ok ∨ (d ≤ T1.wd ∧ d ≤ T1.ht)) ∧ (T2.Ok ∨ (d ≤ T2.wd ∧ d ≤ T2.ht)) := by
        rcases hO with hO | hO
        · exact ⟨Or.inl (H.ok hO).1, Or.inl (H.ok hO).2⟩
        · exact H.sh d hO.1 hO.2
      obtain ⟨F1, a1, a2, a3, a4⟩ := ih T1 (by omega) H.ne1 (mono T1 (by rw [← H.cl]; exact Finset.subset_union_left)) hsh.1
      obtain ⟨F2, b1, b2, b3, b4⟩ := ih T2 (by omega) H.ne2 (mono T2 (by rw [← H.cl]; exact Finset.subset_union_right)) hsh.2
      have hF := a1.fdisj b1 H.dj
      have hc : ((F1 ∪ F2).card : ℝ) = F1.card + F2.card := by rw [Finset.card_union_of_disjoint hF]; push_cast; rfl
      refine ⟨F1 ∪ F2, by rw [← H.cl]; exact a1.join b1 H.dj, ?_, ?_, ?_⟩
      · intro S hS
        rcases Finset.mem_union.1 hS with h | h
        · exact a2 S h
        · exact b2 S h
      · rw [Finset.sum_union hF, hc]
        have := H.X
        nlinarith
      · rw [hc]
        have e1 : 1 ≤ 3 * T1.ar / t ^ 2 := by rw [le_div_iff₀ t2]; linarith [H.ar, H.ar2]
        have e2 : 1 ≤ 3 * T2.ar / t ^ 2 := by rw [le_div_iff₀ t2]; linarith [H.ar, H.ar1]
        rw [max_eq_right e1] at a4; rw [max_eq_right e2] at b4
        refine le_trans (add_le_add a4 b4) (le_trans (le_of_eq ?_) (le_max_right _ _))
        rw [← H.ar]; ring

/-- all parts are small rectangles with a good ratio -/
theorem fine (hC : 0 ≤ C0) {t : ℝ} (ht : 12 ≤ t) {T : Rct} (hn : T.x0 < T.x1 ∧ T.y0 < T.y1) (hO : T.Ok ∨ ∃ d, 0 ≤ d ∧ d ≤ T.wd ∧ d ≤ T.ht ∧ t ^ 2 ≤ 3 * d ^ 2) :
    ∃ F, Part T.cells F ∧ (∀ S ∈ F, S.ar ≤ t ^ 2 ∧ S.Ok) ∧ ∑ S ∈ F, (P.X S.cells : ℝ) ≤ P.X T.cells + 2 * (F.card - 1) * (C0 * (4 * P.s T.cells / t + 1)) ∧ (F.card : ℝ) ≤ max 1 (3 * T.ar / t ^ 2) := by
  rcases hO with hO | ⟨d, d0, d1, d2, d3⟩
  · obtain ⟨F, a1, a2, a3, a4⟩ := fine0 (P := P) hC (d := 2 * t) ht _ T le_rfl hn le_rfl (Or.inl hO)
    refine ⟨F, a1, fun S hS => ⟨(a2 S hS).1, (a2 S hS).2.resolve_right fun h => ?_⟩, a3, a4⟩
    have h1 : (2 * t) * (2 * t) ≤ S.wd * S.ht := mul_le_mul h.1 h.2 (by linarith) (by linarith [h.1])
    have h2 : S.wd * S.ht ≤ t ^ 2 := (a2 S hS).1
    nlinarith
  · obtain ⟨F, a1, a2, a3, a4⟩ := fine0 (P := P) hC (d := d) ht _ T le_rfl hn le_rfl (Or.inr ⟨d1, d2⟩)
    refine ⟨F, a1, fun S hS => ⟨(a2 S hS).1, ?_⟩, a3, a4⟩
    by_contra hh
    have := Rct.thin (a1.ne S hS) hh d0 ((a2 S hS).2.resolve_left hh).1 ((a2 S hS).2.resolve_left hh).2
    linarith [(a2 S hS).1]

end PlanarLayout
