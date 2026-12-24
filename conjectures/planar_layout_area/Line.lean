import conjectures.planar_layout_area.Cells

/-! Good lines, and cutting a rectangle in two. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} (P : Pic G C0)

namespace Pic

/-- the steps from column `i` to column `i + 1` in the rows `b0 ≤ y < b1` -/
def vx (i b0 b1 : ℤ) : ℕ := (P.St.filter fun t => t.2.1.1 = i ∧ t.2.2.1 = i + 1 ∧ b0 ≤ t.2.1.2 ∧ t.2.1.2 < b1).card

/-- pigeonhole: a good line -/
theorem line (hC : 0 ≤ C0) {a1 a2 b0 b1 : ℤ} (ha : a1 < a2) (hb : b0 ≤ b1) : ∃ i, a1 ≤ i ∧ i < a2 ∧ (P.vx i b0 b1 : ℝ) ≤ C0 * (P.s (Finset.Ico a1 a2 ×ˢ Finset.Ico b0 b1) / (a2 - a1) + 1) := by
  have ne : (Finset.Ico a1 a2).Nonempty := Finset.nonempty_Ico.2 ha
  have hd : (0 : ℝ) < a2 - a1 := by have : (a1 : ℝ) < a2 := by exact_mod_cast ha
                                    linarith
  have e : ∑ i ∈ Finset.Ico a1 a2, ∑ y ∈ Finset.Ico b0 b1, P.w (i, y) ≤ ∑ i ∈ Finset.Ico a1 a2, P.s (Finset.Ico a1 a2 ×ˢ Finset.Ico b0 b1) / (a2 - a1) := by
    rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
    have : ((a2 - a1).toNat : ℝ) = a2 - a1 := by
      have : ((a2 - a1).toNat : ℤ) = a2 - a1 := Int.toNat_of_nonneg (by linarith)
      exact_mod_cast this
    rw [this, mul_div_cancel₀ _ hd.ne', s, Finset.sum_product]
  obtain ⟨i, hi, h⟩ := Finset.exists_le_of_sum_le ne e
  rw [Finset.mem_Ico] at hi
  exact ⟨i, hi.1, hi.2, (P.ver i b0 b1 hb).trans (mul_le_mul_of_nonneg_left (by linarith) hC)⟩

/-- the steps between two parts of a set are counted by the steps over the line -/
theorem X_cut {T : Rct} {a : ℤ} (h0 : T.x0 ≤ a) (h1 : a ≤ T.x1) :
    P.X (Rct.cells ⟨T.x0, a, T.y0, T.y1⟩) + P.X (Rct.cells ⟨a, T.x1, T.y0, T.y1⟩) ≤ P.X T.cells + 2 * P.vx (a - 1) T.y0 T.y1 := by
  set Z1 := Rct.cells ⟨T.x0, a, T.y0, T.y1⟩ with e1
  set Z2 := Rct.cells ⟨a, T.x1, T.y0, T.y1⟩ with e2
  have hd : Disjoint Z1 Z2 := by
    rw [Finset.disjoint_left]; intro x hx hx'
    rw [e1, Rct.mem_cells] at hx; rw [e2, Rct.mem_cells] at hx'
    have a1 := hx.1.2; have a2 := hx'.1.1; simp only at a1 a2; omega
  have hu : ∀ x, x ∈ T.cells ↔ x ∈ Z1 ∨ x ∈ Z2 := by
    intro x; rw [e1, e2, Rct.mem_cells, Rct.mem_cells, Rct.mem_cells]; simp only; omega
  let V := P.St.filter fun t => t.2.1.1 = a - 1 ∧ t.2.2.1 = a - 1 + 1 ∧ T.y0 ≤ t.2.1.2 ∧ t.2.1.2 < T.y1
  let V' := V.image fun t => (t.1, t.2.2, t.2.1)
  have hV' : V'.card ≤ V.card := Finset.card_image_le
  have s1 : (P.St.filter fun t => t.2.1 ∈ Z1 ∧ t.2.2 ∉ Z1) ⊆ (P.St.filter fun t => t.2.1 ∈ Z1 ∧ t.2.2 ∉ T.cells) ∪ V := by
    rintro ⟨e, x, y⟩ h
    simp only [Finset.mem_filter] at h
    obtain ⟨hS, h1, h2⟩ := h
    by_cases hy : y ∈ T.cells
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hS, ?_⟩)
      have h3 := ((hu y).1 hy).resolve_left h2
      have st := P.step _ _ _ hS
      rw [e1, Rct.mem_cells] at h1; rw [e2, Rct.mem_cells] at h3
      unfold GridStep at st; simp only at h1 h3 ⊢; omega
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hS, h1, hy⟩)
  have s2 : (P.St.filter fun t => t.2.1 ∈ Z2 ∧ t.2.2 ∉ Z2) ⊆ (P.St.filter fun t => t.2.1 ∈ Z2 ∧ t.2.2 ∉ T.cells) ∪ V' := by
    rintro ⟨e, x, y⟩ h
    simp only [Finset.mem_filter] at h
    obtain ⟨hS, h1, h2⟩ := h
    by_cases hy : y ∈ T.cells
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(e, y, x), Finset.mem_filter.2 ⟨P.symm _ _ _ hS, ?_⟩, rfl⟩)
      have h3 := ((hu y).1 hy).resolve_right h2
      have st := P.step _ _ _ hS
      rw [e2, Rct.mem_cells] at h1; rw [e1, Rct.mem_cells] at h3
      unfold GridStep at st; simp only at h1 h3 ⊢; omega
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hS, h1, hy⟩)
  have s3 : (P.St.filter fun t => t.2.1 ∈ Z1 ∧ t.2.2 ∉ T.cells).card + (P.St.filter fun t => t.2.1 ∈ Z2 ∧ t.2.2 ∉ T.cells).card ≤ P.X T.cells := by
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card fun t ht => ?_
      rcases Finset.mem_union.1 ht with h | h <;> rw [Finset.mem_filter] at h ⊢
      · exact ⟨h.1, (hu _).2 (Or.inl h.2.1), h.2.2⟩
      · exact ⟨h.1, (hu _).2 (Or.inr h.2.1), h.2.2⟩
    · rw [Finset.disjoint_left]; intro t ht ht'
      exact Finset.disjoint_left.1 hd (Finset.mem_filter.1 ht).2.1 (Finset.mem_filter.1 ht').2.1
  have c1 := (Finset.card_le_card s1).trans (Finset.card_union_le _ _)
  have c2 := (Finset.card_le_card s2).trans (Finset.card_union_le _ _)
  have : P.vx (a - 1) T.y0 T.y1 = V.card := rfl
  unfold X at s3 ⊢
  omega

end Pic

/-- `T` is cut in `T1` and `T2`, with at most `z` new steps on each side of the cut -/
structure Two (P : Pic G C0) (T T1 T2 : Rct) (z : ℝ) : Prop where
  cl : T1.cells ∪ T2.cells = T.cells
  dj : Disjoint T1.cells T2.cells
  ar1 : T1.ar ≤ 2 / 3 * T.ar
  ar2 : T2.ar ≤ 2 / 3 * T.ar
  ar : T1.ar + T2.ar = T.ar
  X : (P.X T1.cells : ℝ) + P.X T2.cells ≤ P.X T.cells + 2 * z
  ne1 : T1.x0 < T1.x1 ∧ T1.y0 < T1.y1
  ne2 : T2.x0 < T2.x1 ∧ T2.y0 < T2.y1
  ok : T.Ok → T1.Ok ∧ T2.Ok
  /-- without a good ratio, the shorter side is not cut -/
  sh : ∀ d : ℝ, d ≤ T.wd → d ≤ T.ht → (T1.Ok ∨ (d ≤ T1.wd ∧ d ≤ T1.ht)) ∧ (T2.Ok ∨ (d ≤ T2.wd ∧ d ≤ T2.ht))

variable {P}

theorem Rct.swap_swap (T : Rct) : T.swap.swap = T := rfl

theorem Rct.swap_ar (T : Rct) : T.swap.ar = T.ar := mul_comm _ _

theorem Two.swap {T T1 T2 : Rct} {z : ℝ} (h : Two P.swap T.swap T1 T2 z) : Two P T T1.swap T2.swap z := by
  have inv : ∀ Z : Finset Cell, (Z.image Prod.swap).image Prod.swap = Z := by intro Z; rw [Finset.image_image]; simp
  have hX : ∀ S : Rct, P.swap.X S.cells = P.X S.swap.cells := by
    intro S
    have := P.swap_X S.swap.cells
    rw [← this, ← Rct.swap_cells, Rct.swap_swap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨h.ne1.2, h.ne1.1⟩, ⟨h.ne2.2, h.ne2.1⟩, fun hT => ⟨((h.ok hT.swap).1).swap, ((h.ok hT.swap).2).swap⟩, ?_⟩
  · have := h.cl
    rw [Rct.swap_cells] at this
    rw [Rct.swap_cells, Rct.swap_cells, ← Finset.image_union, this, inv]
  · rw [Rct.swap_cells, Rct.swap_cells, Finset.disjoint_image Prod.swap_injective]; exact h.dj
  · simpa only [Rct.swap_ar] using h.ar1
  · simpa only [Rct.swap_ar] using h.ar2
  · simpa only [Rct.swap_ar] using h.ar
  · have := h.X; rw [hX, hX, hX] at this; exact this
  · intro d h1 h2
    obtain ⟨a, b⟩ := h.sh d h2 h1
    exact ⟨a.imp Rct.Ok.swap And.symm, b.imp Rct.Ok.swap And.symm⟩

/-- **Cut** across the longer side, in the middle third. -/
theorem cut_long (hC : 0 ≤ C0) {T : Rct} (hy : T.y0 < T.y1) (h12 : 12 ≤ T.x1 - T.x0) (hl : T.y1 - T.y0 ≤ T.x1 - T.x0) : ∃ T1 T2, Two P T T1 T2 (C0 * (4 * P.s T.cells / T.wd + 1)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = T.x1 - T.x0 := ⟨_, rfl⟩
  -- the middle third
  obtain ⟨m, hm⟩ : ∃ m, m = (n + 2) / 3 := ⟨_, rfl⟩
  have m1 : n ≤ 3 * m := by omega
  have m2 : 3 * m ≤ n + 2 := by omega
  have m3 : n ≤ 4 * (n - 2 * m + 1) := by omega
  obtain ⟨i, i1, i2, hi⟩ := P.line hC (a1 := T.x0 + m - 1) (a2 := T.x0 + n - m) (b0 := T.y0) (b1 := T.y1) (by omega) hy.le
  have hwd : T.wd = n := by rw [hn]; push_cast; rfl
  have n0 : (12 : ℝ) ≤ n := by exact_mod_cast hn ▸ h12
  have hb : (P.vx i T.y0 T.y1 : ℝ) ≤ C0 * (4 * P.s T.cells / T.wd + 1) := by
    refine hi.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC)
    have q : (n : ℝ) / 4 ≤ ((T.x0 + n - m : ℤ) : ℝ) - ((T.x0 + m - 1 : ℤ) : ℝ) := by
      have : (n : ℝ) ≤ 4 * (n - 2 * m + 1) := by exact_mod_cast m3
      push_cast; linarith
    have q2 : P.s (Finset.Ico (T.x0 + m - 1) (T.x0 + n - m) ×ˢ Finset.Ico T.y0 T.y1) ≤ P.s T.cells := by
      refine P.s_mono (Finset.product_subset_product_left (Finset.Ico_subset_Ico (by omega) (by omega)))
    calc _ ≤ P.s T.cells / (n / 4) := div_le_div₀ (P.s_nonneg _) q2 (by linarith) q
      _ = _ := by rw [hwd]; field_simp
  obtain ⟨a, ha⟩ : ∃ a, a = i + 1 := ⟨_, rfl⟩
  have e : i = a - 1 := by omega
  have hX := P.X_cut (T := T) (a := a) (by omega) (by omega)
  rw [← e] at hX
  have r1 : (m : ℝ) ≤ a - T.x0 := by have : m ≤ a - T.x0 := by omega
                                     exact_mod_cast this
  have r2 : (m : ℝ) ≤ T.x1 - a := by have : m ≤ T.x1 - a := by omega
                                     exact_mod_cast this
  have r3 : (n : ℝ) ≤ 3 * m := by exact_mod_cast m1
  have hh : 0 < T.ht := by unfold Rct.ht; have : (T.y0 : ℝ) < T.y1 := by exact_mod_cast hy
                           linarith
  have hwd' : (n : ℝ) = T.x1 - T.x0 := by rw [← hwd]; rfl
  refine ⟨⟨T.x0, a, T.y0, T.y1⟩, ⟨a, T.x1, T.y0, T.y1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨by simp only; omega, hy⟩, ⟨by simp only; omega, hy⟩, fun hT => ?_, fun d h1 h2 => ?_⟩
  · ext x; rw [Finset.mem_union, Rct.mem_cells, Rct.mem_cells, Rct.mem_cells]; simp only; omega
  · rw [Finset.disjoint_left]; intro x hx hx'
    rw [Rct.mem_cells] at hx hx'
    have a1 := hx.1.2; have a2 := hx'.1.1; simp only at a1 a2; omega
  · change ((a : ℝ) - T.x0) * T.ht ≤ 2 / 3 * (T.wd * T.ht)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by rw [hwd]; linarith) hh.le
  · change ((T.x1 : ℝ) - a) * T.ht ≤ 2 / 3 * (T.wd * T.ht)
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by rw [hwd]; linarith) hh.le
  · change ((a : ℝ) - T.x0) * T.ht + ((T.x1 : ℝ) - a) * T.ht = (T.x1 - T.x0) * T.ht
    ring
  · have : ((P.X (Rct.cells ⟨T.x0, a, T.y0, T.y1⟩) + P.X (Rct.cells ⟨a, T.x1, T.y0, T.y1⟩) : ℕ) : ℝ) ≤ ((P.X T.cells + 2 * P.vx i T.y0 T.y1 : ℕ) : ℝ) := by exact_mod_cast hX
    push_cast at this; linarith
  · obtain ⟨o1, o2, o3, o4⟩ := hT
    constructor <;> constructor <;> simp only <;> omega
  · have key : ∀ x0 x1 : ℤ, m ≤ x1 - x0 → x1 - x0 ≤ n → Rct.Ok ⟨x0, x1, T.y0, T.y1⟩ ∨ (d ≤ Rct.wd ⟨x0, x1, T.y0, T.y1⟩ ∧ d ≤ Rct.ht ⟨x0, x1, T.y0, T.y1⟩) := by
      intro x0 x1 k1 k2
      rcases le_or_gt (x1 - x0) (3 * (T.y1 - T.y0)) with k | k
      · left; constructor <;> simp only <;> omega
      · right
        refine ⟨h2.trans ?_, h2⟩
        change (T.y1 : ℝ) - T.y0 ≤ x1 - x0
        have : T.y1 - T.y0 ≤ x1 - x0 := by omega
        exact_mod_cast this
    exact ⟨key _ _ (by omega) (by omega), key _ _ (by omega) (by omega)⟩

/-- the longer side -/
def Rct.lg (T : Rct) : ℝ := max T.wd T.ht

theorem cut_any (hC : 0 ≤ C0) {T : Rct} (hx : T.x0 < T.x1) (hy : T.y0 < T.y1) (h : 12 ≤ T.lg) : ∃ T1 T2, Two P T T1 T2 (C0 * (4 * P.s T.cells / T.lg + 1)) := by
  rcases le_total (T.y1 - T.y0) (T.x1 - T.x0) with hl | hl
  · have e : T.lg = T.wd := max_eq_left (by unfold Rct.wd Rct.ht; exact_mod_cast hl)
    rw [e] at h ⊢
    exact cut_long hC hy (by unfold Rct.wd at h; exact_mod_cast h) hl
  · have e : T.lg = T.ht := max_eq_right (by unfold Rct.wd Rct.ht; exact_mod_cast hl)
    rw [e] at h ⊢
    obtain ⟨T1, T2, H⟩ := cut_long (P := P.swap) hC (T := T.swap) hx (by unfold Rct.ht at h; exact_mod_cast h) hl
    have := H.swap
    rw [Rct.swap_cells, P.swap_s] at this
    exact ⟨_, _, this⟩

end PlanarLayout
