import conjectures.planar_layout_area.Fine

/-! A cut of a rectangle that stays away from a chosen cell. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ}

namespace Pic

variable (P : Pic G C0)

/-- the steps from one set of cells to another -/
def bt (Z1 Z2 : Finset Cell) : ℕ := (P.St.filter fun t => t.2.1 ∈ Z1 ∧ t.2.2 ∈ Z2).card

theorem bt_symm (Z1 Z2 : Finset Cell) : P.bt Z1 Z2 = P.bt Z2 Z1 := by
  have key : ∀ Z1 Z2, P.bt Z1 Z2 ≤ P.bt Z2 Z1 := by
    intro Z1 Z2
    refine Finset.card_le_card_of_injOn (fun t => (t.1, t.2.2, t.2.1)) (fun t ht => ?_) fun t _ t' _ h => ?_
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨P.symm _ _ _ h1, h3, h2⟩)
    · obtain ⟨h1, h2, h3⟩ : t.1 = t'.1 ∧ t.2.2 = t'.2.2 ∧ t.2.1 = t'.2.1 := by simpa using h
      exact Prod.ext h1 (Prod.ext h3 h2)
  exact le_antisymm (key _ _) (key _ _)

theorem bt_mono {Z1 Z2 Z1' Z2' : Finset Cell} (h1 : Z1 ⊆ Z1') (h2 : Z2 ⊆ Z2') : P.bt Z1 Z2 ≤ P.bt Z1' Z2' :=
  Finset.card_le_card fun t ht => by
    obtain ⟨a, b, c⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨a, h1 b, h2 c⟩

/-- the steps that leave two disjoint sets -/
theorem X_two {Z1 Z2 : Finset Cell} (h : Disjoint Z1 Z2) : P.X Z1 + P.X Z2 = P.X (Z1 ∪ Z2) + 2 * P.bt Z1 Z2 := by
  have key : ∀ Z1 Z2 : Finset Cell, Disjoint Z1 Z2 → P.X Z1 = (P.St.filter fun t => t.2.1 ∈ Z1 ∧ t.2.2 ∉ Z1 ∪ Z2).card + P.bt Z1 Z2 := by
    intro Z1 Z2 h
    unfold X bt
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_union, not_or]
      have : t.2.2 ∈ Z1 → t.2.2 ∉ Z2 := fun h1 => Finset.disjoint_left.1 h h1
      tauto
    · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
      exact (Finset.mem_filter.1 h1).2.2 (Finset.mem_union_right _ (Finset.mem_filter.1 h2).2.2)
  have h1 := key Z1 Z2 h
  have h2 := key Z2 Z1 h.symm
  rw [Finset.union_comm Z2 Z1, P.bt_symm Z2 Z1] at h2
  have h3 : P.X (Z1 ∪ Z2) = (P.St.filter fun t => t.2.1 ∈ Z1 ∧ t.2.2 ∉ Z1 ∪ Z2).card + (P.St.filter fun t => t.2.1 ∈ Z2 ∧ t.2.2 ∉ Z1 ∪ Z2).card := by
    unfold X
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext t
      simp only [Finset.mem_filter, Finset.mem_union, not_or]
      tauto
    · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
      exact Finset.disjoint_left.1 h (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).2.1
  omega

end Pic

variable {P : Pic G C0}

/-- `T` is cut in `T1`, which contains `p`, and `T2`; the line is far from `p` -/
structure Cen (P : Pic G C0) (T T1 T2 : Rct) (p : Cell) : Prop where
  cl : T1.cells ∪ T2.cells = T.cells
  dj : Disjoint T1.cells T2.cells
  p1 : p ∈ T1.cells
  ok1 : T1.Ok
  ok2 : T2.Ok
  ar1 : T1.ar ≤ 2 / 3 * T.ar
  ar : T1.ar + T2.ar = T.ar
  bt : (P.bt T2.cells T1.cells : ℝ) ≤ C0 * (24 * P.s T.cells / T.lg + 1)
  far : ∀ S : Rct, p ∈ S.cells → ∀ x ∈ T2.cells, ∀ y ∈ S.cells, y ∈ T1.cells → GridStep x y → T.lg / 24 ≤ S.lg + 1
  /-- a rectangle around `p` that is small enough is not cut -/
  hit : ∀ S : Rct, p ∈ S.cells → S.cells ⊆ T.cells → S.lg < T.lg / 24 → S.cells ⊆ T1.cells

theorem Rct.swap_lg (T : Rct) : T.swap.lg = T.lg := max_comm _ _

theorem Rct.mem_swap {T : Rct} {x : Cell} : x ∈ T.swap.cells ↔ x.swap ∈ T.cells := by
  rw [Rct.mem_cells, Rct.mem_cells]; exact and_comm

theorem step_swap {x y : Cell} (h : GridStep x y) : GridStep x.swap y.swap := by
  unfold GridStep at *; simp only [Prod.fst_swap, Prod.snd_swap]; omega

theorem Cen.swap {T T1 T2 : Rct} {p : Cell} (h : Cen P.swap T.swap T1 T2 p.swap) : Cen P T T1.swap T2.swap p := by
  have inv : ∀ Z : Finset Cell, (Z.image Prod.swap).image Prod.swap = Z := by intro Z; rw [Finset.image_image]; simp
  refine ⟨?_, ?_, ?_, h.ok1.swap, h.ok2.swap, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.cl
    rw [Rct.swap_cells] at this
    rw [Rct.swap_cells, Rct.swap_cells, ← Finset.image_union, this, inv]
  · rw [Rct.swap_cells, Rct.swap_cells, Finset.disjoint_image Prod.swap_injective]; exact h.dj
  · exact Rct.mem_swap.2 h.p1
  · simpa only [Rct.swap_ar] using h.ar1
  · simpa only [Rct.swap_ar] using h.ar
  · have h1 := h.bt
    rw [Rct.swap_cells, P.swap_s, Rct.swap_lg] at h1
    refine le_trans ?_ h1
    refine Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun t => (t.1, t.2.1.swap, t.2.2.swap)) (fun t ht => ?_) fun t _ t' _ h => ?_)
    · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨t, h1, rfl⟩, Rct.mem_swap.1 h2, Rct.mem_swap.1 h3⟩)
    · obtain ⟨h1, h2, h3⟩ : t.1 = t'.1 ∧ t.2.1.swap = t'.2.1.swap ∧ t.2.2.swap = t'.2.2.swap := by simpa only [Prod.mk.injEq] using h
      exact Prod.ext h1 (Prod.ext (Prod.swap_injective h2) (Prod.swap_injective h3))
  · intro S hp x hx y hy hy1 st
    have := h.far S.swap (Rct.mem_swap.2 (by simpa using hp)) x.swap (Rct.mem_swap.1 hx) y.swap (Rct.mem_swap.2 (by simpa using hy)) (Rct.mem_swap.1 hy1) (step_swap st)
    rwa [Rct.swap_lg, Rct.swap_lg] at this
  · intro S hp hS hl x hx
    have := h.hit S.swap (Rct.mem_swap.2 (by simpa using hp)) (fun y hy => Rct.mem_swap.2 (hS (Rct.mem_swap.1 hy))) (by rwa [Rct.swap_lg, Rct.swap_lg])
    exact Rct.mem_swap.2 (this (Rct.mem_swap.2 (by simpa using hx)))

theorem Rct.wd_lg (T : Rct) : T.wd ≤ T.lg ∧ T.ht ≤ T.lg := ⟨le_max_left _ _, le_max_right _ _⟩

/-- **Cut** across the longer side, in the middle third, far from `p`. -/
theorem cen_long (hC : 0 ≤ C0) {T : Rct} (oT : T.Ok) {p : Cell} (hp : p ∈ T.cells) (h96 : 96 ≤ T.x1 - T.x0) (hl : T.y1 - T.y0 ≤ T.x1 - T.x0) : ∃ T1 T2, Cen P T T1 T2 p := by
  obtain ⟨n, hn⟩ : ∃ n, n = T.x1 - T.x0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = n / 12 := ⟨_, rfl⟩
  have q1 : 12 * q ≤ n := by omega
  have q2 : n < 12 * q + 12 := by omega
  rw [Rct.mem_cells] at hp
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
  have hlg : T.lg = n := by
    have : T.lg = T.wd := max_eq_left (by unfold Rct.wd Rct.ht; exact_mod_cast hl)
    rw [this, hn]; push_cast; rfl
  have n0 : (96 : ℝ) ≤ n := by exact_mod_cast hn ▸ h96
  have q3 : (n : ℝ) < 12 * q + 12 := by exact_mod_cast q2
  -- the line
  obtain ⟨u, v, u1, u2, u3, hside⟩ : ∃ u v : ℤ, n ≤ 24 * (v - u) ∧ T.x0 + 4 * q + 3 ≤ u ∧ v ≤ T.x0 + 8 * q ∧ ((v ≤ T.x0 + 5 * q ∧ T.x0 + 6 * q ≤ p.1) ∨ (T.x0 + 7 * q ≤ u ∧ p.1 < T.x0 + 6 * q)) := by
    rcases lt_or_ge p.1 (T.x0 + 6 * q) with h | h
    · exact ⟨T.x0 + 7 * q, T.x0 + 8 * q, by omega, by omega, by omega, Or.inr ⟨by omega, h⟩⟩
    · exact ⟨T.x0 + 4 * q + 3, T.x0 + 5 * q, by omega, by omega, by omega, Or.inl ⟨by omega, h⟩⟩
  obtain ⟨i, i1, i2, hi⟩ := P.line hC (a1 := u) (a2 := v) (b0 := T.y0) (b1 := T.y1) (by omega) oT.hy.le
  have hb : (P.vx i T.y0 T.y1 : ℝ) ≤ C0 * (24 * P.s T.cells / T.lg + 1) := by
    refine hi.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC)
    have q : (n : ℝ) / 24 ≤ (v : ℝ) - (u : ℝ) := by
      have : (n : ℝ) ≤ 24 * (v - u) := by exact_mod_cast u1
      linarith
    have q2 : P.s (Finset.Ico u v ×ˢ Finset.Ico T.y0 T.y1) ≤ P.s T.cells := by
      refine P.s_mono (Finset.product_subset_product_left (Finset.Ico_subset_Ico (by omega) (by omega)))
    calc _ ≤ P.s T.cells / (n / 24) := div_le_div₀ (P.s_nonneg _) q2 (by linarith) q
      _ = _ := by rw [hlg]; field_simp
  obtain ⟨a, ha⟩ : ∃ a, a = i + 1 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Rct, L = ⟨T.x0, a, T.y0, T.y1⟩ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Rct, R = ⟨a, T.x1, T.y0, T.y1⟩ := ⟨_, rfl⟩
  have mL : ∀ x, x ∈ L.cells ↔ (T.x0 ≤ x.1 ∧ x.1 < a) ∧ T.y0 ≤ x.2 ∧ x.2 < T.y1 := fun x => by rw [hL, Rct.mem_cells]
  have mR : ∀ x, x ∈ R.cells ↔ (a ≤ x.1 ∧ x.1 < T.x1) ∧ T.y0 ≤ x.2 ∧ x.2 < T.y1 := fun x => by rw [hR, Rct.mem_cells]
  have cl : L.cells ∪ R.cells = T.cells := by
    ext x; rw [Finset.mem_union, mL, mR, Rct.mem_cells]; omega
  have dj : Disjoint L.cells R.cells := by
    rw [Finset.disjoint_left]; intro x hx hx'
    rw [mL] at hx; rw [mR] at hx'; omega
  have hh : 0 < T.ht := by linarith [oT.ht_pos]
  have o1 := oT.rx
  have o2 := oT.ry
  have oL : L.Ok := by rw [hL]; constructor <;> simp only <;> omega
  have oR : R.Ok := by rw [hR]; constructor <;> simp only <;> omega
  have arL : L.ar ≤ 2 / 3 * T.ar := by
    rw [hL]
    change ((a : ℝ) - T.x0) * T.ht ≤ 2 / 3 * (((T.x1 : ℝ) - T.x0) * T.ht)
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hh.le
    have : 3 * (a - T.x0) ≤ 2 * (T.x1 - T.x0) := by omega
    have : 3 * ((a : ℝ) - T.x0) ≤ 2 * (T.x1 - T.x0) := by exact_mod_cast this
    linarith
  have arR : R.ar ≤ 2 / 3 * T.ar := by
    rw [hR]
    change ((T.x1 : ℝ) - a) * T.ht ≤ 2 / 3 * (((T.x1 : ℝ) - T.x0) * T.ht)
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hh.le
    have : 3 * (T.x1 - a) ≤ 2 * (T.x1 - T.x0) := by omega
    have : 3 * ((T.x1 : ℝ) - a) ≤ 2 * (T.x1 - T.x0) := by exact_mod_cast this
    linarith
  have ear : L.ar + R.ar = T.ar := by
    rw [hL, hR]
    change ((a : ℝ) - T.x0) * T.ht + ((T.x1 : ℝ) - a) * T.ht = (T.x1 - T.x0) * T.ht
    ring
  have cLR : (P.bt L.cells R.cells : ℝ) ≤ C0 * (24 * P.s T.cells / T.lg + 1) := by
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun t ht => ?_)) hb
    obtain ⟨e, x, y⟩ := t
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
    have st := P.step _ _ _ h1
    rw [mL] at h2; rw [mR] at h3
    unfold GridStep at st; simp only at h2 h3
    refine Finset.mem_filter.2 ⟨h1, ?_⟩
    simp only; omega
  have wS : ∀ S : Rct, ∀ x ∈ S.cells, ∀ y ∈ S.cells, |(x.1 : ℝ) - y.1| ≤ S.lg := by
    intro S x hx y hy
    rw [Rct.mem_cells] at hx hy
    refine le_trans ?_ S.wd_lg.1
    unfold Rct.wd
    have h1 : x.1 - y.1 ≤ S.x1 - S.x0 := by omega
    have h2 : y.1 - x.1 ≤ S.x1 - S.x0 := by omega
    have h1 : (x.1 : ℝ) - y.1 ≤ S.x1 - S.x0 := by exact_mod_cast h1
    have h2 : (y.1 : ℝ) - x.1 ≤ S.x1 - S.x0 := by exact_mod_cast h2
    exact abs_le.2 ⟨by linarith, h1⟩
  -- the distance from the line to `p`
  have pS : p ∈ T.cells := Rct.mem_cells.2 ⟨⟨p1, p2⟩, p3, p4⟩
  rcases hside with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · have d : ∀ y : Cell, y.1 ≤ a → (n : ℝ) / 24 ≤ |(p.1 : ℝ) - y.1| := by
      intro y hy
      have h1 : q ≤ p.1 - y.1 := by omega
      have h1 : (q : ℝ) ≤ (p.1 : ℝ) - y.1 := by exact_mod_cast h1
      refine le_trans ?_ (le_abs_self _)
      linarith
    refine ⟨R, L, by rw [Finset.union_comm]; exact cl, dj.symm, (mR p).2 (by omega), oR, oL, arR, by linarith, cLR, fun S hS x hx y hy hy1 st => ?_, fun S hS hST hl x hx => ?_⟩
    · rw [mL] at hx; rw [mR] at hy1
      unfold GridStep at st
      rw [hlg]
      linarith [d y (by omega), wS S p hS y hy]
    · have h1 := hST hx
      rw [← cl, Finset.mem_union] at h1
      refine h1.resolve_left fun h2 => ?_
      rw [mL] at h2
      rw [hlg] at hl
      linarith [d x (by omega), wS S p hS x hx]
  · have d : ∀ y : Cell, a - 1 ≤ y.1 → (n : ℝ) / 24 ≤ |(p.1 : ℝ) - y.1| := by
      intro y hy
      have h1 : q ≤ y.1 - p.1 := by omega
      have h1 : (q : ℝ) ≤ (y.1 : ℝ) - p.1 := by exact_mod_cast h1
      refine le_trans ?_ (neg_le_abs _)
      linarith
    refine ⟨L, R, cl, dj, (mL p).2 (by omega), oL, oR, arL, ear, by rw [P.bt_symm]; exact cLR, fun S hS x hx y hy hy1 st => ?_, fun S hS hST hl x hx => ?_⟩
    · rw [mR] at hx; rw [mL] at hy1
      unfold GridStep at st
      rw [hlg]
      linarith [d y (by omega), wS S p hS y hy]
    · have h1 := hST hx
      rw [← cl, Finset.mem_union] at h1
      refine h1.resolve_right fun h2 => ?_
      rw [mR] at h2
      rw [hlg] at hl
      linarith [d x (by omega), wS S p hS x hx]

theorem cen_any (hC : 0 ≤ C0) {T : Rct} (oT : T.Ok) {p : Cell} (hp : p ∈ T.cells) (h : 96 ≤ T.lg) : ∃ T1 T2, Cen P T T1 T2 p := by
  rcases le_total (T.y1 - T.y0) (T.x1 - T.x0) with hl | hl
  · have e : T.lg = T.wd := max_eq_left (by unfold Rct.wd Rct.ht; exact_mod_cast hl)
    rw [e] at h
    exact cen_long hC oT hp (by unfold Rct.wd at h; exact_mod_cast h) hl
  · have e : T.lg = T.ht := max_eq_right (by unfold Rct.wd Rct.ht; exact_mod_cast hl)
    rw [e] at h
    obtain ⟨T1, T2, H⟩ := cen_long (P := P.swap) hC oT.swap (p := p.swap) (Rct.mem_swap.2 (by simpa using hp)) (by unfold Rct.ht at h; exact_mod_cast h) hl
    exact ⟨_, _, H.swap⟩

end PlanarLayout
