import conjectures.planar_layout_area.Fits

/-! The inner part of a near-rectangle, after a ring. -/

namespace PlanarLayout

open Reg Classical

theorem shell_ratio {c b u v r r' : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 100) (hb : 0 ≤ b) (hv : 0 < v) (hr : 0 < r) (h1 : u ≤ r * (1 + c / 4) * v) (h2 : r * (1 + c) ≤ r') (h3 : (1 - c / 50) * v ≤ v - 12 * b) :
    u - 12 * b ≤ r' * (v - 12 * b) := by
  have e : 1 + c / 4 ≤ (1 + c) * (1 - c / 50) := by nlinarith
  have p : 0 ≤ 1 - c / 50 := by linarith
  calc u - 12 * b ≤ r * (1 + c / 4) * v := by linarith
    _ ≤ r * ((1 + c) * (1 - c / 50)) * v := by gcongr
    _ = (r * (1 + c)) * ((1 - c / 50) * v) := by ring
    _ ≤ r' * (v - 12 * b) := mul_le_mul h2 h3 (mul_nonneg p hv.le) (le_trans (by positivity) h2)

theorem shell_eta {c b w η : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 100) (hw : 0 < w) (w1 : (1 - c / 50) * w ≤ w - 12 * b) (ex : 100 * η ≤ c ^ 2 * w) : 0 < w - 12 * b ∧ 16 * η ≤ c * (w - 12 * b) := by
  have cw : 0 < c * w := mul_pos hc hw
  have a1 : c * w ≤ 1 / 100 * w := mul_le_mul_of_nonneg_right hc' hw.le
  have a2 : c * ((1 - c / 50) * w) ≤ c * (w - 12 * b) := mul_le_mul_of_nonneg_left w1 hc.le
  have a3 : c * (c * w) ≤ 1 / 100 * (c * w) := mul_le_mul_of_nonneg_right hc' cw.le
  constructor
  · linarith
  · have e1 : c * ((1 - c / 50) * w) = c * w - c * (c * w) / 50 := by ring
    have e2 : c ^ 2 * w = c * (c * w) := by ring
    rw [e1] at a2; rw [e2] at ex
    linarith

/-- what is known about the inner part `W.shrink (6 b)` of a region `V` -/
structure Shell (c r s r' s' a b : ℝ) (V W : Reg) (x0 x1 y0 y1 η : ℝ) : Prop where
  T : Tight c r s V W x0 x1 y0 y1 η
  nr : NR c r' s' (W.shrink (6 * b))
  ar : a ≤ (W.shrink (6 * b)).area
  hw : 2 * η + 100 * b ≤ x1 - x0
  hh : 2 * η + 100 * b ≤ y1 - y0

theorem NR.shell {c r s r' s' a b : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 100) (hr : 0 < r) (hs : 0 < s) {V : Reg} (h : NR c r s V) (ha : 0 < a) (hb : 1 ≤ b) (hb' : b ≤ c ^ 2 / 2000 * √a)
    (hX : a + cutCost c b a ≤ V.area) (h1 : r * (1 + c) ≤ r') (h2 : s * (1 + c) ≤ s') (hr' : r' ≤ 100) (hs' : s' ≤ 100) : ∃ W x0 x1 y0 y1 η, Shell c r s r' s' a b V W x0 x1 y0 y1 η := by
  obtain ⟨W, x0, x1, y0, y1, η, T⟩ := h.tight hc (by linarith) hr hs
  obtain ⟨w, hw⟩ : ∃ w, w = x1 - x0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = y1 - y0 := ⟨_, rfl⟩
  have wp := T.hx; have hp := T.hy
  rw [← hw] at wp; rw [← hh] at hp
  have hη : 0 ≤ η := by have := T.hB.hl 0; linarith
  have ex := T.ex; have ey := T.ey
  rw [← hw] at ex; rw [← hh] at ey
  have ex' : 1600 * η ≤ w := by
    have : c ^ 2 * w ≤ 1 / 16 * w := mul_le_mul_of_nonneg_right (by nlinarith) wp.le
    linarith
  have ey' : 1600 * η ≤ h := by
    have : c ^ 2 * h ≤ 1 / 16 * h := mul_le_mul_of_nonneg_right (by nlinarith) hp.le
    linarith
  have areaW : W.area = V.area := by unfold area; rw [T.pts]
  have up := T.hB.area_le (by linarith [T.hx]) (by linarith [T.hy])
  have low := T.hB.le_area (by linarith) (by linarith)
  rw [areaW, ← hw, ← hh] at up low
  have low' : 99 / 100 * (w * h) ≤ V.area := by
    refine le_trans ?_ low
    have k1 : (1 - 1 / 800) * w ≤ w - 2 * η := by linarith
    have k2 : (1 - 1 / 800) * h ≤ h - 2 * η := by linarith
    have k3 := mul_le_mul k1 k2 (by linarith) (by linarith)
    have k4 : 0 < w * h := mul_pos wp hp
    nlinarith
  have rx := T.rx; have ry := T.ry; have tx := T.tx; have ty := T.ty
  rw [← hw, ← hh] at rx ry tx ty
  obtain ⟨z1, z2, z3⟩ := size_num hc (by linarith) wp hp ha (le_trans (by have : 0 ≤ cutCost c b a := by unfold cutCost; positivity
                                                                          linarith) hX) up low' rx ry (by linarith) hb'
  have z4 := ring_num hc (by linarith) ha (by linarith) hb' hX z3
  have z5 : a ≤ (W.shrink (6 * b)).area := by
    have := T.hB.area_shrink (lamOf_nonneg hc) (by linarith [T.hx]) (by linarith [T.hy]) (d := 6 * b) (by linarith)
    rw [areaW, ← hw, ← hh] at this; linarith
  have w1 : (1 - c / 50) * w ≤ w - 12 * b := by linarith
  have h1' : (1 - c / 50) * h ≤ h - 12 * b := by linarith
  have b0 : 0 ≤ b := by linarith
  have hw1 : x1 - 6 * b - (x0 + 6 * b) = w - 12 * b := by rw [hw]; ring
  have hh1 : y1 - 6 * b - (y0 + 6 * b) = h - 12 * b := by rw [hh]; ring
  have k1 := shell_ratio hc hc' b0 hp hr tx h1 h1'
  have k2 := shell_ratio hc hc' b0 wp hs ty h2 w1
  obtain ⟨wp', we⟩ := shell_eta hc hc' wp w1 ex
  obtain ⟨hp', he⟩ := shell_eta hc hc' hp h1' ey
  have big : ∀ {u v r' : ℝ}, 0 < v → u ≤ r' * v → r' ≤ 100 → c * u ≤ 2 * v := by
    intro u v r' hv h1 h2
    have h3 : u ≤ 100 * v := h1.trans (mul_le_mul_of_nonneg_right h2 hv.le)
    have h4 : c * u ≤ c * (100 * v) := mul_le_mul_of_nonneg_left h3 hc.le
    have h5 : c * (100 * v) ≤ 1 / 100 * (100 * v) := mul_le_mul_of_nonneg_right hc' (by positivity)
    linarith
  have cw : c * w ≤ 1 / 100 * w := mul_le_mul_of_nonneg_right hc' wp.le
  have ch : c * h ≤ 1 / 100 * h := mul_le_mul_of_nonneg_right hc' hp.le
  refine ⟨W, x0, x1, y0, y1, η, T, ⟨x0 + 6 * b, x1 - 6 * b, y0 + 6 * b, y1 - 6 * b, η, T.hB.shrink _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, z5, ?_, ?_⟩
  · rw [hw1]; exact wp'
  · rw [hh1]; exact hp'
  · rw [hw1]; exact we
  · rw [hh1]; exact he
  · rw [hw1, hh1]; exact big hp' k1 hr'
  · rw [hw1, hh1]; exact big wp' k2 hs'
  · rw [hw1, hh1]; exact k1
  · rw [hw1, hh1]; exact k2
  · rw [← hw]; linarith
  · rw [← hh]; linarith

/-- numbering of a finite set -/
theorem numb {α : Type*} (B : Finset α) : ∃ f : α → ℕ, (∀ a ∈ B, f a < B.card) ∧ ∀ a ∈ B, ∀ b ∈ B, f a = f b → a = b := by
  refine ⟨fun a => B.toList.idxOf a, fun a ha => ?_, fun a ha b hb hab => ?_⟩
  · rw [← Finset.length_toList]; exact List.idxOf_lt_length_iff.2 (Finset.mem_toList.2 ha)
  · exact (List.idxOf_inj (Finset.mem_toList.2 ha)).1 hab

/-- rows in the middle of the left side are far from the corners -/
theorem Shell.rows {c r s r' s' a b : ℝ} {V W : Reg} {x0 x1 y0 y1 η : ℝ} (H : Shell c r s r' s' a b V W x0 x1 y0 y1 η) (hb : 1 ≤ b) {n : ℕ} (hn : (n : ℝ) ≤ b) :
    W.Far (.L, ⌈(y0 + y1) / 2⌉ + n) (30 * b) ∧ (W.shrink (6 * b)).Far (.L, ⌈(y0 + y1) / 2⌉ + n) (30 * b) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌈(y0 + y1) / 2⌉ + n := ⟨_, rfl⟩
  have m0 : (y0 + y1) / 2 ≤ m := by rw [hm]; push_cast; linarith [Int.le_ceil ((y0 + y1) / 2), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have m1 : (m : ℝ) < (y0 + y1) / 2 + 1 + b := by rw [hm]; push_cast; linarith [Int.ceil_lt_add_one ((y0 + y1) / 2)]
  rw [← hm]
  have hh := H.hh
  have hb1 := fun x => H.T.hB.hb x
  have ht1 := fun x => H.T.hB.ht x
  constructor
  · refine ⟨?_, ?_⟩
    · linarith [(hb1 (W.l m)).2]
    · linarith [(ht1 (W.l m)).1]
  · refine ⟨?_, ?_⟩ <;> simp only [Reg.shrink]
    · linarith [(hb1 (W.l m + 6 * b)).2]
    · linarith [(ht1 (W.l m + 6 * b)).1]

end PlanarLayout
