import conjectures.planar_layout_area.Area

/-! Regions with four corners: only the curves between the corners matter. -/

namespace PlanarLayout

open Reg

/-- The curves of `V` meet in the four corners. -/
structure Quad (V : Reg) (lam : ℝ) (c0 c2 c4 c6 : ℝ × ℝ) : Prop where
  fl : Flat lam V.l
  fr : Flat lam V.r
  fb : Flat lam V.b
  ft : Flat lam V.t
  l0 : V.l c0.2 = c0.1
  l6 : V.l c6.2 = c6.1
  r2 : V.r c2.2 = c2.1
  r4 : V.r c4.2 = c4.1
  b0 : V.b c0.1 = c0.2
  b2 : V.b c2.1 = c2.2
  t6 : V.t c6.1 = c6.2
  t4 : V.t c4.1 = c4.2

/-- Near a corner of two flat curves, a point between the level of the corner and the level curve lies on the side given by the corner. -/
theorem cross {lam : ℝ} {f g : ℝ → ℝ} (hf : Flat lam f) (hg : Flat lam g) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2) {c : ℝ × ℝ} (e1 : f c.2 = c.1) (e2 : g c.1 = c.2)
    {x y : ℝ} (h : |y - c.2| ≤ |g x - c.2|) : f y < x ↔ c.1 < x := by
  have a1 : |f y - c.1| ≤ lam * |y - c.2| := by rw [← e1]; exact hf _ _
  have a2 : |g x - c.2| ≤ lam * |x - c.1| := by rw [← e2]; exact hg _ _
  have a3 : |f y - c.1| ≤ 1 / 4 * |x - c.1| := by
    calc |f y - c.1| ≤ lam * (lam * |x - c.1|) := a1.trans (mul_le_mul_of_nonneg_left (h.trans a2) h0)
      _ = (lam * lam) * |x - c.1| := by ring
      _ ≤ 1 / 4 * |x - c.1| := mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  constructor
  · intro hx
    by_contra hc
    rw [abs_of_nonpos (by linarith : x - c.1 ≤ 0)] at a3
    have := (abs_le.1 a3).1
    linarith
  · intro hx
    rw [abs_of_pos (by linarith : 0 < x - c.1)] at a3
    have := (abs_le.1 a3).2
    linarith

theorem Quad.swap {V : Reg} {lam : ℝ} {c0 c2 c4 c6 : ℝ × ℝ} (h : Quad V lam c0 c2 c4 c6) : Quad V.swap lam c0.swap c6.swap c4.swap c2.swap :=
  ⟨h.fb, h.ft, h.fl, h.fr, h.b0, h.b2, h.t6, h.t4, h.l0, h.l6, h.r2, h.r4⟩

theorem mem_pts_swap {V : Reg} {p : ℝ × ℝ} : p ∈ V.swap.pts ↔ p.swap ∈ V.pts := by
  simp only [pts, swap, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]; tauto

variable {V W : Reg} {lam lam' : ℝ} {c0 c2 c4 c6 : ℝ × ℝ}

/-- between the levels of a flat curve and of the corner -/
theorem lev_up {a y z : ℝ} (h1 : a < y) (h2 : y ≤ z) : |y - a| ≤ |z - a| := by
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith

theorem lev_dn {a y z : ℝ} (h1 : y < a) (h2 : z < y) : |y - a| ≤ |z - a| := by
  rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

/-- the left and right sides of the second region hold for points of the first -/
theorem Quad.lr (hV : Quad V lam c0 c2 c4 c6) (hW : Quad W lam c0 c2 c4 c6) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2)
    (el : ∀ y, c0.2 ≤ y → y ≤ c6.2 → V.l y = W.l y) (er : ∀ y, c2.2 ≤ y → y ≤ c4.2 → V.r y = W.r y) {p : ℝ × ℝ} (hp : p ∈ V.pts) :
    W.l p.2 < p.1 ∧ p.1 ≤ W.r p.2 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
  simp only at a1 a2 a3 a4 ⊢
  constructor
  · rcases lt_or_ge y c0.2 with h | h
    · have k := lev_dn h a3
      exact (cross hW.fl hV.fb h0 h1 hW.l0 hV.b0 k).2 ((cross hV.fl hV.fb h0 h1 hV.l0 hV.b0 k).1 a1)
    rcases lt_or_ge c6.2 y with h' | h'
    · have k := lev_up h' a4
      exact (cross hW.fl hV.ft h0 h1 hW.l6 hV.t6 k).2 ((cross hV.fl hV.ft h0 h1 hV.l6 hV.t6 k).1 a1)
    · rw [← el y h h']; exact a1
  · rcases lt_or_ge y c2.2 with h | h
    · have k := lev_dn h a3
      exact not_lt.1 fun hh => not_lt.2 a2 ((cross hV.fr hV.fb h0 h1 hV.r2 hV.b2 k).2 ((cross hW.fr hV.fb h0 h1 hW.r2 hV.b2 k).1 hh))
    rcases lt_or_ge c4.2 y with h' | h'
    · have k := lev_up h' a4
      exact not_lt.1 fun hh => not_lt.2 a2 ((cross hV.fr hV.ft h0 h1 hV.r4 hV.t4 k).2 ((cross hW.fr hV.ft h0 h1 hW.r4 hV.t4 k).1 hh))
    · rw [← er y h h']; exact a2

theorem Quad.pts_sub (hV : Quad V lam c0 c2 c4 c6) (hW : Quad W lam c0 c2 c4 c6) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2)
    (el : ∀ y, c0.2 ≤ y → y ≤ c6.2 → V.l y = W.l y) (er : ∀ y, c2.2 ≤ y → y ≤ c4.2 → V.r y = W.r y)
    (eb : ∀ x, c0.1 ≤ x → x ≤ c2.1 → V.b x = W.b x) (et : ∀ x, c6.1 ≤ x → x ≤ c4.1 → V.t x = W.t x) : V.pts ⊆ W.pts := by
  intro p hp
  refine ⟨hV.lr hW h0 h1 el er hp, ?_⟩
  exact hV.swap.lr hW.swap h0 h1 eb et (p := p.swap) (mem_pts_swap.2 (by rwa [Prod.swap_swap]))

/-- The region depends only on the curves between the corners. -/
theorem Quad.pts_eq (hV : Quad V lam c0 c2 c4 c6) (hW : Quad W lam c0 c2 c4 c6) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2)
    (el : ∀ y, c0.2 ≤ y → y ≤ c6.2 → V.l y = W.l y) (er : ∀ y, c2.2 ≤ y → y ≤ c4.2 → V.r y = W.r y)
    (eb : ∀ x, c0.1 ≤ x → x ≤ c2.1 → V.b x = W.b x) (et : ∀ x, c6.1 ≤ x → x ≤ c4.1 → V.t x = W.t x) : V.pts = W.pts :=
  (hV.pts_sub hW h0 h1 el er eb et).antisymm (hW.pts_sub hV h0 h1 (fun y a b => (el y a b).symm) (fun y a b => (er y a b).symm) (fun y a b => (eb y a b).symm) (fun y a b => (et y a b).symm))

theorem mem_lat {p : ℤ × ℤ} : p ∈ V.lat ↔ ((p.1 : ℝ), (p.2 : ℝ)) ∈ V.pts := Iff.rfl

theorem lat_of_pts (h : V.pts = W.pts) : V.lat = W.lat := by
  ext p; rw [mem_lat, mem_lat, h]

end PlanarLayout
