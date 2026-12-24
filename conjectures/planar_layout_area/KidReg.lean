import conjectures.planar_layout_area.FrameReg

/-! The regions of the four quarters of a frame are disjoint parts of the region of the frame. -/

noncomputable section

namespace PlanarLayout

open Reg

theorem Flat.mono {lam lam' : ℝ} {f : ℝ → ℝ} (h : Flat lam f) (hl : lam ≤ lam') : Flat lam' f :=
  fun u v => (h u v).trans (mul_le_mul_of_nonneg_right hl (abs_nonneg _))

theorem Quad.mono {V : Reg} {lam lam' : ℝ} {c0 c2 c4 c6 : ℝ × ℝ} (h : Quad V lam c0 c2 c4 c6) (hl : lam ≤ lam') : Quad V lam' c0 c2 c4 c6 :=
  { h with fl := Flat.mono h.fl hl, fr := Flat.mono h.fr hl, fb := Flat.mono h.fb hl, ft := Flat.mono h.ft hl }

theorem Flat.glue {lam c : ℝ} {f g : ℝ → ℝ} (hf : Flat lam f) (hg : Flat lam g) : Flat (2 * lam) (fun y => f y + g y - c) := by
  intro u v
  have h1 := hf u v
  have h2 := hg u v
  calc |f u + g u - c - (f v + g v - c)| = |(f u - f v) + (g u - g v)| := by congr 1; ring
    _ ≤ |f u - f v| + |g u - g v| := abs_add_le _ _
    _ ≤ 2 * lam * |u - v| := by linarith

theorem bend_mid {a b A B k : ℝ} (hab : a < b) : bend a b A B k ((a + b) / 2) = (A + B) / 2 + k := by
  rw [← bend_lower hab le_rfl, bend_of_ge (by linarith) le_rfl]

theorem bend_near {a b A B k c d y : ℝ} (h1 : |A - c| + |k| ≤ d) (h2 : |B - c| + |k| ≤ d) : c - d ≤ bend a b A B k y ∧ bend a b A B k y ≤ c + d := by
  have a1 := abs_le.1 (le_refl |A - c|)
  have a2 := abs_le.1 (le_refl |B - c|)
  exact bend_mem (by linarith) (by linarith) (by linarith) (by linarith)

namespace Fr

/-- `z` is close to the rectangle `[X, X+w] x [Y, Y+h]`. -/
structure Nr (z : Fr) (X Y w h : ℝ) : Prop where
  w0 : 0 < w
  h0 : 0 < h
  x0 : |z.x0 - X| ≤ w / 100
  x6 : |z.x6 - X| ≤ w / 100
  be : |z.be| ≤ w / 100
  x2 : |z.x2 - (X + w)| ≤ w / 100
  x4 : |z.x4 - (X + w)| ≤ w / 100
  al : |z.al| ≤ w / 100
  y0 : |z.y0 - Y| ≤ h / 100
  y2 : |z.y2 - Y| ≤ h / 100
  ga : |z.ga| ≤ h / 100
  y6 : |z.y6 - (Y + h)| ≤ h / 100
  y4 : |z.y4 - (Y + h)| ≤ h / 100
  ze : |z.ze| ≤ h / 100

variable {z : Fr} {lam X Y w h s tL tR : ℝ}

theorem Nr.sides (H : z.Nr X Y w h) : (∀ y, X - w / 50 ≤ z.reg.l y ∧ z.reg.l y ≤ X + w / 50) ∧ (∀ y, X + w - w / 50 ≤ z.reg.r y ∧ z.reg.r y ≤ X + w + w / 50) ∧
    (∀ y, Y - h / 50 ≤ z.reg.b y ∧ z.reg.b y ≤ Y + h / 50) ∧ (∀ y, Y + h - h / 50 ≤ z.reg.t y ∧ z.reg.t y ≤ Y + h + h / 50) :=
  ⟨fun _ => bend_near (by linarith [H.x0, H.be]) (by linarith [H.x6, H.be]), fun _ => bend_near (by linarith [H.x2, H.al]) (by linarith [H.x4, H.al]),
    fun _ => bend_near (by linarith [H.y0, H.ga]) (by linarith [H.y2, H.ga]), fun _ => bend_near (by linarith [H.y6, H.ze]) (by linarith [H.y4, H.ze])⟩

/-- the vertical line in the middle -/
def mid (z : Fr) (s tL tR y : ℝ) : ℝ := (z.kid s tL tR false false).reg.r y + (z.kid s tL tR false true).reg.r y - z.cx

/-- the horizontal line in the middle -/
def mih (z : Fr) (s tL tR x : ℝ) : ℝ := (z.kid s tL tR false false).reg.t x + (z.kid s tL tR true false).reg.t x - z.cy

/-- the quarters, cut out of the region of the frame -/
def quarter (z : Fr) (s tL tR : ℝ) : Bool → Bool → Reg
  | false, false => ⟨z.reg.l, z.mid s tL tR, z.reg.b, z.mih s tL tR⟩
  | true, false => ⟨z.mid s tL tR, z.reg.r, z.reg.b, z.mih s tL tR⟩
  | true, true => ⟨z.mid s tL tR, z.reg.r, z.mih s tL tR, z.reg.t⟩
  | false, true => ⟨z.reg.l, z.mid s tL tR, z.mih s tL tR, z.reg.t⟩

section
variable (hz : z.Fl lam) (hk : ∀ r u, (z.kid s tL tR r u).Fl lam)
include hz hk

theorem mid_low {y : ℝ} (hy : y ≤ z.cy) : z.mid s tL tR y = (z.kid s tL tR false false).reg.r y := by
  have : (z.kid s tL tR false true).reg.r y = z.cx := bend_of_le (hk false true).hr hy
  unfold mid; rw [this]; ring

theorem mid_high {y : ℝ} (hy : z.cy ≤ y) : z.mid s tL tR y = (z.kid s tL tR false true).reg.r y := by
  have : (z.kid s tL tR false false).reg.r y = z.cx := bend_of_ge (hk false false).hr hy
  unfold mid; rw [this]; ring

theorem mih_low {y : ℝ} (hy : y ≤ z.cx) : z.mih s tL tR y = (z.kid s tL tR false false).reg.t y := by
  have : (z.kid s tL tR true false).reg.t y = z.cy := bend_of_le (hk true false).ht hy
  unfold mih; rw [this]; ring

theorem mih_high {y : ℝ} (hy : z.cx ≤ y) : z.mih s tL tR y = (z.kid s tL tR true false).reg.t y := by
  have : (z.kid s tL tR false false).reg.t y = z.cy := bend_of_ge (hk false false).ht hy
  unfold mih; rw [this]; ring

theorem quarter_pts (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 4) (r u : Bool) : (z.kid s tL tR r u).reg.pts = (z.quarter s tL tR r u).pts := by
  have Q := hz.quad.mono (show lam ≤ 2 * lam by linarith)
  have K := fun r u => (hk r u).quad.mono (show lam ≤ 2 * lam by linarith)
  have fm : Flat (2 * lam) (z.mid s tL tR) := Flat.glue (hk false false).quad.fr (hk false true).quad.fr
  have fh : Flat (2 * lam) (z.mih s tL tR) := Flat.glue (hk false false).quad.ft (hk true false).quad.ft
  have ml := @mid_low _ _ _ _ _ hz hk
  have mh := @mid_high _ _ _ _ _ hz hk
  have hl := @mih_low _ _ _ _ _ hz hk
  have hh := @mih_high _ _ _ _ _ hz hk
  -- values in the corners
  have l7 : z.reg.l z.y7 = z.x7 := bend_mid hz.hl
  have r3 : z.reg.r z.y3 = z.x3 := bend_mid hz.hr
  have b1 : z.reg.b z.x1 = z.y1 := bend_mid hz.hb
  have t5 : z.reg.t z.x5 = z.y5 := by
    have := bend_mid (A := z.y6) (B := z.y4) (k := z.ze) hz.ht
    rw [show z.x5 = (z.x6 + z.x4) / 2 by unfold x5; ring, show z.y5 = (z.y6 + z.y4) / 2 + z.ze by unfold y5; ring]; exact this
  have k1 : z.y1 < z.cy := (hk false false).hr
  have k2 : z.cy < z.y5 := (hk false true).hr
  have k3 : z.x7 < z.cx := (hk false false).ht
  have k4 : z.cx < z.x3 := (hk true false).ht
  have m1 : z.mid s tL tR z.y1 = z.x1 := by rw [ml k1.le]; exact bend_of_le k1 le_rfl
  have mc : z.mid s tL tR z.cy = z.cx := by rw [ml le_rfl]; exact bend_of_ge k1 le_rfl
  have m5 : z.mid s tL tR z.y5 = z.x5 := by rw [mh k2.le]; exact bend_of_ge k2 le_rfl
  have h7 : z.mih s tL tR z.x7 = z.y7 := by rw [hl k3.le]; exact bend_of_le k3 le_rfl
  have hc : z.mih s tL tR z.cx = z.cy := by rw [hl le_rfl]; exact bend_of_ge k3 le_rfl
  have h3 : z.mih s tL tR z.x3 = z.y3 := by rw [hh k4.le]; exact bend_of_ge k4 le_rfl
  have g0 : 0 ≤ 2 * lam := by linarith
  have g1 : 2 * lam ≤ 1 / 2 := by linarith
  -- halves of the sides
  have ll : ∀ y ≤ z.y7, bend z.y0 z.y7 z.x0 z.x7 0 y = z.reg.l y := fun y hy => bend_lower hz.hl hy
  have lu : ∀ y ≥ z.y7, bend z.y7 z.y6 z.x7 z.x6 0 y = z.reg.l y := fun y hy => bend_upper hz.hl hy
  have rl : ∀ y ≤ z.y3, bend z.y2 z.y3 z.x2 z.x3 0 y = z.reg.r y := fun y hy => bend_lower hz.hr hy
  have ru : ∀ y ≥ z.y3, bend z.y3 z.y4 z.x3 z.x4 0 y = z.reg.r y := fun y hy => bend_upper hz.hr hy
  have bl : ∀ y ≤ z.x1, bend z.x0 z.x1 z.y0 z.y1 0 y = z.reg.b y := fun y hy => bend_lower hz.hb hy
  have bu : ∀ y ≥ z.x1, bend z.x1 z.x2 z.y1 z.y2 0 y = z.reg.b y := fun y hy => bend_upper hz.hb hy
  have e5 : z.x5 = (z.x6 + z.x4) / 2 := by unfold x5; ring
  have e5' : z.y5 = (z.y6 + z.y4) / 2 + z.ze := by unfold y5; ring
  have tl : ∀ y ≤ z.x5, bend z.x6 z.x5 z.y6 z.y5 0 y = z.reg.t y := fun y hy => by rw [e5, e5']; exact bend_lower hz.ht (by rw [← e5]; exact hy)
  have tu : ∀ y ≥ z.x5, bend z.x5 z.x4 z.y5 z.y4 0 y = z.reg.t y := fun y hy => by rw [e5, e5']; exact bend_upper hz.ht (by rw [← e5]; exact hy)
  match r, u with
  | false, false =>
    have W : Quad (z.quarter s tL tR false false) (2 * lam) (z.x0, z.y0) (z.x1, z.y1) (z.cx, z.cy) (z.x7, z.y7) := ⟨Q.fl, fm, Q.fb, fh, Q.l0, l7, m1, mc, Q.b0, b1, h7, hc⟩
    exact (K false false).pts_eq W g0 g1 (fun y _ h => ll y h) (fun y _ h => (ml h).symm) (fun y _ h => bl y h) (fun y _ h => (hl h).symm)
  | true, false =>
    have W : Quad (z.quarter s tL tR true false) (2 * lam) (z.x1, z.y1) (z.x2, z.y2) (z.x3, z.y3) (z.cx, z.cy) := ⟨fm, Q.fr, Q.fb, fh, m1, mc, Q.r2, r3, b1, Q.b2, hc, h3⟩
    exact (K true false).pts_eq W g0 g1 (fun y _ h => (ml h).symm) (fun y _ h => rl y h) (fun y h _ => bu y h) (fun y h _ => (hh h).symm)
  | true, true =>
    have W : Quad (z.quarter s tL tR true true) (2 * lam) (z.cx, z.cy) (z.x3, z.y3) (z.x4, z.y4) (z.x5, z.y5) := ⟨fm, Q.fr, fh, Q.ft, mc, m5, r3, Q.r4, hc, h3, t5, Q.t4⟩
    exact (K true true).pts_eq W g0 g1 (fun y h _ => (mh h).symm) (fun y h _ => ru y h) (fun y h _ => (hh h).symm) (fun y h _ => tu y h)
  | false, true =>
    have W : Quad (z.quarter s tL tR false true) (2 * lam) (z.x7, z.y7) (z.cx, z.cy) (z.x5, z.y5) (z.x6, z.y6) := ⟨Q.fl, fm, fh, Q.ft, l7, Q.l6, mc, m5, h7, hc, Q.t6, t5⟩
    exact (K false true).pts_eq W g0 g1 (fun y h _ => lu y h) (fun y h _ => (mh h).symm) (fun y _ h => (hl h).symm) (fun y _ h => tl y h)

theorem kid_disj (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 4) {r u r' u' : Bool} {p : ℝ × ℝ} (hp : p ∈ (z.kid s tL tR r u).reg.pts) (hp' : p ∈ (z.kid s tL tR r' u').reg.pts) : r = r' ∧ u = u' := by
  rw [quarter_pts hz hk h0 h1] at hp hp'
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hp'
  cases r <;> cases u <;> cases r' <;> cases u' <;> simp only [quarter] at a1 a2 a3 a4 b1 b2 b3 b4 <;> first | exact ⟨rfl, rfl⟩ | (exfalso; linarith)

theorem kid_sub (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 4) (H : z.Nr X Y w h) (hs : |s| ≤ w / 100) (hL : |tL| ≤ h / 100) (hR : |tR| ≤ h / 100) (r u : Bool) :
    (z.kid s tL tR r u).reg.pts ⊆ z.reg.pts := by
  rw [quarter_pts hz hk h0 h1]
  obtain ⟨s1, s2, s3, s4⟩ := H.sides
  have a0 := abs_le.1 H.x0; have a1 := abs_le.1 H.x2; have a2 := abs_le.1 H.x4; have a3 := abs_le.1 H.x6
  have b0 := abs_le.1 H.y0; have b1 := abs_le.1 H.y2; have b2 := abs_le.1 H.y4; have b3 := abs_le.1 H.y6
  have c0 := abs_le.1 H.al; have c1 := abs_le.1 H.be; have c2 := abs_le.1 H.ga; have c3 := abs_le.1 H.ze
  have n1 : |z.x1 - (X + w / 2)| ≤ w / 50 := by unfold x1; rw [abs_le]; constructor <;> linarith [a0.1, a0.2, a1.1, a1.2]
  have n2 : |z.cx - (X + w / 2)| ≤ w / 50 := by unfold cx; rw [abs_le]; constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, c0.1, c0.2, c1.1, c1.2]
  have n3 : |z.x5 - (X + w / 2)| ≤ w / 50 := by unfold x5; rw [abs_le]; constructor <;> linarith [a2.1, a2.2, a3.1, a3.2]
  have n4 : |z.y7 - (Y + h / 2)| ≤ h / 50 := by unfold y7; rw [abs_le]; constructor <;> linarith [b0.1, b0.2, b3.1, b3.2]
  have n5 : |z.cy - (Y + h / 2)| ≤ h / 50 := by unfold cy; rw [abs_le]; constructor <;> linarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, c2.1, c2.2, c3.1, c3.2]
  have n6 : |z.y3 - (Y + h / 2)| ≤ h / 50 := by unfold y3; rw [abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  have m : ∀ y, X + w / 4 ≤ z.mid s tL tR y ∧ z.mid s tL tR y ≤ X + 3 * w / 4 := by
    intro y
    have q1 : X + w / 2 - w / 25 ≤ (z.kid s tL tR false false).reg.r y ∧ (z.kid s tL tR false false).reg.r y ≤ X + w / 2 + w / 25 := bend_near (by linarith : |z.x1 - (X + w / 2)| + |s| ≤ _) (by linarith : |z.cx - (X + w / 2)| + |s| ≤ _)
    have q2 : X + w / 2 - w / 25 ≤ (z.kid s tL tR false true).reg.r y ∧ (z.kid s tL tR false true).reg.r y ≤ X + w / 2 + w / 25 := bend_near (by linarith : |z.cx - (X + w / 2)| + |s| ≤ _) (by linarith : |z.x5 - (X + w / 2)| + |s| ≤ _)
    have := abs_le.1 n2
    unfold mid
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, this.1, this.2, H.w0]
  have m' : ∀ y, Y + h / 4 ≤ z.mih s tL tR y ∧ z.mih s tL tR y ≤ Y + 3 * h / 4 := by
    intro y
    have q1 : Y + h / 2 - h / 25 ≤ (z.kid s tL tR false false).reg.t y ∧ (z.kid s tL tR false false).reg.t y ≤ Y + h / 2 + h / 25 := bend_near (by linarith : |z.y7 - (Y + h / 2)| + |tL| ≤ _) (by linarith : |z.cy - (Y + h / 2)| + |tL| ≤ _)
    have q2 : Y + h / 2 - h / 25 ≤ (z.kid s tL tR true false).reg.t y ∧ (z.kid s tL tR true false).reg.t y ≤ Y + h / 2 + h / 25 := bend_near (by linarith : |z.cy - (Y + h / 2)| + |tR| ≤ _) (by linarith : |z.y3 - (Y + h / 2)| + |tR| ≤ _)
    have := abs_le.1 n5
    unfold mih
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, this.1, this.2, H.h0]
  rintro p ⟨⟨d1, d2⟩, d3, d4⟩
  have w0 := H.w0
  have h0 := H.h0
  have e1 := s1 p.2; have e2 := s2 p.2; have e3 := s3 p.1; have e4 := s4 p.1; have e5 := m p.2; have e6 := m' p.1
  cases r <;> cases u <;> simp only [quarter] at d1 d2 d3 d4 <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end

end Fr

end PlanarLayout
