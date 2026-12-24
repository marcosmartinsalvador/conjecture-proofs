import conjectures.planar_layout_area.KidReg
import conjectures.planar_layout_area.Glue

/-! Canonical pins, and putting the four quarters of a square together. -/

noncomputable section

namespace PlanarLayout

open Reg

/-- a square of the picture -/
structure Sq where
  x : ℝ
  y : ℝ
  L : ℝ

/-- the quarters: `r` for right, `u` for upper -/
def Sq.kid (Q : Sq) (r u : Bool) : Sq := ⟨Q.x + (if r then Q.L / 2 else 0), Q.y + (if u then Q.L / 2 else 0), Q.L / 2⟩

/-- The place where an edge crosses a side of a tile: on a vertical or horizontal line, the middle of the contact, its radius `q`, and the number of the edge in the contact. -/
structure Mark where
  ver : Bool
  x : ℝ
  y : ℝ
  q : ℝ
  n : ℕ

/-- the contact is part of the side `s` of `Q` -/
def On (Q : Sq) (m : Mark) : Side → Prop
  | .L => m.ver = true ∧ m.x = Q.x ∧ Q.y + m.q ≤ m.y ∧ m.y + m.q ≤ Q.y + Q.L
  | .R => m.ver = true ∧ m.x = Q.x + Q.L ∧ Q.y + m.q ≤ m.y ∧ m.y + m.q ≤ Q.y + Q.L
  | .B => m.ver = false ∧ m.y = Q.y ∧ Q.x + m.q ≤ m.x ∧ m.x + m.q ≤ Q.x + Q.L
  | .T => m.ver = false ∧ m.y = Q.y + Q.L ∧ Q.x + m.q ≤ m.x ∧ m.x + m.q ≤ Q.x + Q.L

/-- the level of a mark on the side `s` of the frame `z` of `Q` -/
def lev (Q : Sq) (z : Fr) (m : Mark) : Side → ℝ
  | .L => z.y0 + (z.y6 - z.y0) * ((m.y - Q.y) / Q.L)
  | .R => z.y2 + (z.y4 - z.y2) * ((m.y - Q.y) / Q.L)
  | .B => z.x0 + (z.x2 - z.x0) * ((m.x - Q.x) / Q.L)
  | .T => z.x6 + (z.x4 - z.x6) * ((m.x - Q.x) / Q.L)

open Classical in
/-- the side of a mark -/
def sideOf (Q : Sq) (m : Mark) : Side := if m.ver then (if m.x = Q.x then .L else .R) else (if m.y = Q.y then .B else .T)

/-- the canonical pin -/
def cpin (Q : Sq) (z : Fr) (m : Mark) : Pin := (sideOf Q m, ⌊lev Q z m (sideOf Q m)⌋ + m.n)

theorem On.side {Q : Sq} {m : Mark} {s : Side} (h : On Q m s) (hL : 0 < Q.L) : sideOf Q m = s := by
  unfold sideOf
  cases s <;> obtain ⟨h1, h2, -, -⟩ := h
  · rw [h1, if_pos rfl, if_pos h2]
  · rw [h1, if_pos rfl, if_neg (by linarith [h2] : ¬ m.x = Q.x)]
  · rw [h1, if_neg Bool.false_ne_true, if_pos h2]
  · rw [h1, if_neg Bool.false_ne_true, if_neg (by linarith [h2] : ¬ m.y = Q.y)]

theorem On.cpin {Q : Sq} {z : Fr} {m : Mark} {s : Side} (h : On Q m s) (hL : 0 < Q.L) : cpin Q z m = (s, ⌊lev Q z m s⌋ + m.n) := by
  unfold PlanarLayout.cpin; rw [h.side hL]

variable {Q : Sq} {z : Fr} {m : Mark} {lam X Y w h s tL tR : ℝ}

/-- a row that belongs to a contact stays between the ends of the contact -/
theorem row_range {a b t d : ℝ} {n : ℕ} (hab : a ≤ b) (h1 : d ≤ t) (h2 : t + d ≤ 1) (h : (n : ℝ) + 1 ≤ (b - a) * d) : a ≤ ((⌊a + (b - a) * t⌋ + n : ℤ) : ℝ) ∧ ((⌊a + (b - a) * t⌋ + n : ℤ) : ℝ) ≤ b := by
  have e1 := Int.floor_le (a + (b - a) * t)
  have e2 := Int.lt_floor_add_one (a + (b - a) * t)
  have k1 : (b - a) * d ≤ (b - a) * t := mul_le_mul_of_nonneg_left h1 (by linarith)
  have k2 : (b - a) * t ≤ (b - a) * (1 - d) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  constructor
  · linarith
  · linarith

theorem half_eq {y L p q : ℝ} (hq : 0 < q) {u u' : Bool} (a1 : y + (if u then L / 2 else 0) + q ≤ p) (a2 : p + q ≤ y + (if u then L / 2 else 0) + L / 2)
    (b1 : y + (if u' then L / 2 else 0) + q ≤ p) (b2 : p + q ≤ y + (if u' then L / 2 else 0) + L / 2) : u = u' := by
  cases u <;> cases u' <;> simp only [if_true, if_false, Bool.false_eq_true] at a1 a2 b1 b2 <;> first | rfl | (exfalso; linarith)

/-- On which sides two different quarters can meet. -/
theorem On.meet (hL : 0 < Q.L) (hq : 0 < m.q) {r u r' u' : Bool} (hne : ¬ (r = r' ∧ u = u')) {σ σ' : Side} (h1 : On (Q.kid r u) m σ) (h2 : On (Q.kid r' u') m σ') :
    (r = false ∧ r' = true ∧ u' = u ∧ σ = .R ∧ σ' = .L) ∨ (r = true ∧ r' = false ∧ u' = u ∧ σ = .L ∧ σ' = .R) ∨
    (u = false ∧ u' = true ∧ r' = r ∧ σ = .T ∧ σ' = .B) ∨ (u = true ∧ u' = false ∧ r' = r ∧ σ = .B ∧ σ' = .T) := by
  cases σ <;> cases σ' <;> obtain ⟨a1, a2, a3, a4⟩ := h1 <;> obtain ⟨b1, b2, b3, b4⟩ := h2 <;>
    first | (rw [a1] at b1; exact absurd b1 (by decide)) | skip
  all_goals
    have e := half_eq hq a3 a4 b3 b4
    subst e
    simp only [Sq.kid] at a2 b2
    rw [a2] at b2
  · cases r <;> cases r' <;> simp only [if_true, if_false, Bool.false_eq_true] at b2 <;> first | exact absurd ⟨rfl, rfl⟩ hne | (exfalso; linarith)
  · cases r <;> cases r' <;> simp only [if_true, if_false, Bool.false_eq_true] at b2 <;> first | exact absurd ⟨rfl, rfl⟩ hne | (exfalso; linarith) | simp
  · cases r <;> cases r' <;> simp only [if_true, if_false, Bool.false_eq_true] at b2 <;> first | exact absurd ⟨rfl, rfl⟩ hne | (exfalso; linarith) | simp
  · cases r <;> cases r' <;> simp only [if_true, if_false, Bool.false_eq_true] at b2 <;> first | exact absurd ⟨rfl, rfl⟩ hne | (exfalso; linarith)
  · cases u <;> cases u' <;> simp only [if_true, if_false, Bool.false_eq_true] at b2 <;> first | exact absurd ⟨rfl, rfl⟩ hne | (exfalso; linarith)
  · cases u <;> cases u' <;> simp only [if_true, if_false, Bool.false_eq_true] at b2 <;> first | exact absurd ⟨rfl, rfl⟩ hne | (exfalso; linarith) | simp
  · cases u <;> cases u' <;> simp only [if_true, if_false, Bool.false_eq_true] at b2 <;> first | exact absurd ⟨rfl, rfl⟩ hne | (exfalso; linarith) | simp
  · cases u <;> cases u' <;> simp only [if_true, if_false, Bool.false_eq_true] at b2 <;> first | exact absurd ⟨rfl, rfl⟩ hne | (exfalso; linarith)

theorem step_right (V W : Reg) (c : ℤ) (h : V.r c = W.l c) : GridStep (V.pt (.R, c)) (W.pt (.L, c)) := by
  right; refine ⟨rfl, Or.inl ?_⟩
  change ⌊W.l c⌋ + 1 = ⌊V.r c⌋ + 1; rw [h]

theorem step_up (V W : Reg) (c : ℤ) (h : V.t c = W.b c) : GridStep (V.pt (.T, c)) (W.pt (.B, c)) := by
  left; refine ⟨rfl, Or.inl ?_⟩
  change ⌊W.b c⌋ + 1 = ⌊V.t c⌋ + 1; rw [h]

/-- Two different quarters meet in the pins of a common mark. -/
theorem inner_step (hL : 0 < Q.L) (hq : 0 < m.q) {r u r' u' : Bool} (hne : ¬ (r = r' ∧ u = u')) {σ σ' : Side} (h1 : On (Q.kid r u) m σ) (h2 : On (Q.kid r' u') m σ') :
    GridStep ((z.kid s tL tR r u).reg.pt (cpin (Q.kid r u) (z.kid s tL tR r u) m)) ((z.kid s tL tR r' u').reg.pt (cpin (Q.kid r' u') (z.kid s tL tR r' u') m)) := by
  have hL' : ∀ r u, 0 < (Q.kid r u).L := fun _ _ => half_pos hL
  rw [h1.cpin (hL' _ _), h2.cpin (hL' _ _)]
  rcases h1.meet hL hq hne h2 with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases u' <;> exact step_right _ _ _ rfl
  · cases u' <;> exact (step_right _ _ _ rfl).symm
  · cases r' <;> exact step_up _ _ _ rfl
  · cases r' <;> exact (step_up _ _ _ rfl).symm

theorem lev_sub {a b t d q p L : ℝ} {n : ℕ} (hL : 0 < L) (hab : a ≤ b) (h1 : p + q ≤ t) (h2 : t + q ≤ p + L) (h : (n : ℝ) + 1 ≤ (b - a) * (q / L)) :
    a ≤ ((⌊a + (b - a) * ((t - p) / L)⌋ + n : ℤ) : ℝ) ∧ ((⌊a + (b - a) * ((t - p) / L)⌋ + n : ℤ) : ℝ) ≤ b := by
  refine row_range hab (div_le_div_of_nonneg_right (by linarith) hL.le) ?_ h
  rw [← add_div, div_le_one hL]; linarith

/-- A mark on the border of the square has the same pin in its quarter. -/
theorem outer_pin (hL : 0 < Q.L) (hq : 0 < m.q) (hz : z.Fl lam) (H : z.Nr X Y w h) (n1 : (m.n : ℝ) + 1 ≤ m.q * w / (2 * Q.L)) (n2 : (m.n : ℝ) + 1 ≤ m.q * h / (2 * Q.L))
    {r u : Bool} {σ σ' : Side} (h1 : On (Q.kid r u) m σ) (h2 : On Q m σ') :
    (z.kid s tL tR r u).reg.pt (cpin (Q.kid r u) (z.kid s tL tR r u) m) = z.reg.pt (cpin Q z m) := by
  have hL' : 0 < (Q.kid r u).L := half_pos hL
  have a0 := abs_le.1 H.x0; have a1 := abs_le.1 H.x2; have a2 := abs_le.1 H.x4; have a3 := abs_le.1 H.x6
  have b0 := abs_le.1 H.y0; have b1 := abs_le.1 H.y2; have b2 := abs_le.1 H.y4; have b3 := abs_le.1 H.y6
  have w0 := H.w0
  have h0 := H.h0
  -- lengths of the half sides
  have big : ∀ {a b l : ℝ}, l / 4 ≤ b - a → (m.n : ℝ) + 1 ≤ m.q * l / (2 * Q.L) → (m.n : ℝ) + 1 ≤ (b - a) * (m.q / (Q.L / 2)) := by
    intro a b l hl hn
    refine hn.trans ?_
    rw [show m.q * l / (2 * Q.L) = l / 4 * (m.q / (Q.L / 2)) by field_simp; ring]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  have same : σ = σ' := by
    cases σ <;> cases σ' <;> obtain ⟨c1, c2, c3, c4⟩ := h1 <;> obtain ⟨d1, d2, d3, d4⟩ := h2 <;>
      first | rfl | (rw [c1] at d1; exact absurd d1 (by decide)) | skip
    all_goals
      exfalso
      simp only [Sq.kid] at c2
      rw [d2] at c2
      cases r <;> cases u <;> simp only [if_true, if_false, Bool.false_eq_true] at c2 <;> linarith
  subst same
  rw [h1.cpin hL', h2.cpin hL]
  cases σ
  · obtain ⟨c1, c2, c3, c4⟩ := h1
    obtain ⟨d1, d2, d3, d4⟩ := h2
    have hr : r = false := by
      cases r
      · rfl
      · simp only [Sq.kid, if_true] at c2; exfalso; linarith
    subst hr
    cases u
    · have e : lev (Q.kid false false) (z.kid s tL tR false false) m .L = lev Q z m .L := by
        simp only [lev, Sq.kid, Fr.kid, Fr.y7, if_false, Bool.false_eq_true]; field_simp; ring
      have R := (lev_sub (d := 0) hL' (a := z.y0) (b := z.y7) (by unfold Fr.y7; linarith) c3 (by linarith) (big (by unfold Fr.y7; linarith) n2)).2
      change (((⌊lev (Q.kid false false) (z.kid s tL tR false false) m .L⌋ + m.n : ℤ) : ℝ)) ≤ z.y7 at R
      rw [e] at R ⊢
      change (⌊bend z.y0 z.y7 z.x0 z.x7 0 _⌋ + 1, _) = (⌊bend z.y0 z.y6 z.x0 z.x6 z.be _⌋ + 1, _)
      rw [show bend z.y0 z.y7 z.x0 z.x7 0 _ = _ from bend_lower hz.hl R]
    · have e : lev (Q.kid false true) (z.kid s tL tR false true) m .L = lev Q z m .L := by
        simp only [lev, Sq.kid, Fr.kid, Fr.y7, if_true, if_false, Bool.false_eq_true]; field_simp; ring
      have R := (lev_sub (d := 0) hL' (a := z.y7) (b := z.y6) (by unfold Fr.y7; linarith) c3 (by linarith) (big (by unfold Fr.y7; linarith) n2)).1
      change z.y7 ≤ (((⌊lev (Q.kid false true) (z.kid s tL tR false true) m .L⌋ + m.n : ℤ) : ℝ)) at R
      rw [e] at R ⊢
      change (⌊bend z.y7 z.y6 z.x7 z.x6 0 _⌋ + 1, _) = (⌊bend z.y0 z.y6 z.x0 z.x6 z.be _⌋ + 1, _)
      rw [show bend z.y7 z.y6 z.x7 z.x6 0 _ = _ from bend_upper hz.hl R]
  · obtain ⟨c1, c2, c3, c4⟩ := h1
    obtain ⟨d1, d2, d3, d4⟩ := h2
    have hr : r = true := by
      cases r
      · simp only [Sq.kid, if_false, Bool.false_eq_true] at c2; exfalso; linarith
      · rfl
    subst hr
    cases u
    · have e : lev (Q.kid true false) (z.kid s tL tR true false) m .R = lev Q z m .R := by
        simp only [lev, Sq.kid, Fr.kid, Fr.y3, if_false, Bool.false_eq_true]; field_simp; ring
      have R := (lev_sub (d := 0) hL' (a := z.y2) (b := z.y3) (by unfold Fr.y3; linarith) c3 (by linarith) (big (by unfold Fr.y3; linarith) n2)).2
      change (((⌊lev (Q.kid true false) (z.kid s tL tR true false) m .R⌋ + m.n : ℤ) : ℝ)) ≤ z.y3 at R
      rw [e] at R ⊢
      change (⌊bend z.y2 z.y3 z.x2 z.x3 0 _⌋, _) = (⌊bend z.y2 z.y4 z.x2 z.x4 z.al _⌋, _)
      rw [show bend z.y2 z.y3 z.x2 z.x3 0 _ = _ from bend_lower hz.hr R]
    · have e : lev (Q.kid true true) (z.kid s tL tR true true) m .R = lev Q z m .R := by
        simp only [lev, Sq.kid, Fr.kid, Fr.y3, if_true]; field_simp; ring
      have R := (lev_sub (d := 0) hL' (a := z.y3) (b := z.y4) (by unfold Fr.y3; linarith) c3 (by linarith) (big (by unfold Fr.y3; linarith) n2)).1
      change z.y3 ≤ (((⌊lev (Q.kid true true) (z.kid s tL tR true true) m .R⌋ + m.n : ℤ) : ℝ)) at R
      rw [e] at R ⊢
      change (⌊bend z.y3 z.y4 z.x3 z.x4 0 _⌋, _) = (⌊bend z.y2 z.y4 z.x2 z.x4 z.al _⌋, _)
      rw [show bend z.y3 z.y4 z.x3 z.x4 0 _ = _ from bend_upper hz.hr R]
  · obtain ⟨c1, c2, c3, c4⟩ := h1
    obtain ⟨d1, d2, d3, d4⟩ := h2
    have hr : u = false := by
      cases u
      · rfl
      · simp only [Sq.kid, if_true] at c2; exfalso; linarith
    subst hr
    cases r
    · have e : lev (Q.kid false false) (z.kid s tL tR false false) m .B = lev Q z m .B := by
        simp only [lev, Sq.kid, Fr.kid, Fr.x1, if_false, Bool.false_eq_true]; field_simp; ring
      have R := (lev_sub (d := 0) hL' (a := z.x0) (b := z.x1) (by unfold Fr.x1; linarith) c3 (by linarith) (big (by unfold Fr.x1; linarith) n1)).2
      change (((⌊lev (Q.kid false false) (z.kid s tL tR false false) m .B⌋ + m.n : ℤ) : ℝ)) ≤ z.x1 at R
      rw [e] at R ⊢
      change (_, ⌊bend z.x0 z.x1 z.y0 z.y1 0 _⌋ + 1) = (_, ⌊bend z.x0 z.x2 z.y0 z.y2 z.ga _⌋ + 1)
      rw [show bend z.x0 z.x1 z.y0 z.y1 0 _ = _ from bend_lower hz.hb R]
    · have e : lev (Q.kid true false) (z.kid s tL tR true false) m .B = lev Q z m .B := by
        simp only [lev, Sq.kid, Fr.kid, Fr.x1, if_true, if_false, Bool.false_eq_true]; field_simp; ring
      have R := (lev_sub (d := 0) hL' (a := z.x1) (b := z.x2) (by unfold Fr.x1; linarith) c3 (by linarith) (big (by unfold Fr.x1; linarith) n1)).1
      change z.x1 ≤ (((⌊lev (Q.kid true false) (z.kid s tL tR true false) m .B⌋ + m.n : ℤ) : ℝ)) at R
      rw [e] at R ⊢
      change (_, ⌊bend z.x1 z.x2 z.y1 z.y2 0 _⌋ + 1) = (_, ⌊bend z.x0 z.x2 z.y0 z.y2 z.ga _⌋ + 1)
      rw [show bend z.x1 z.x2 z.y1 z.y2 0 _ = _ from bend_upper hz.hb R]
  · obtain ⟨c1, c2, c3, c4⟩ := h1
    obtain ⟨d1, d2, d3, d4⟩ := h2
    have hr : u = true := by
      cases u
      · simp only [Sq.kid, if_false, Bool.false_eq_true] at c2; exfalso; linarith
      · rfl
    subst hr
    have e5 : z.x5 = (z.x6 + z.x4) / 2 := by unfold Fr.x5; ring
    have e5' : z.y5 = (z.y6 + z.y4) / 2 + z.ze := by unfold Fr.y5; ring
    have tl : ∀ y ≤ z.x5, bend z.x6 z.x5 z.y6 z.y5 0 y = bend z.x6 z.x4 z.y6 z.y4 z.ze y := fun y hy => by rw [e5, e5']; exact bend_lower hz.ht (by rw [← e5]; exact hy)
    have tu : ∀ y ≥ z.x5, bend z.x5 z.x4 z.y5 z.y4 0 y = bend z.x6 z.x4 z.y6 z.y4 z.ze y := fun y hy => by rw [e5, e5']; exact bend_upper hz.ht (by rw [← e5]; exact hy)
    cases r
    · have e : lev (Q.kid false true) (z.kid s tL tR false true) m .T = lev Q z m .T := by
        simp only [lev, Sq.kid, Fr.kid, Fr.x5, if_false, Bool.false_eq_true]; field_simp; ring
      have R := (lev_sub (d := 0) hL' (a := z.x6) (b := z.x5) (by unfold Fr.x5; linarith) c3 (by linarith) (big (by unfold Fr.x5; linarith) n1)).2
      change (((⌊lev (Q.kid false true) (z.kid s tL tR false true) m .T⌋ + m.n : ℤ) : ℝ)) ≤ z.x5 at R
      rw [e] at R ⊢
      change (_, ⌊bend z.x6 z.x5 z.y6 z.y5 0 _⌋) = (_, ⌊bend z.x6 z.x4 z.y6 z.y4 z.ze _⌋)
      rw [tl _ R]
    · have e : lev (Q.kid true true) (z.kid s tL tR true true) m .T = lev Q z m .T := by
        simp only [lev, Sq.kid, Fr.kid, Fr.x5, if_true]; field_simp; ring
      have R := (lev_sub (d := 0) hL' (a := z.x5) (b := z.x4) (by unfold Fr.x5; linarith) c3 (by linarith) (big (by unfold Fr.x5; linarith) n1)).1
      change z.x5 ≤ (((⌊lev (Q.kid true true) (z.kid s tL tR true true) m .T⌋ + m.n : ℤ) : ℝ)) at R
      rw [e] at R ⊢
      change (_, ⌊bend z.x5 z.x4 z.y5 z.y4 0 _⌋) = (_, ⌊bend z.x6 z.x4 z.y6 z.y4 z.ze _⌋)
      rw [tu _ R]

section
variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E}

/-- Disjoint regions whose pins match. -/
theorem emb_union {ι : Type*} [Nonempty ι] {S : ι → Finset N} {T : Finset N} (hT : ∀ x, x ∈ T ↔ ∃ i, x ∈ S i) (hS : ∀ i j x, x ∈ S i → x ∈ S j → i = j)
    {V : ι → Reg} {V0 : Reg} {π : ι → Sym2 N → Pin} {π0 : Sym2 N → Pin} (sub : ∀ i, (V i).lat ⊆ V0.lat) (disj : ∀ i j p, p ∈ (V i).lat → p ∈ (V j).lat → i = j)
    (inner : ∀ i j, i ≠ j → ∀ e ∈ cut G (S i), e ∈ cut G (S j) → GridStep ((V i).pt (π i e)) ((V j).pt (π j e)))
    (outer : ∀ i, ∀ e ∈ cut G (S i), e ∈ cut G T → (V i).pt (π i e) = V0.pt (π0 e))
    (hE : ∀ i, Emb G (S i) (V i) (π i)) : Emb G T V0 π0 := by
  classical
  choose pos U a b c d using hE
  let ix : N → ι := fun x => if hx : ∃ i, x ∈ S i then hx.choose else Classical.arbitrary ι
  have ixs : ∀ {x i}, x ∈ S i → ix x = i := by
    intro x i hx
    have hx' : ∃ i, x ∈ S i := ⟨i, hx⟩
    simp only [ix, dif_pos hx']
    exact hS _ _ _ hx'.choose_spec hx
  let P : N → ℤ × ℤ := fun x => pos (ix x) x
  have Pe : ∀ {x i}, x ∈ S i → P x = pos i x := by
    intro x i hx; simp only [P, ixs hx]
  let W : E → Set (ℤ × ℤ) := fun l => {p | ∃ i, p ∈ U i l}
  have sW : ∀ i l, U i l ⊆ W l := fun i l p hp => ⟨i, hp⟩
  refine ⟨P, W, ?_, ?_, ?_, ?_⟩
  · rintro l p ⟨i, hp⟩; exact sub i (a i l hp)
  · intro p
    by_cases hp : ∃ i, p ∈ (V i).lat
    · obtain ⟨i, hp⟩ := hp
      refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (b i p)
      rintro l ⟨j, h'⟩
      obtain rfl := disj j i p (a j l h') hp
      exact h'
    · have : {l | p ∈ W l} = ∅ := by
        ext l; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨i, h'⟩; exact hp ⟨i, a i l h'⟩
      rw [this]; simp
  · intro x hx y hy hxy
    obtain ⟨i, hx'⟩ := (hT x).1 hx
    obtain ⟨j, hy'⟩ := (hT y).1 hy
    rw [Pe hx', Pe hy']
    by_cases hh : i = j
    · subst hh
      exact (c i x hx' y hy' hxy).mono (sW _ _)
    · have n1 : y ∉ S i := fun h' => hh (hS _ _ _ h' hy')
      have n2 : x ∉ S j := fun h' => hh (hS _ _ _ hx' h')
      have j1 := (d i x hx' y n1 hxy).mono (sW _ _)
      have j2 := d j y hy' x n2 hxy.symm
      rw [Sym2.eq_swap] at j2
      have j2 := j2.mono (sW _ _)
      exact (j1.step (inner i j hh _ (mem_cut.2 ⟨hxy, Or.inl ⟨hx', n1⟩⟩) (mem_cut.2 ⟨hxy, Or.inr ⟨hy', n2⟩⟩)) j2.right_mem).trans j2.symm
  · intro x hx y hy hxy
    obtain ⟨i, hx'⟩ := (hT x).1 hx
    have n1 : y ∉ S i := fun h' => hy ((hT y).2 ⟨i, h'⟩)
    rw [Pe hx', ← outer i _ (mem_cut.2 ⟨hxy, Or.inl ⟨hx', n1⟩⟩) (mem_cut.2 ⟨hxy, Or.inl ⟨hx, hy⟩⟩)]
    exact (d i x hx' y n1 hxy).mono (sW _ _)

/-- **Four quarters put together.** -/
theorem quad_emb {mk : Sym2 N → Mark} {S : Bool × Bool → Finset N} {T : Finset N} (hT : ∀ x, x ∈ T ↔ ∃ i, x ∈ S i)
    (hS : ∀ i j x, x ∈ S i → x ∈ S j → i = j) (hL : 0 < Q.L) (hz : z.Fl lam) (hk : ∀ r u, (z.kid s tL tR r u).Fl lam) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 4)
    (H : z.Nr X Y w h) (hs : |s| ≤ w / 100) (hl : |tL| ≤ h / 100) (hr : |tR| ≤ h / 100)
    (hq : ∀ i, ∀ e ∈ cut G (S i), 0 < (mk e).q ∧ ((mk e).n : ℝ) + 1 ≤ (mk e).q * w / (2 * Q.L) ∧ ((mk e).n : ℝ) + 1 ≤ (mk e).q * h / (2 * Q.L))
    (bK : ∀ i, ∀ e ∈ cut G (S i), ∃ σ, On (Q.kid i.1 i.2) (mk e) σ) (bQ : ∀ e ∈ cut G T, ∃ σ, On Q (mk e) σ)
    (hE : ∀ i, Emb G (S i) (z.kid s tL tR i.1 i.2).reg (fun e => cpin (Q.kid i.1 i.2) (z.kid s tL tR i.1 i.2) (mk e))) :
    Emb G T z.reg (fun e => cpin Q z (mk e)) := by
  refine emb_union hT hS (V := fun i => (z.kid s tL tR i.1 i.2).reg) (π := fun i e => cpin (Q.kid i.1 i.2) (z.kid s tL tR i.1 i.2) (mk e)) ?_ ?_ ?_ ?_ hE
  · intro i p hp
    exact mem_lat.2 (Fr.kid_sub hz hk h0 h1 H hs hl hr i.1 i.2 (mem_lat.1 hp))
  · rintro ⟨r, u⟩ ⟨r', u'⟩ p hp hp'
    obtain ⟨e1, e2⟩ := Fr.kid_disj hz hk h0 h1 (mem_lat.1 hp) (mem_lat.1 hp')
    exact Prod.ext e1 e2
  · rintro ⟨r, u⟩ ⟨r', u'⟩ hne e he he'
    obtain ⟨σ, o1⟩ := bK _ e he
    obtain ⟨σ', o2⟩ := bK _ e he'
    exact inner_step hL (hq _ e he).1 (fun hh => hne (Prod.ext hh.1 hh.2)) o1 o2
  · rintro ⟨r, u⟩ e he he'
    obtain ⟨σ, o1⟩ := bK _ e he
    obtain ⟨σ', o2⟩ := bQ e he'
    obtain ⟨q1, q2, q3⟩ := hq _ e he
    exact outer_pin hL q1 hz H q2 q3 o1 o2

end

end PlanarLayout
