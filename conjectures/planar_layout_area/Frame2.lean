import conjectures.planar_layout_area.Frame

/-! One quarter is less distorted than the whole; how the kinks depend on the areas. -/

noncomputable section

namespace PlanarLayout

namespace Fr

variable (z : Fr)

theorem half_sq (S d : ℝ) : (S / 2 + d) ^ 2 ≤ 12 / 25 * S ^ 2 + 3 * d ^ 2 := by nlinarith [sq_nonneg (S * (23 / 50) - d), sq_nonneg S, sq_nonneg d]

theorem quarter_sq (t a b : ℝ) : (t / 4 + (a - b) / 2) ^ 2 ≤ t ^ 2 / 8 + (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (t / 4 - (a - b) / 2), sq_nonneg (a + b)]

theorem quarter_aux (S1 S2 S3 S4 d1 d2 d3 d4 tx ty a b c d r1 r4 r2 r T1 T2 : ℝ) (hr : r = r4 ∨ r = r2)
    (hd : d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2 ≤ (ty / 4 + r1) ^ 2 + (tx ^ 2 + ty ^ 2) / 8 + ((tx / 4 + r4) ^ 2 + (tx / 4 + r2) ^ 2) / 2 + 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2))
    (h1 : T1 ^ 2 ≤ tx ^ 2 / 8 + (a ^ 2 + b ^ 2)) (h2 : T2 ^ 2 ≤ ty ^ 2 / 8 + (c ^ 2 + d ^ 2)) :
    (S1 / 2 + d1) ^ 2 + (S2 / 2 + d2) ^ 2 + (S3 / 2 + d3) ^ 2 + (S4 / 2 + d4) ^ 2 + 64 * (T1 ^ 2 + T2 ^ 2 + 5 / 2 * ((ty / 4 + r1) ^ 2 + (tx / 4 + r) ^ 2)) ≤
      12 / 25 * (S1 ^ 2 + S2 ^ 2 + S3 ^ 2 + S4 ^ 2 + 64 * (tx ^ 2 + ty ^ 2 + 5 / 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2))) + 10000 * (r1 ^ 2 + r4 ^ 2 + r2 ^ 2) := by
  have := half_sq S1 d1
  have := half_sq S2 d2
  have := half_sq S3 d3
  have := half_sq S4 d4
  have := sq_split ty r1
  have := sq_split tx r4
  have := sq_split tx r2
  have p1 := sq_nonneg tx
  have p2 := sq_nonneg ty
  have p3 := sq_nonneg a
  have p4 := sq_nonneg b
  have p5 := sq_nonneg c
  have p6 := sq_nonneg d
  have q1 := sq_nonneg r1
  have q4 := sq_nonneg r4
  have q2 := sq_nonneg r2
  rcases hr with rfl | rfl <;> linarith

/-- A quarter is less distorted than the whole, up to the error in the areas. -/
theorem Psi_kid (l r1 r4 r2 : ℝ) (r u : Bool) : (z.kid (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2) r u).Psi (l / 2) ≤ 12 / 25 * z.Psi l + 10000 * (r1 ^ 2 + r4 ^ 2 + r2 ^ 2) := by
  have h := dev_sum z.tx z.ty z.al z.be z.ga z.ze (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2)
  have pos : ∀ a b c d : ℝ, 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := fun a b c d => by positivity
  have g1 := pos (4 * (z.ty / 4 + r1) - z.tx) (6 * z.ga - z.ty + 2 * z.ze) (2 * z.al + 6 * z.be - z.tx) (4 * (z.tx / 4 + r4) - z.ty)
  have g2 := pos (4 * (z.ty / 4 + r1) + z.tx) (6 * z.ga + z.ty + 2 * z.ze) (6 * z.al + 2 * z.be + z.tx) (4 * (z.tx / 4 + r2) + z.ty)
  have g3 := pos (4 * (z.ty / 4 + r1) - z.tx) (2 * z.ga - z.ty + 6 * z.ze) (6 * z.al + 2 * z.be - z.tx) (4 * (z.tx / 4 + r2) - z.ty)
  have g4 := pos (4 * (z.ty / 4 + r1) + z.tx) (2 * z.ga + z.ty + 6 * z.ze) (2 * z.al + 6 * z.be + z.tx) (4 * (z.tx / 4 + r4) + z.ty)
  have q1 := quarter_sq z.tx z.al z.be
  have q2 := quarter_sq z.tx z.be z.al
  have q3 := quarter_sq z.ty z.ga z.ze
  have q4 := quarter_sq z.ty z.ze z.ga
  match r, u with
  | false, false =>
    refine le_trans (le_of_eq ?_) (quarter_aux (z.sxx l) z.sxy z.syx (z.syy l) ((4 * (z.ty / 4 + r1) - z.tx) / 8) ((6 * z.ga - z.ty + 2 * z.ze) / 8) ((2 * z.al + 6 * z.be - z.tx) / 8) ((4 * (z.tx / 4 + r4) - z.ty) / 8)
      z.tx z.ty z.al z.be z.ga z.ze r1 r4 r2 r4 (z.tx / 4 + (z.al - z.be) / 2) (z.ty / 4 + (z.ze - z.ga) / 2) (Or.inl rfl) ?_ q1 (by linarith))
    · simp only [kid, Psi, Q, sxx, sxy, syx, syy, x1, y1, x3, y3, x5, y5, x7, y7, cx, cy, tx, ty]; ring
    · simp only [div_pow]; linarith
  | true, false =>
    refine le_trans (le_of_eq ?_) (quarter_aux (z.sxx l) z.sxy z.syx (z.syy l) (-(4 * (z.ty / 4 + r1) + z.tx) / 8) (-(6 * z.ga + z.ty + 2 * z.ze) / 8) ((6 * z.al + 2 * z.be + z.tx) / 8) ((4 * (z.tx / 4 + r2) + z.ty) / 8)
      z.tx z.ty z.al z.be z.ga z.ze r1 r4 r2 r2 (z.tx / 4 + (z.al - z.be) / 2) (z.ty / 4 + (z.ga - z.ze) / 2) (Or.inr rfl) ?_ q1 q3)
    · simp only [kid, Psi, Q, sxx, sxy, syx, syy, x1, y1, x3, y3, x5, y5, x7, y7, cx, cy, tx, ty]; ring
    · simp only [div_pow, neg_sq]; linarith
  | true, true =>
    refine le_trans (le_of_eq ?_) (quarter_aux (z.sxx l) z.sxy z.syx (z.syy l) (-(4 * (z.ty / 4 + r1) - z.tx) / 8) (-(2 * z.ga - z.ty + 6 * z.ze) / 8) (-(6 * z.al + 2 * z.be - z.tx) / 8) (-(4 * (z.tx / 4 + r2) - z.ty) / 8)
      z.tx z.ty z.al z.be z.ga z.ze r1 r4 r2 r2 (z.tx / 4 + (z.be - z.al) / 2) (z.ty / 4 + (z.ga - z.ze) / 2) (Or.inr rfl) ?_ (by linarith) q3)
    · simp only [kid, Psi, Q, sxx, sxy, syx, syy, x1, y1, x3, y3, x5, y5, x7, y7, cx, cy, tx, ty]; ring
    · simp only [div_pow, neg_sq]; linarith
  | false, true =>
    refine le_trans (le_of_eq ?_) (quarter_aux (z.sxx l) z.sxy z.syx (z.syy l) ((4 * (z.ty / 4 + r1) + z.tx) / 8) ((2 * z.ga + z.ty + 6 * z.ze) / 8) (-(2 * z.al + 6 * z.be + z.tx) / 8) (-(4 * (z.tx / 4 + r4) + z.ty) / 8)
      z.tx z.ty z.al z.be z.ga z.ze r1 r4 r2 r4 (z.tx / 4 + (z.be - z.al) / 2) (z.ty / 4 + (z.ze - z.ga) / 2) (Or.inl rfl) ?_ (by linarith) (by linarith))
    · simp only [kid, Psi, Q, sxx, sxy, syx, syy, x1, y1, x3, y3, x5, y5, x7, y7, cx, cy, tx, ty]; ring
    · simp only [div_pow, neg_sq]; linarith

/-- The first kink, as a function of the area of the left half. -/
theorem kink_s (l s s4 s2 X : ℝ) (h : (z.kid s s4 s2 false false).area + (z.kid s s4 s2 false true).area = X) :
    z.H * (s - z.ty / 4) = 2 * (X - z.area / 2) + ((z.sxx l - z.syy l - (z.al - z.be) / 2 - (z.ze - z.ga) / 2) * z.ty - z.sxy * z.tx + 4 * z.syx * (z.ga + z.ze) + (z.al - z.be) * z.ty + 2 * (z.al + z.be) * (z.ga - z.ze)) / 4 := by
  subst h
  simp only [kid, area, sxx, sxy, syx, syy, tx, ty, H, x1, y1, x3, y3, x5, y5, x7, y7, cx, cy]; ring

/-- The kink in the left half. -/
theorem kink_l (l s s4 s2 X Y : ℝ) (h : (z.kid s s4 s2 false false).area + (z.kid s s4 s2 false true).area = X) (h' : (z.kid s s4 s2 false false).area = Y) :
    z.H' * (s4 - z.tx / 4) = 4 * (Y - X / 2) + ((z.syy l - z.sxx l + (z.ze - z.ga) / 2 - (z.al - z.be) / 2) * z.tx + (z.sxy * (2 * z.al + 6 * z.be) + (2 * z.al + 6 * z.be) * (z.ga + z.ze) + 2 * z.syx * (z.ga - z.ze) - z.syx * z.ty)) / 4 := by
  subst h; subst h'
  simp only [kid, area, sxx, sxy, syx, syy, tx, ty, H', x1, y1, x3, y3, x5, y5, x7, y7, cx, cy]; ring

/-- The kink in the right half. -/
theorem kink_r (l s s4 s2 X Y : ℝ) (h : (z.kid s s4 s2 true false).area + (z.kid s s4 s2 true true).area = X) (h' : (z.kid s s4 s2 true false).area = Y) :
    z.H' * (s2 - z.tx / 4) = 4 * (Y - X / 2) + ((z.syy l - z.sxx l + (z.ze - z.ga) / 2 - (z.al - z.be) / 2) * z.tx + (z.sxy * (6 * z.al + 2 * z.be) - (6 * z.al + 2 * z.be) * (z.ga + z.ze) - 2 * z.syx * (z.ga - z.ze) - z.syx * z.ty)) / 4 := by
  subst h; subst h'
  simp only [kid, area, sxx, sxy, syx, syy, tx, ty, H', x1, y1, x3, y3, x5, y5, x7, y7, cx, cy]; ring

end Fr

end PlanarLayout
