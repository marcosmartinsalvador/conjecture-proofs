import Mathlib

/-! Frames: a square of the picture is laid out as a quadrilateral whose sides have one kink in the middle.
Here only the numbers: areas, the distortion `Psi`, and one step of the subdivision. -/

noncomputable section

namespace PlanarLayout

/-- The images of the corners (lower left 0, lower right 2, upper right 4, upper left 6) and the kinks of the right, left, lower and upper side. -/
@[ext] structure Fr where
  x0 : ℝ
  y0 : ℝ
  x2 : ℝ
  y2 : ℝ
  x4 : ℝ
  y4 : ℝ
  x6 : ℝ
  y6 : ℝ
  al : ℝ
  be : ℝ
  ga : ℝ
  ze : ℝ

namespace Fr

variable (z : Fr)

def x1 : ℝ := (z.x0 + z.x2) / 2
def y1 : ℝ := (z.y0 + z.y2) / 2 + z.ga
def x3 : ℝ := (z.x2 + z.x4) / 2 + z.al
def y3 : ℝ := (z.y2 + z.y4) / 2
def x5 : ℝ := (z.x4 + z.x6) / 2
def y5 : ℝ := (z.y4 + z.y6) / 2 + z.ze
def x7 : ℝ := (z.x0 + z.x6) / 2 + z.be
def y7 : ℝ := (z.y0 + z.y6) / 2
/-- the image of the centre -/
def cx : ℝ := (z.x0 + z.x2 + z.x4 + z.x6) / 4 + (z.al + z.be) / 2
def cy : ℝ := (z.y0 + z.y2 + z.y4 + z.y6) / 4 + (z.ga + z.ze) / 2

/-- the four quarters: `r` for the right half, `u` for the upper half -/
def kid (s tL tR : ℝ) : Bool → Bool → Fr
  | false, false => ⟨z.x0, z.y0, z.x1, z.y1, z.cx, z.cy, z.x7, z.y7, s, 0, 0, tL⟩
  | true, false => ⟨z.x1, z.y1, z.x2, z.y2, z.x3, z.y3, z.cx, z.cy, 0, s, 0, tR⟩
  | true, true => ⟨z.cx, z.cy, z.x3, z.y3, z.x4, z.y4, z.x5, z.y5, 0, s, tR, 0⟩
  | false, true => ⟨z.x7, z.y7, z.cx, z.cy, z.x5, z.y5, z.x6, z.y6, s, 0, tL, 0⟩

/-- the area inside the frame -/
def area : ℝ := ((z.x4 - z.x0) * (z.y6 - z.y2) - (z.x6 - z.x2) * (z.y4 - z.y0)) / 2 + z.al * (z.y4 - z.y2) / 2 - z.be * (z.y6 - z.y0) / 2 + z.ze * (z.x4 - z.x6) / 2 - z.ga * (z.x2 - z.x0) / 2

def tx : ℝ := z.x0 - z.x2 + z.x4 - z.x6
def ty : ℝ := z.y0 - z.y2 + z.y4 - z.y6

def sxx (l : ℝ) : ℝ := (z.x2 + z.x4 - z.x0 - z.x6) / 2 + (z.al - z.be) / 2 - l
def sxy : ℝ := (z.y2 + z.y4 - z.y0 - z.y6) / 2
def syx : ℝ := (z.x4 + z.x6 - z.x0 - z.x2) / 2
def syy (l : ℝ) : ℝ := (z.y4 + z.y6 - z.y0 - z.y2) / 2 + (z.ze - z.ga) / 2 - l

/-- twist and kinks -/
def Q : ℝ := z.tx ^ 2 + z.ty ^ 2 + 5 / 2 * (z.al ^ 2 + z.be ^ 2 + z.ga ^ 2 + z.ze ^ 2)

/-- the distortion of the frame of a square of side `l` -/
def Psi (l : ℝ) : ℝ := z.sxx l ^ 2 + z.sxy ^ 2 + z.syx ^ 2 + z.syy l ^ 2 + 64 * z.Q

theorem Q_nonneg : 0 ≤ z.Q := by unfold Q; positivity

theorem Psi_nonneg (l : ℝ) : 0 ≤ z.Psi l := by have := z.Q_nonneg; unfold Psi; positivity

/-- sum over the four quarters -/
def sum4 (f : Bool → Bool → ℝ) : ℝ := f false false + f true false + f true true + f false true

theorem area_kid (s s4 s2 : ℝ) : sum4 (fun r u => (z.kid s s4 s2 r u).area) = z.area := by
  simp only [sum4, kid, area, x1, y1, x3, y3, x5, y5, x7, y7, cx, cy]; ring

/-- the lengths that turn a kink into an area -/
def H : ℝ := (z.y4 + z.y6 - z.y0 - z.y2) / 2 - z.ga + z.ze
def H' : ℝ := (z.x2 + z.x4 - z.x0 - z.x6) / 2 + z.al - z.be

/-- Kinks can be chosen so that the quarters have given areas. -/
theorem exists_kinks (hH : z.H ≠ 0) (hH' : z.H' ≠ 0) (X : Bool → Bool → ℝ) (hX : sum4 X = z.area) : ∃ s s4 s2, ∀ r u, (z.kid s s4 s2 r u).area = X r u := by
  have e1 : ∀ s s4 s2, (z.kid s s4 s2 false false).area + (z.kid s s4 s2 false true).area = (z.kid 0 0 0 false false).area + (z.kid 0 0 0 false true).area + s * z.H / 2 := by
    intro s s4 s2; simp only [kid, area, x1, y1, x3, y3, x5, y5, x7, y7, cx, cy, H]; ring
  have e2 : ∀ s s4 s2, (z.kid s s4 s2 false false).area = (z.kid s 0 0 false false).area + s4 * z.H' / 4 := by
    intro s s4 s2; simp only [kid, area, x1, y1, x3, y3, x5, y5, x7, y7, cx, cy, H']; ring
  have e3 : ∀ s s4 s2, (z.kid s s4 s2 true false).area = (z.kid s 0 0 true false).area + s2 * z.H' / 4 := by
    intro s s4 s2; simp only [kid, area, x1, y1, x3, y3, x5, y5, x7, y7, cx, cy, H']; ring
  obtain ⟨s, hs⟩ : ∃ s, s * z.H / 2 = X false false + X false true - ((z.kid 0 0 0 false false).area + (z.kid 0 0 0 false true).area) :=
    ⟨2 * (X false false + X false true - ((z.kid 0 0 0 false false).area + (z.kid 0 0 0 false true).area)) / z.H, by field_simp⟩
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 * z.H' / 4 = X false false - (z.kid s 0 0 false false).area := ⟨4 * (X false false - (z.kid s 0 0 false false).area) / z.H', by field_simp⟩
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 * z.H' / 4 = X true false - (z.kid s 0 0 true false).area := ⟨4 * (X true false - (z.kid s 0 0 true false).area) / z.H', by field_simp⟩
  have h0 : (z.kid s s4 s2 false false).area = X false false := by rw [e2]; linarith
  have h1 : (z.kid s s4 s2 true false).area = X true false := by rw [e3]; linarith
  have h3 : (z.kid s s4 s2 false true).area = X false true := by linarith [e1 s s4 s2]
  have h2 : (z.kid s s4 s2 true true).area = X true true := by
    have := z.area_kid s s4 s2
    simp only [sum4] at this hX; linarith
  refine ⟨s, s4, s2, fun r u => ?_⟩
  match r, u with
  | false, false => exact h0
  | true, false => exact h1
  | true, true => exact h2
  | false, true => exact h3

theorem sq_split (t r : ℝ) : (t / 4 + r) ^ 2 ≤ 11 / 160 * t ^ 2 + 11 * r ^ 2 := by nlinarith [sq_nonneg (t / 4 - 10 * r)]

/-- the squares of the changes of the mean slope, added up -/
theorem dev_sum (tx ty a b c d s s4 s2 : ℝ) :
    ((4 * s - tx) ^ 2 + (6 * c - ty + 2 * d) ^ 2 + (2 * a + 6 * b - tx) ^ 2 + (4 * s4 - ty) ^ 2
      + ((4 * s + tx) ^ 2 + (6 * c + ty + 2 * d) ^ 2 + (6 * a + 2 * b + tx) ^ 2 + (4 * s2 + ty) ^ 2)
      + ((4 * s - tx) ^ 2 + (2 * c - ty + 6 * d) ^ 2 + (6 * a + 2 * b - tx) ^ 2 + (4 * s2 - ty) ^ 2)
      + ((4 * s + tx) ^ 2 + (2 * c + ty + 6 * d) ^ 2 + (2 * a + 6 * b + tx) ^ 2 + (4 * s4 + ty) ^ 2)) / 64
      ≤ s ^ 2 + (tx ^ 2 + ty ^ 2) / 8 + (s4 ^ 2 + s2 ^ 2) / 2 + 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have e : s ^ 2 + (tx ^ 2 + ty ^ 2) / 8 + (s4 ^ 2 + s2 ^ 2) / 2 + 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) -
    ((4 * s - tx) ^ 2 + (6 * c - ty + 2 * d) ^ 2 + (2 * a + 6 * b - tx) ^ 2 + (4 * s4 - ty) ^ 2
      + ((4 * s + tx) ^ 2 + (6 * c + ty + 2 * d) ^ 2 + (6 * a + 2 * b + tx) ^ 2 + (4 * s2 + ty) ^ 2)
      + ((4 * s - tx) ^ 2 + (2 * c - ty + 6 * d) ^ 2 + (6 * a + 2 * b - tx) ^ 2 + (4 * s2 - ty) ^ 2)
      + ((4 * s + tx) ^ 2 + (2 * c + ty + 6 * d) ^ 2 + (2 * a + 6 * b + tx) ^ 2 + (4 * s4 + ty) ^ 2)) / 64 = 3 / 4 * ((a - b) ^ 2 + (c - d) ^ 2) := by ring
  have := sq_nonneg (a - b)
  have := sq_nonneg (c - d)
  linarith

/-- `Psi` of the quarters, added up. -/
theorem Psi_sum_eq (l s s4 s2 : ℝ) : sum4 (fun r u => (z.kid s s4 s2 r u).Psi (l / 2)) = z.sxx l ^ 2 + z.sxy ^ 2 + z.syx ^ 2 + z.syy l ^ 2 +
    ((4 * s - z.tx) ^ 2 + (6 * z.ga - z.ty + 2 * z.ze) ^ 2 + (2 * z.al + 6 * z.be - z.tx) ^ 2 + (4 * s4 - z.ty) ^ 2
      + ((4 * s + z.tx) ^ 2 + (6 * z.ga + z.ty + 2 * z.ze) ^ 2 + (6 * z.al + 2 * z.be + z.tx) ^ 2 + (4 * s2 + z.ty) ^ 2)
      + ((4 * s - z.tx) ^ 2 + (2 * z.ga - z.ty + 6 * z.ze) ^ 2 + (6 * z.al + 2 * z.be - z.tx) ^ 2 + (4 * s2 - z.ty) ^ 2)
      + ((4 * s + z.tx) ^ 2 + (2 * z.ga + z.ty + 6 * z.ze) ^ 2 + (2 * z.al + 6 * z.be + z.tx) ^ 2 + (4 * s4 + z.ty) ^ 2)) / 64
    + 64 * ((z.tx ^ 2 + z.ty ^ 2) / 4 + (z.al - z.be) ^ 2 + (z.ga - z.ze) ^ 2 + 5 / 2 * (4 * s ^ 2 + 2 * s4 ^ 2 + 2 * s2 ^ 2)) := by
  simp only [sum4, kid, Psi, Q, sxx, sxy, syx, syy, x1, y1, x3, y3, x5, y5, x7, y7, cx, cy, tx, ty]; ring

/-- The distortion does not grow on average. -/
theorem Psi_sum (l r1 r4 r2 : ℝ) : sum4 (fun r u => (z.kid (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2) r u).Psi (l / 2)) ≤ z.Psi l - z.Q + 10000 * (r1 ^ 2 + r4 ^ 2 + r2 ^ 2) := by
  rw [Psi_sum_eq]
  have h := dev_sum z.tx z.ty z.al z.be z.ga z.ze (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2)
  have h1 := sq_split z.ty r1
  have h4 := sq_split z.tx r4
  have h2 := sq_split z.tx r2
  have h5 : (z.al - z.be) ^ 2 ≤ 2 * (z.al ^ 2 + z.be ^ 2) := by linarith [sq_nonneg (z.al + z.be), show (z.al - z.be) ^ 2 + (z.al + z.be) ^ 2 = 2 * (z.al ^ 2 + z.be ^ 2) by ring]
  have h6 : (z.ga - z.ze) ^ 2 ≤ 2 * (z.ga ^ 2 + z.ze ^ 2) := by linarith [sq_nonneg (z.ga + z.ze), show (z.ga - z.ze) ^ 2 + (z.ga + z.ze) ^ 2 = 2 * (z.ga ^ 2 + z.ze ^ 2) by ring]
  have p1 := sq_nonneg z.tx
  have p2 := sq_nonneg z.ty
  have p3 := sq_nonneg z.al
  have p4 := sq_nonneg z.be
  have p5 := sq_nonneg z.ga
  have p6 := sq_nonneg z.ze
  have q1 := sq_nonneg r1
  have q4 := sq_nonneg r4
  have q2 := sq_nonneg r2
  unfold Psi Q
  linarith

end Fr

end PlanarLayout
