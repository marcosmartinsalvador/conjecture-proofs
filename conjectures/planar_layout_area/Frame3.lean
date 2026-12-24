import conjectures.planar_layout_area.Frame2

/-! Bounds for a frame that is close to a square. -/

noncomputable section

namespace PlanarLayout

namespace Fr

/-- the size of the numbers of a good frame: `e = eps * l`, `M` bounds twist and kinks -/
structure Bd (z : Fr) (l e M : ℝ) : Prop where
  sxx : |z.sxx l| ≤ e
  sxy : |z.sxy| ≤ e
  syx : |z.syx| ≤ e
  syy : |z.syy l| ≤ e
  tx : |z.tx| ≤ M
  ty : |z.ty| ≤ M
  al : |z.al| ≤ M
  be : |z.be| ≤ M
  ga : |z.ga| ≤ M
  ze : |z.ze| ≤ M
  Me : M ≤ e
  M0 : 0 ≤ M
  MQ : M ^ 2 ≤ z.Q
  el : 10000 * e ≤ l

theorem bd_of_Psi {z : Fr} {l e : ℝ} (he : 0 ≤ e) (h : z.Psi l ≤ e ^ 2) (hl : 10000 * e ≤ l) : ∃ M, Bd z l e M := by
  have hQ : 0 ≤ z.Q := z.Q_nonneg
  have ab : ∀ {x : ℝ}, x ^ 2 ≤ z.Q → |x| ≤ √z.Q := fun {x} hx => Real.abs_le_sqrt hx
  have ae : ∀ {x : ℝ}, x ^ 2 ≤ e ^ 2 → |x| ≤ e := fun {x} hx => abs_le_of_sq_le_sq hx he
  have q := h
  unfold Psi at q
  have p1 := sq_nonneg (z.sxx l)
  have p2 := sq_nonneg z.sxy
  have p3 := sq_nonneg z.syx
  have p4 := sq_nonneg (z.syy l)
  have q' : z.Q = z.Q := rfl
  conv_rhs at q' => unfold Q
  have t1 := sq_nonneg z.tx
  have t2 := sq_nonneg z.ty
  have t3 := sq_nonneg z.al
  have t4 := sq_nonneg z.be
  have t5 := sq_nonneg z.ga
  have t6 := sq_nonneg z.ze
  refine ⟨√z.Q, ae (by linarith), ae (by linarith), ae (by linarith), ae (by linarith), ab (by linarith), ab (by linarith), ab (by linarith), ab (by linarith), ab (by linarith), ab (by linarith), ?_, Real.sqrt_nonneg _, (Real.sq_sqrt hQ).le, hl⟩
  exact Real.sqrt_le_iff.2 ⟨he, by linarith⟩

theorem mul_bd {a b x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) : -(x * y) ≤ a * b ∧ a * b ≤ x * y := by
  have : |a * b| ≤ x * y := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  exact abs_le.1 this

variable {z : Fr} {l e M : ℝ} (B : Bd z l e M)

include B

theorem Bd.H_ge : l / 2 ≤ z.H := by
  have h1 := abs_le.1 B.syy
  have h2 := abs_le.1 B.ze
  have h3 := abs_le.1 B.ga
  have : z.H = l + z.syy l + (z.ze - z.ga) / 2 := by unfold Fr.H Fr.syy; ring
  linarith [B.Me, B.M0, B.el]

theorem Bd.H'_ge : l / 2 ≤ z.H' := by
  have h1 := abs_le.1 B.sxx
  have h2 := abs_le.1 B.al
  have h3 := abs_le.1 B.be
  have : z.H' = l + z.sxx l + (z.al - z.be) / 2 := by unfold Fr.H' Fr.sxx; ring
  linarith [B.Me, B.M0, B.el]

/-- the three error terms -/
def c1 (z : Fr) (l : ℝ) : ℝ := ((z.sxx l - z.syy l - (z.al - z.be) / 2 - (z.ze - z.ga) / 2) * z.ty - z.sxy * z.tx + 4 * z.syx * (z.ga + z.ze) + (z.al - z.be) * z.ty + 2 * (z.al + z.be) * (z.ga - z.ze)) / 4
def c4 (z : Fr) (l : ℝ) : ℝ := ((z.syy l - z.sxx l + (z.ze - z.ga) / 2 - (z.al - z.be) / 2) * z.tx + (z.sxy * (2 * z.al + 6 * z.be) + (2 * z.al + 6 * z.be) * (z.ga + z.ze) + 2 * z.syx * (z.ga - z.ze) - z.syx * z.ty)) / 4
def c2 (z : Fr) (l : ℝ) : ℝ := ((z.syy l - z.sxx l + (z.ze - z.ga) / 2 - (z.al - z.be) / 2) * z.tx + (z.sxy * (6 * z.al + 2 * z.be) - (6 * z.al + 2 * z.be) * (z.ga + z.ze) - 2 * z.syx * (z.ga - z.ze) - z.syx * z.ty)) / 4

theorem Bd.c_le : |c1 z l| ≤ 10 * e * M ∧ |c4 z l| ≤ 10 * e * M ∧ |c2 z l| ≤ 10 * e * M := by
  have a1 := abs_le.1 B.sxx
  have a2 := abs_le.1 B.syy
  have b1 := abs_le.1 B.al
  have b2 := abs_le.1 B.be
  have b3 := abs_le.1 B.ga
  have b4 := abs_le.1 B.ze
  have := B.Me
  have h1 := mul_bd (a := z.sxx l - z.syy l - (z.al - z.be) / 2 - (z.ze - z.ga) / 2) (x := 4 * e) (abs_le.2 ⟨by linarith, by linarith⟩) B.ty
  have h2 := mul_bd B.sxy B.tx
  have h3 := mul_bd (b := z.ga + z.ze) (y := 2 * M) B.syx (abs_le.2 ⟨by linarith, by linarith⟩)
  have h4 := mul_bd (a := z.al - z.be) (x := 2 * e) (abs_le.2 ⟨by linarith, by linarith⟩) B.ty
  have h5 := mul_bd (a := z.al + z.be) (x := 2 * e) (b := z.ga - z.ze) (y := 2 * M) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h6 := mul_bd (a := z.syy l - z.sxx l + (z.ze - z.ga) / 2 - (z.al - z.be) / 2) (x := 4 * e) (abs_le.2 ⟨by linarith, by linarith⟩) B.tx
  have h7 := mul_bd (b := 2 * z.al + 6 * z.be) (y := 8 * M) B.sxy (abs_le.2 ⟨by linarith, by linarith⟩)
  have h8 := mul_bd (a := z.ga + z.ze) (x := 2 * e) (b := 2 * z.al + 6 * z.be) (y := 8 * M) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h9 := mul_bd (b := z.ga - z.ze) (y := 2 * M) B.syx (abs_le.2 ⟨by linarith, by linarith⟩)
  have h10 := mul_bd B.syx B.ty
  have h11 := mul_bd (b := 6 * z.al + 2 * z.be) (y := 8 * M) B.sxy (abs_le.2 ⟨by linarith, by linarith⟩)
  have h12 := mul_bd (a := z.ga + z.ze) (x := 2 * e) (b := 6 * z.al + 2 * z.be) (y := 8 * M) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  unfold c1 c4 c2
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

omit B in
theorem sq_bd {a x y : ℝ} (ha : |a| ≤ x) (hy : x ≤ y) : a ^ 2 ≤ y * x := by
  have h0 := abs_nonneg a
  calc a ^ 2 = |a| * |a| := by rw [abs_mul_abs_self]; ring
    _ ≤ y * x := mul_le_mul (ha.trans hy) ha h0 (h0.trans (ha.trans hy))

omit B in
theorem osc_aux {S1 S2 S3 S4 d1 d2 d3 d4 T1 T2 s t q e M ρ : ℝ} (h1 : |S1| ≤ e) (h2 : |S2| ≤ e) (h3 : |S3| ≤ e) (h4 : |S4| ≤ e)
    (k1 : |d1| ≤ 2 * M + ρ) (k2 : |d2| ≤ 2 * M + ρ) (k3 : |d3| ≤ 2 * M + ρ) (k4 : |d4| ≤ 2 * M + ρ) (m1 : |T1| ≤ 2 * M + ρ) (m2 : |T2| ≤ 2 * M + ρ) (n1 : |s| ≤ 2 * M + ρ) (n2 : |t| ≤ 2 * M + ρ)
    (hM : M ≤ e) (hρ : ρ ≤ e) (hM0 : 0 ≤ M) (hρ0 : 0 ≤ ρ) (hq0 : 0 ≤ q) (hq : q ≤ 12 * e * M) :
    |(S1 / 2 + d1) ^ 2 + (S2 / 2 + d2) ^ 2 + (S3 / 2 + d3) ^ 2 + (S4 / 2 + d4) ^ 2 + 64 * (T1 ^ 2 + T2 ^ 2 + 5 / 2 * (s ^ 2 + t ^ 2)) - (S1 ^ 2 + S2 ^ 2 + S3 ^ 2 + S4 ^ 2 + 64 * q) / 4| ≤ 3000 * e * (M + ρ) := by
  have h3e : 2 * M + ρ ≤ 3 * e := by linarith
  have a1 := mul_bd h1 k1
  have a2 := mul_bd h2 k2
  have a3 := mul_bd h3 k3
  have a4 := mul_bd h4 k4
  have b1 := sq_bd k1 h3e
  have b2 := sq_bd k2 h3e
  have b3 := sq_bd k3 h3e
  have b4 := sq_bd k4 h3e
  have b5 := sq_bd m1 h3e
  have b6 := sq_bd m2 h3e
  have b7 := sq_bd n1 h3e
  have b8 := sq_bd n2 h3e
  have eρ : 0 ≤ e * ρ := mul_nonneg (hM0.trans hM) hρ0
  have eM : 0 ≤ e * M := mul_nonneg (hM0.trans hM) hM0
  have c1 := sq_nonneg d1
  have c2 := sq_nonneg d2
  have c3 := sq_nonneg d3
  have c4 := sq_nonneg d4
  have c5 := sq_nonneg T1
  have c6 := sq_nonneg T2
  have c7 := sq_nonneg s
  have c8 := sq_nonneg t
  refine abs_le.2 ⟨by linarith, by linarith⟩

/-- The distortions of the quarters differ little. -/
theorem Bd.osc {ρ r1 r4 r2 : ℝ} (h1 : |r1| ≤ ρ) (h4 : |r4| ≤ ρ) (h2 : |r2| ≤ ρ) (hρ : ρ ≤ e) (r u : Bool) :
    |(z.kid (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2) r u).Psi (l / 2) - z.Psi l / 4| ≤ 3000 * e * (M + ρ) := by
  have hρ0 := (abs_nonneg _).trans h1
  have hq : z.Q ≤ 12 * e * M := by
    unfold Fr.Q
    have := sq_bd B.tx B.Me
    have := sq_bd B.ty B.Me
    have := sq_bd B.al B.Me
    have := sq_bd B.be B.Me
    have := sq_bd B.ga B.Me
    have := sq_bd B.ze B.Me
    linarith
  have a1 := abs_le.1 B.tx
  have a2 := abs_le.1 B.ty
  have b1 := abs_le.1 B.al
  have b2 := abs_le.1 B.be
  have b3 := abs_le.1 B.ga
  have b4 := abs_le.1 B.ze
  have d1 := abs_le.1 h1
  have d4 := abs_le.1 h4
  have d2 := abs_le.1 h2
  have M0 := B.M0
  match r, u with
  | false, false =>
    refine le_trans (le_of_eq ?_) (osc_aux (d1 := (4 * (z.ty / 4 + r1) - z.tx) / 8) (d2 := (6 * z.ga - z.ty + 2 * z.ze) / 8) (d3 := (2 * z.al + 6 * z.be - z.tx) / 8) (d4 := (4 * (z.tx / 4 + r4) - z.ty) / 8)
      (T1 := z.tx / 4 + (z.al - z.be) / 2) (T2 := z.ty / 4 + (z.ze - z.ga) / 2) (s := z.ty / 4 + r1) (t := z.tx / 4 + r4) B.sxx B.sxy B.syx B.syy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ B.Me hρ M0 hρ0 z.Q_nonneg hq)
    · congr 1; simp only [Fr.kid, Fr.Psi, Fr.Q, Fr.sxx, Fr.sxy, Fr.syx, Fr.syy, Fr.x1, Fr.y1, Fr.x3, Fr.y3, Fr.x5, Fr.y5, Fr.x7, Fr.y7, Fr.cx, Fr.cy, Fr.tx, Fr.ty]; ring
    all_goals exact abs_le.2 ⟨by linarith, by linarith⟩
  | true, false =>
    refine le_trans (le_of_eq ?_) (osc_aux (d1 := -(4 * (z.ty / 4 + r1) + z.tx) / 8) (d2 := -(6 * z.ga + z.ty + 2 * z.ze) / 8) (d3 := (6 * z.al + 2 * z.be + z.tx) / 8) (d4 := (4 * (z.tx / 4 + r2) + z.ty) / 8)
      (T1 := z.tx / 4 + (z.al - z.be) / 2) (T2 := z.ty / 4 + (z.ga - z.ze) / 2) (s := z.ty / 4 + r1) (t := z.tx / 4 + r2) B.sxx B.sxy B.syx B.syy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ B.Me hρ M0 hρ0 z.Q_nonneg hq)
    · congr 1; simp only [Fr.kid, Fr.Psi, Fr.Q, Fr.sxx, Fr.sxy, Fr.syx, Fr.syy, Fr.x1, Fr.y1, Fr.x3, Fr.y3, Fr.x5, Fr.y5, Fr.x7, Fr.y7, Fr.cx, Fr.cy, Fr.tx, Fr.ty]; ring
    all_goals exact abs_le.2 ⟨by linarith, by linarith⟩
  | true, true =>
    refine le_trans (le_of_eq ?_) (osc_aux (d1 := -(4 * (z.ty / 4 + r1) - z.tx) / 8) (d2 := -(2 * z.ga - z.ty + 6 * z.ze) / 8) (d3 := -(6 * z.al + 2 * z.be - z.tx) / 8) (d4 := -(4 * (z.tx / 4 + r2) - z.ty) / 8)
      (T1 := z.tx / 4 + (z.be - z.al) / 2) (T2 := z.ty / 4 + (z.ga - z.ze) / 2) (s := z.ty / 4 + r1) (t := z.tx / 4 + r2) B.sxx B.sxy B.syx B.syy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ B.Me hρ M0 hρ0 z.Q_nonneg hq)
    · congr 1; simp only [Fr.kid, Fr.Psi, Fr.Q, Fr.sxx, Fr.sxy, Fr.syx, Fr.syy, Fr.x1, Fr.y1, Fr.x3, Fr.y3, Fr.x5, Fr.y5, Fr.x7, Fr.y7, Fr.cx, Fr.cy, Fr.tx, Fr.ty]; ring
    all_goals exact abs_le.2 ⟨by linarith, by linarith⟩
  | false, true =>
    refine le_trans (le_of_eq ?_) (osc_aux (d1 := (4 * (z.ty / 4 + r1) + z.tx) / 8) (d2 := (2 * z.ga + z.ty + 6 * z.ze) / 8) (d3 := -(2 * z.al + 6 * z.be + z.tx) / 8) (d4 := -(4 * (z.tx / 4 + r4) + z.ty) / 8)
      (T1 := z.tx / 4 + (z.be - z.al) / 2) (T2 := z.ty / 4 + (z.ze - z.ga) / 2) (s := z.ty / 4 + r1) (t := z.tx / 4 + r4) B.sxx B.sxy B.syx B.syy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ B.Me hρ M0 hρ0 z.Q_nonneg hq)
    · congr 1; simp only [Fr.kid, Fr.Psi, Fr.Q, Fr.sxx, Fr.sxy, Fr.syx, Fr.syy, Fr.x1, Fr.y1, Fr.x3, Fr.y3, Fr.x5, Fr.y5, Fr.x7, Fr.y7, Fr.cx, Fr.cy, Fr.tx, Fr.ty]; ring
    all_goals exact abs_le.2 ⟨by linarith, by linarith⟩

end Fr

end PlanarLayout
