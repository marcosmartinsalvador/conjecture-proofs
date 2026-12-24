import conjectures.planar_layout_area.World2
import conjectures.planar_layout_area.Wrap

/-! From frames to exact rectangles. -/

noncomputable section

namespace PlanarLayout

open Reg

theorem flat_const {lam C : ℝ} {f : ℝ → ℝ} (h0 : 0 ≤ lam) (h : ∀ y, f y = C) : Flat lam f := by
  intro u v; rw [h, h, sub_self, abs_zero]; positivity

theorem far_shrink {V : Reg} {X0 X1 Y0 Y1 rho D : ℝ} (h1 : ∀ y, V.l y = X0) (h2 : ∀ y, V.r y = X1) (h3 : ∀ y, V.b y = Y0) (h4 : ∀ y, V.t y = Y1) {q : Pin} (h : (V.shrink rho).Far q D) : V.Far q (rho + D) := by
  obtain ⟨s, n⟩ := q
  cases s <;> simp only [Far, Reg.shrink, h1, h2, h3, h4] at h ⊢ <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- numbers for the rectangle lemma -/
theorem rect_num {A k L a w h b X r : ℝ} (hA : 1 ≤ A) (hk0 : 0 ≤ k) (hk' : 1000 * A * k ≤ 1) (hL : 0 < L) (a1 : L ^ 2 / 4 ≤ a) (a2 : a ≤ 2 * L ^ 2) (hw : 0 < w) (hh : 0 < h) (hX : w * h = X) (hX' : a + 48 * A * k * L ^ 2 ≤ X)
    (r1 : w ≤ r * h) (r2 : h ≤ r * w) (hr : 100 / 97 * r ≤ A ^ 2) (hb : 2 ≤ b) (hb' : b ≤ k * L) :
    12 * b + 30 ≤ w ∧ 12 * b + 30 ≤ h ∧ a ≤ (w - 12 * b) * (h - 12 * b) ∧ w - 12 * b ≤ A ^ 2 * (h - 12 * b) ∧ h - 12 * b ≤ A ^ 2 * (w - 12 * b) := by
  have A0 : 0 < A := by linarith
  have hk : 100 * A * k ≤ 1 := by have : 0 ≤ A * k := by positivity
                                  linarith
  have kA : 0 ≤ k * L := by positivity
  have r0 : 0 < r := by by_contra h'; nlinarith
  have X0 : L ^ 2 / 4 ≤ X := by nlinarith [show 0 ≤ 48 * A * k * L ^ 2 by positivity]
  have big : ∀ {u v : ℝ}, 0 < u → 0 < v → u ≤ r * v → u * v = X → L ≤ 2 * A * v := by
    intro u v hu hv h1 h2
    refine le_of_sq_le_sq (?_ : L ^ 2 ≤ (2 * A * v) ^ 2) (by positivity)
    have : X ≤ A ^ 2 * v ^ 2 := by
      rw [← h2]
      calc u * v ≤ (r * v) * v := mul_le_mul_of_nonneg_right h1 hv.le
        _ = r * v ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    calc L ^ 2 ≤ 4 * X := by linarith
      _ ≤ 4 * (A ^ 2 * v ^ 2) := by linarith
      _ = _ := by ring
  have hh2 := big hw hh r1 hX
  have hw2 := big hh hw r2 (by rw [mul_comm]; exact hX)
  have kL : 1000 * A * b ≤ L := by
    calc 1000 * A * b ≤ 1000 * A * (k * L) := by gcongr
      _ = 1000 * A * k * L := by ring
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right hk' hL.le
      _ = L := one_mul _
  have wb : 500 * b ≤ w := by nlinarith
  have hb2 : 500 * b ≤ h := by nlinarith
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · -- the area
    obtain ⟨s, hs⟩ : ∃ s, s = √X := ⟨_, rfl⟩
    have Xp : 0 < X := by rw [← hX]; positivity
    have s2 : s ^ 2 = X := by rw [hs]; exact Real.sq_sqrt Xp.le
    have s0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
    have side : ∀ {u v : ℝ}, 0 < u → 0 < v → u ≤ r * v → u * v = X → u ≤ A * s := by
      intro u v hu hv h1 h2
      refine le_of_sq_le_sq ?_ (by positivity)
      calc u ^ 2 = u * u := by ring
        _ ≤ u * (r * v) := by gcongr
        _ = r * (u * v) := by ring
        _ ≤ A ^ 2 * X := by rw [h2]; exact mul_le_mul_of_nonneg_right (by linarith) Xp.le
        _ = _ := by rw [mul_pow, s2]
    have e1 := side hw hh r1 hX
    have e2 := side hh hw r2 (by rw [mul_comm]; exact hX)
    have e3 : (w - 12 * b) * (h - 12 * b) = X - 12 * b * (w + h) + 144 * b ^ 2 := by rw [← hX]; ring
    have e4 : 12 * b * (w + h) ≤ 24 * (k * L) * A * s := by
      calc 12 * b * (w + h) ≤ 12 * (k * L) * (A * s + A * s) := by gcongr
        _ = _ := by ring
    have e5 : a ≤ s ^ 2 - 24 * (k * L) * A * s := by
      have kAL : 100 * (k * L) * A ≤ L := by
        calc 100 * (k * L) * A = 100 * A * k * L := by ring
          _ ≤ 1 * L := mul_le_mul_of_nonneg_right hk hL.le
          _ = L := one_mul _
      rcases le_total s (2 * L) with h' | h'
      · have : 24 * (k * L) * A * s ≤ 24 * (k * L) * A * (2 * L) := by gcongr
        have e : 24 * (k * L) * A * (2 * L) = 48 * A * k * L ^ 2 := by ring
        rw [s2]; linarith
      · have : 2 * L * (2 * L - 24 / 100 * L) ≤ s * (s - 24 * (k * L) * A) := mul_le_mul h' (by linarith) (by nlinarith) s0
        nlinarith
    rw [e3, ← s2]
    nlinarith [sq_nonneg b]
  · have : (h : ℝ) * (97 / 100) ≤ h - 12 * b := by linarith
    calc w - 12 * b ≤ r * h := by linarith
      _ = 100 / 97 * r * (h * (97 / 100)) := by ring
      _ ≤ A ^ 2 * (h - 12 * b) := mul_le_mul hr this (by positivity) (by positivity)
  · have : (w : ℝ) * (97 / 100) ≤ w - 12 * b := by linarith
    calc h - 12 * b ≤ r * w := by linarith
      _ = 100 / 97 * r * (w * (97 / 100)) := by ring
      _ ≤ A ^ 2 * (w - 12 * b) := mul_le_mul hr this (by positivity) (by positivity)

variable {N E : Type*} [Fintype N] [Fintype E] {G : Net N E} {mk : Sym2 N → Mark} {c th A eps Kf k : ℝ}

/-- **Exact rectangles.** -/
theorem Par.rect (P : Par c th A eps Kf k) {Q : Sq} {T : Finset N} (B : Bor G mk A k Q T) (hL : 0 < Q.L) {a : ℝ} (hF : FA G mk A eps Kf Q T a) (a1 : Q.L ^ 2 / 4 ≤ a) (a2 : a ≤ 2 * Q.L ^ 2)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : 11 / 10 * r ≤ A ^ 2) : Fits G c r r Set.univ T (a + 48 * A * k * Q.L ^ 2) := by
  intro V hV hs hX π hπ
  obtain ⟨x0, x1, y0, y1, η, hB, w0, h0, e1, e2, -, -, r1, r2⟩ := hV
  have hc := P.c0
  have l0 := P.lam.1.le
  obtain ⟨X0, hX0⟩ : ∃ X0, ∀ y, V.l y = X0 := ⟨V.l 0, fun y => hs .L trivial _ _⟩
  obtain ⟨X1, hX1⟩ : ∃ X1, ∀ y, V.r y = X1 := ⟨V.r 0, fun y => hs .R trivial _ _⟩
  obtain ⟨Y0, hY0⟩ : ∃ Y0, ∀ y, V.b y = Y0 := ⟨V.b 0, fun y => hs .B trivial _ _⟩
  obtain ⟨Y1, hY1⟩ : ∃ Y1, ∀ y, V.t y = Y1 := ⟨V.t 0, fun y => hs .T trivial _ _⟩
  have a1' := hB.hl 0; have a2' := hB.hr 0; have a3' := hB.hb 0; have a4' := hB.ht 0
  rw [hX0] at a1'; rw [hX1] at a2'; rw [hY0] at a3'; rw [hY1] at a4'
  have cx : c * (x1 - x0) ≤ 1 / 4 * (x1 - x0) := mul_le_mul_of_nonneg_right P.c1 w0.le
  have cy : c * (y1 - y0) ≤ 1 / 4 * (y1 - y0) := mul_le_mul_of_nonneg_right P.c1 h0.le
  obtain ⟨w, hw⟩ : ∃ w, w = X1 - X0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = Y1 - Y0 := ⟨_, rfl⟩
  have w1 : 31 / 32 * (x1 - x0) ≤ w := by rw [hw]; linarith
  have h1 : 31 / 32 * (y1 - y0) ≤ h := by rw [hh]; linarith
  have wp : 0 < w := by linarith
  have hp : 0 < h := by linarith
  have B0 : V.Box (lamOf c) X0 X1 Y0 Y1 0 := ⟨hB.fl, hB.fr, hB.fb, hB.ft, fun y => by rw [hX0]; simp, fun y => by rw [hX1]; simp, fun y => by rw [hY0]; simp, fun y => by rw [hY1]; simp⟩
  have area : w * h = V.area := by
    refine le_antisymm ?_ ?_
    · have := B0.le_area (by linarith) (by linarith); rw [hw, hh]; linarith
    · rw [hw, hh]; exact B0.area_le (by linarith) (by linarith)
  have q1 : w ≤ 32 / 31 * r * h := by
    calc w ≤ x1 - x0 := by rw [hw]; linarith
      _ ≤ r * (y1 - y0) := r1
      _ ≤ r * (32 / 31 * h) := mul_le_mul_of_nonneg_left (by linarith) hr0
      _ = _ := by ring
  have q2 : h ≤ 32 / 31 * r * w := by
    calc h ≤ y1 - y0 := by rw [hh]; linarith
      _ ≤ r * (x1 - x0) := r2
      _ ≤ r * (32 / 31 * w) := mul_le_mul_of_nonneg_left (by linarith) hr0
      _ = _ := by ring
  obtain ⟨b, hb⟩ : ∃ b, b = ((cut G T).card : ℝ) + 2 := ⟨_, rfl⟩
  have b2 : 2 ≤ b := by rw [hb]; have : (0 : ℝ) ≤ (cut G T).card := Nat.cast_nonneg _; linarith
  obtain ⟨n1, n2, n3, n4, n5⟩ := rect_num P.A1 P.k0 P.k1 hL a1 a2 wp hp area hX q1 q2 (by linarith) b2 (by rw [hb]; exact B.crd)
  -- the inner rectangle as a frame
  obtain ⟨w', hw'⟩ : ∃ w', w' = w - 12 * b := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h', h' = h - 12 * b := ⟨_, rfl⟩
  rw [← hw', ← hh'] at n3 n4 n5
  have wp' : 0 < w' := by linarith
  have hp' : 0 < h' := by linarith
  obtain ⟨α, hα⟩ : ∃ α, α = √(w' / h') := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = √(w' * h') := ⟨_, rfl⟩
  have αp : 0 < α := by rw [hα]; positivity
  have lp : 0 < l := by rw [hl]; positivity
  have al : α * l = w' := by
    rw [hα, hl, ← Real.sqrt_mul (by positivity), show w' / h' * (w' * h') = w' ^ 2 by field_simp]
    exact Real.sqrt_sq wp'.le
  have la : l / α = h' := by
    rw [hα, hl, ← Real.sqrt_div (by positivity), show w' * h' / (w' / h') = h' ^ 2 by field_simp]
    exact Real.sqrt_sq hp'.le
  have A0 : 0 < A := by linarith [P.A1]
  have α1 : α ≤ A := by
    rw [hα]; refine Real.sqrt_le_iff.2 ⟨A0.le, ?_⟩
    rw [div_le_iff₀ hp']; exact n4
  have α2 : 1 ≤ A * α := by
    have : 1 / A ≤ α := by
      rw [hα]; refine Real.le_sqrt_of_sq_le ?_
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hp']; linarith
    rw [div_le_iff₀ A0] at this; linarith
  have l2 : l ^ 2 = w' * h' := by rw [hl]; exact Real.sq_sqrt (by positivity)
  obtain ⟨rho, hrho⟩ : ∃ rho, rho = 6 * b := ⟨_, rfl⟩
  let z : Fr := ⟨(X0 + rho) / α, (Y0 + rho) * α, (X0 + rho) / α + l, (Y0 + rho) * α, (X0 + rho) / α + l, (Y0 + rho) * α + l, (X0 + rho) / α, (Y0 + rho) * α + l, 0, 0, 0, 0⟩
  have zP : z.Psi l = 0 := by simp only [z, Fr.Psi, Fr.sxx, Fr.sxy, Fr.syx, Fr.syy, Fr.Q, Fr.tx, Fr.ty]; ring
  have zA : z.area = w' * h' := by rw [← l2]; simp only [z, Fr.area]; ring
  have bnd : ∀ a b A y : ℝ, bend a b A A 0 y = A := by intro a b A y; unfold bend; ring
  have reg : (z.scale α).reg = V.shrink rho := by
    have f1 : α * ((X0 + rho) / α) = X0 + rho := by field_simp
    have f2 : (Y0 + rho) * α / α = Y0 + rho := by field_simp
    have f3 : α * ((X0 + rho) / α + l) = X1 - rho := by rw [mul_add, f1, al, hw', hw, hrho]; ring
    have f4 : ((Y0 + rho) * α + l) / α = Y1 - rho := by rw [add_div, f2, la, hh', hh, hrho]; ring
    unfold Fr.reg Reg.shrink
    rw [Reg.mk.injEq]
    refine ⟨funext fun y => ?_, funext fun y => ?_, funext fun y => ?_, funext fun y => ?_⟩ <;>
      simp only [z, Fr.scale, f1, f2, f3, f4, mul_zero, zero_div, bnd, hX0, hX1, hY0, hY1]
  have L1 : Q.L / 2 ≤ l := by
    refine le_of_sq_le_sq ?_ lp.le
    rw [l2]; linarith [show (Q.L / 2) ^ 2 = Q.L ^ 2 / 4 by ring]
  have em := hF α l z α2 α1 L1 (by rw [zP]; positivity) (by rw [zP, zA]; linarith)
  have hP0 : z.Psi l ≤ (eps * l) ^ 2 := by rw [zP]; positivity
  obtain ⟨-, F, H⟩ := P.geo lp hP0 α2 α1
  obtain ⟨g1, g2⟩ := P.wide lp L1 α2 α1 αp
  have good := B.good hL P.A1 P.k2 F l0 (by linarith [P.lam.2.2]) H g1 g2
  rw [reg] at em good
  obtain ⟨i1, r', -, i2⟩ := good
  refine em.rewire B0 l0 (by linarith [P.lam.2.2]) (by rw [← hw]; linarith) (by rw [← hh]; linarith) (by rw [hrho, hb]; linarith) hπ i1 (fun e he => ?_)
  exact far_shrink hX0 hX1 hY0 hY1 ((i2 e he).2.mono (D' := 10) (by have : (0 : ℝ) ≤ r' e := Nat.cast_nonneg _; linarith))

end PlanarLayout
