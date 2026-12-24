import conjectures.planar_layout_area.Area
import conjectures.planar_layout_area.Ring

/-! Near-rectangles and the straight cut. -/

namespace PlanarLayout

open Reg

/-- how flat the sides are -/
noncomputable def lamOf (c : ℝ) : ℝ := c ^ 3 / 1000

/-- A near-rectangle: four flat sides, ratio of the widths at most `2 / c`, and `w ≤ r h`, `h ≤ s w`. -/
def NR (c r s : ℝ) (V : Reg) : Prop :=
  ∃ x0 x1 y0 y1 η, V.Box (lamOf c) x0 x1 y0 y1 η ∧ 0 < x1 - x0 ∧ 0 < y1 - y0 ∧ 16 * η ≤ c * (x1 - x0) ∧ 16 * η ≤ c * (y1 - y0) ∧
    c * (x1 - x0) ≤ 2 * (y1 - y0) ∧ c * (y1 - y0) ≤ 2 * (x1 - x0) ∧ x1 - x0 ≤ r * (y1 - y0) ∧ y1 - y0 ≤ s * (x1 - x0)

theorem NR.swap {c r s : ℝ} {V : Reg} (h : NR c r s V) : NR c s r V.swap := by
  obtain ⟨x0, x1, y0, y1, η, hB, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨y0, y1, x0, x1, η, hB.swap, h2, h1, h4, h3, h6, h5, h8, h7⟩

/-- the side `s` is straight -/
def Str (V : Reg) : Side → Prop
  | .L => ∀ u v, V.l u = V.l v
  | .R => ∀ u v, V.r u = V.r v
  | .B => ∀ u v, V.b u = V.b v
  | .T => ∀ u v, V.t u = V.t v

/-- A tighter description of a near-rectangle. -/
structure Tight (c r s : ℝ) (V W : Reg) (x0 x1 y0 y1 η : ℝ) : Prop where
  hB : W.Box (lamOf c) x0 x1 y0 y1 η
  hx : 0 < x1 - x0
  hy : 0 < y1 - y0
  ex : 100 * η ≤ c ^ 2 * (x1 - x0)
  ey : 100 * η ≤ c ^ 2 * (y1 - y0)
  rx : c * (x1 - x0) ≤ 2 * (1 + c / 4) * (y1 - y0)
  ry : c * (y1 - y0) ≤ 2 * (1 + c / 4) * (x1 - x0)
  tx : x1 - x0 ≤ r * (1 + c / 4) * (y1 - y0)
  ty : y1 - y0 ≤ s * (1 + c / 4) * (x1 - x0)
  pts : W.pts = V.pts
  lat : W.lat = V.lat
  far : ∀ q D, 0 ≤ D → V.Far q D → W.Far q D ∧ W.pt q = V.pt q
  str : ∀ s, Str V s → Str W s

theorem Tight.swap {c r s : ℝ} {V W : Reg} {x0 x1 y0 y1 η : ℝ} (h : Tight c r s V W x0 x1 y0 y1 η) : Tight c s r V.swap W.swap y0 y1 x0 x1 η where
  hB := h.hB.swap
  hx := h.hy
  hy := h.hx
  ex := h.ey
  ey := h.ex
  rx := h.ry
  ry := h.rx
  tx := h.ty
  ty := h.tx
  pts := by rw [pts_swap, pts_swap, h.pts]
  lat := by ext p; rw [mem_lat_swap, mem_lat_swap, h.lat]
  far := by
    rintro ⟨s, c⟩ D hD hq
    cases s
    · obtain ⟨h1, h2⟩ := h.far (.B, c) D hD hq
      exact ⟨h1, by have := congrArg Prod.snd h2; exact Prod.ext this rfl⟩
    · obtain ⟨h1, h2⟩ := h.far (.T, c) D hD hq
      exact ⟨h1, by have := congrArg Prod.snd h2; exact Prod.ext this rfl⟩
    · obtain ⟨h1, h2⟩ := h.far (.L, c) D hD hq
      exact ⟨h1, by have := congrArg Prod.fst h2; exact Prod.ext rfl this⟩
    · obtain ⟨h1, h2⟩ := h.far (.R, c) D hD hq
      exact ⟨h1, by have := congrArg Prod.fst h2; exact Prod.ext rfl this⟩
  str := by
    intro s hs
    cases s
    · exact h.str .B hs
    · exact h.str .T hs
    · exact h.str .L hs
    · exact h.str .R hs

/-- cut off the argument at the ends of an interval -/
noncomputable def clp (a b u : ℝ) : ℝ := max a (min b u)

theorem clp_mem {a b u : ℝ} (h : a ≤ b) : a ≤ clp a b u ∧ clp a b u ≤ b := ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clp_eq {a b u : ℝ} (h1 : a ≤ u) (h2 : u ≤ b) : clp a b u = u := by
  unfold clp; rw [min_eq_right h2, max_eq_right h1]

theorem clp_lip {a b u v : ℝ} : |clp a b u - clp a b v| ≤ |u - v| := by
  unfold clp
  have h1 := le_abs_self (u - v)
  have h2 := neg_abs_le (u - v)
  have h3 := abs_nonneg (u - v)
  rw [abs_le]
  constructor <;> rcases max_cases a (min b u) with ⟨e1, f1⟩ | ⟨e1, f1⟩ <;> rcases max_cases a (min b v) with ⟨e2, f2⟩ | ⟨e2, f2⟩ <;>
    rcases min_cases b u with ⟨e3, f3⟩ | ⟨e3, f3⟩ <;> rcases min_cases b v with ⟨e4, f4⟩ | ⟨e4, f4⟩ <;> rw [e1, e2] <;> linarith

/-- the numbers in `NR.tight` -/
theorem tight_num {c w h lam w' : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (hx : 0 < w) (hy : 0 < h) (h6 : c * h ≤ 2 * w) (hlam : lam * 1000 = c ^ 3)
    {η : ℝ} (h3 : 16 * η ≤ c * w) (q1 : w - 2 * η ≤ w') (q3 : w' ≤ w + 2 * (lam * h)) (hl0 : 0 ≤ lam) :
    w * (1 - c / 8) ≤ w' ∧ w' ≤ w * (1 + c ^ 2 / 250) ∧ 0 < w' ∧ 100 * (2 * lam * (w + h)) ≤ c ^ 2 * w' := by
  have e1 : lam * h * 1000 ≤ 2 * (c ^ 2 * w) := by
    calc lam * h * 1000 = c ^ 2 * (c * h) := by rw [show lam * h * 1000 = lam * 1000 * h by ring, hlam]; ring
      _ ≤ c ^ 2 * (2 * w) := mul_le_mul_of_nonneg_left h6 (sq_nonneg c)
      _ = _ := by ring
  have e2 : lam * w * 1000 ≤ c ^ 2 * w := by
    have : c ^ 3 ≤ c ^ 2 := by nlinarith [sq_nonneg c]
    calc lam * w * 1000 = c ^ 3 * w := by rw [show lam * w * 1000 = lam * 1000 * w by ring, hlam]
      _ ≤ _ := mul_le_mul_of_nonneg_right this hx.le
  have a1 : w * (1 - c / 8) ≤ w' := by
    have : w * (1 - c / 8) = w - c * w / 8 := by ring
    linarith
  have a2 : w' ≤ w * (1 + c ^ 2 / 250) := by
    have : w * (1 + c ^ 2 / 250) = w + c ^ 2 * w / 250 := by ring
    linarith
  have a3 : 0 < w' := lt_of_lt_of_le (mul_pos hx (by linarith)) a1
  refine ⟨a1, a2, a3, ?_⟩
  have a4 : w * (9 / 10) ≤ w' := le_trans (mul_le_mul_of_nonneg_left (by linarith) hx.le) a1
  have a5 : c ^ 2 * (w * (9 / 10)) ≤ c ^ 2 * w' := mul_le_mul_of_nonneg_left a4 (sq_nonneg c)
  have a6 : 100 * (2 * lam * (w + h)) = (lam * w * 1000 + lam * h * 1000) / 5 := by ring
  have a7 : 0 ≤ c ^ 2 * w := by positivity
  linarith

theorem tight_ratio {c w h w' h' th : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (hy : 0 < h) (hth : 0 < th) (h5 : w ≤ th * h) (q3 : w' ≤ w * (1 + c ^ 2 / 250)) (q2 : h * (1 - c / 8) ≤ h') :
    w' ≤ th * (1 + c / 4) * h' := by
  have c2 : c ^ 2 ≤ c / 4 := by nlinarith
  have r1 : (1 + c ^ 2 / 250) ≤ (1 + c / 4) * (1 - c / 8) := by nlinarith
  calc w' ≤ w * (1 + c ^ 2 / 250) := q3
    _ ≤ th * h * (1 + c ^ 2 / 250) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ ≤ th * h * ((1 + c / 4) * (1 - c / 8)) := mul_le_mul_of_nonneg_left r1 (by positivity)
    _ = th * (1 + c / 4) * (h * (1 - c / 8)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left q2 (by positivity)

theorem two_div {c x y : ℝ} (hc : 0 < c) : c * x ≤ 2 * y ↔ x ≤ 2 / c * y := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm x c]

theorem NR.tight {c r s : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) (hr : 0 < r) (hs : 0 < s) {V : Reg} (h : NR c r s V) : ∃ W x0 x1 y0 y1 η, Tight c r s V W x0 x1 y0 y1 η := by
  obtain ⟨x0, x1, y0, y1, η, hB, hx, hy, h3, h4, h5, h6, h7, h8⟩ := h
  have hl0 : 0 ≤ lamOf c := by unfold lamOf; positivity
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = lamOf c := ⟨_, rfl⟩
  rw [← hlam] at hB hl0
  have hη : 0 ≤ η := by have := hB.hl 0; linarith
  obtain ⟨w, hw⟩ : ∃ w, w = x1 - x0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = y1 - y0 := ⟨_, rfl⟩
  rw [← hw] at hx h3 h5 h6 h7 h8
  rw [← hh] at hy h4 h5 h6 h7 h8
  have w1 : η ≤ w / 64 := by nlinarith
  have w2 : η ≤ h / 64 := by nlinarith
  -- the new functions
  let W : Reg := ⟨fun y => V.l (clp y0 y1 y), fun y => V.r (clp y0 y1 y), fun x => V.b (clp x0 x1 x), fun x => V.t (clp x0 x1 x)⟩
  have flat : ∀ {f : ℝ → ℝ} {a b : ℝ}, Flat lam f → Flat lam fun u => f (clp a b u) := by
    intro f a b hf u v
    exact (hf _ _).trans (mul_le_mul_of_nonneg_left clp_lip hl0)
  have osc : ∀ {f : ℝ → ℝ} {a b : ℝ}, a ≤ b → Flat lam f → ∀ u, f a - lam * (b - a) ≤ f (clp a b u) ∧ f (clp a b u) ≤ f a + lam * (b - a) := by
    intro f a b hab hf u
    have h1 := hf (clp a b u) a
    have h2 := clp_mem (u := u) hab
    rw [abs_of_nonneg (by linarith : 0 ≤ clp a b u - a)] at h1
    have h3 : lam * (clp a b u - a) ≤ lam * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hl0
    rw [abs_le] at h1; constructor <;> linarith [h1.1, h1.2]
  have oy := fun f (hf : Flat lam f) => osc (f := f) (a := y0) (b := y1) (by linarith) hf
  have ox := fun f (hf : Flat lam f) => osc (f := f) (a := x0) (b := x1) (by linarith) hf
  rw [← hh] at oy
  rw [← hw] at ox
  have mem : ∀ u v : ℝ, (V.l (clp y0 y1 v) < u ∧ u ≤ V.r (clp y0 y1 v)) → x0 ≤ u ∧ u ≤ x1 := fun u v h' =>
    ⟨by linarith [(hB.hl (clp y0 y1 v)).1, h'.1], by linarith [(hB.hr (clp y0 y1 v)).2, h'.2]⟩
  have mem' : ∀ u v : ℝ, (V.b (clp x0 x1 u) < v ∧ v ≤ V.t (clp x0 x1 u)) → y0 ≤ v ∧ v ≤ y1 := fun u v h' =>
    ⟨by linarith [(hB.hb (clp x0 x1 u)).1, h'.1], by linarith [(hB.ht (clp x0 x1 u)).2, h'.2]⟩
  have key : ∀ u v : ℝ, ((V.l (clp y0 y1 v) < u ∧ u ≤ V.r (clp y0 y1 v)) ∧ V.b (clp x0 x1 u) < v ∧ v ≤ V.t (clp x0 x1 u)) ↔ ((V.l v < u ∧ u ≤ V.r v) ∧ V.b u < v ∧ v ≤ V.t u) := by
    intro u v
    constructor
    · rintro ⟨a, b⟩
      have m1 := mem u v a
      have m2 := mem' u v b
      rw [clp_eq m2.1 m2.2] at a; rw [clp_eq m1.1 m1.2] at b; exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      have m1 : x0 ≤ u ∧ u ≤ x1 := ⟨by linarith [(hB.hl v).1, a.1], by linarith [(hB.hr v).2, a.2]⟩
      have m2 : y0 ≤ v ∧ v ≤ y1 := ⟨by linarith [(hB.hb u).1, b.1], by linarith [(hB.ht u).2, b.2]⟩
      rw [clp_eq m2.1 m2.2, clp_eq m1.1 m1.2]; exact ⟨a, b⟩
  -- numbers
  have hc3 : lam * 1000 = c ^ 3 := by rw [hlam]; unfold lamOf; ring
  have p1 : 0 ≤ lam * h := by positivity
  have p2 : 0 ≤ lam * w := by positivity
  have l0 := hB.hl y0
  have r0 := hB.hr y0
  have b0 := hB.hb x0
  have t0 := hB.ht x0
  obtain ⟨w', hw'⟩ : ∃ w', w' = V.r y0 + lam * h - (V.l y0 - lam * h) := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h', h' = V.t x0 + lam * w - (V.b x0 - lam * w) := ⟨_, rfl⟩
  obtain ⟨q1, q3, hw0, z1⟩ := tight_num (w' := w') hc hc' hx hy h6 hc3 h3 (by linarith) (by linarith) hl0
  obtain ⟨q2, q4, hh0, z2⟩ := tight_num (w' := h') hc hc' hy hx h5 hc3 h4 (by linarith) (by linarith) hl0
  refine ⟨W, V.l y0 - lam * h, V.r y0 + lam * h, V.b x0 - lam * w, V.t x0 + lam * w, 2 * lam * (w + h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hlam]
    refine ⟨flat hB.fl, flat hB.fr, flat hB.fb, flat hB.ft, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
    · have := oy _ hB.fl u; exact ⟨by simp only [W]; linarith, by simp only [W]; linarith⟩
    · have := oy _ hB.fr u; exact ⟨by simp only [W]; linarith, by simp only [W]; linarith⟩
    · have := ox _ hB.fb u; exact ⟨by simp only [W]; linarith, by simp only [W]; linarith⟩
    · have := ox _ hB.ft u; exact ⟨by simp only [W]; linarith, by simp only [W]; linarith⟩
  · rw [← hw']; exact hw0
  · rw [← hh']; exact hh0
  · rw [← hw']; exact z1
  · rw [← hh', add_comm w h]; exact z2
  · rw [← hw', ← hh', mul_assoc, two_div hc, ← mul_assoc]; exact tight_ratio hc hc' hy (by positivity) ((two_div hc).1 h5) q3 q2
  · rw [← hw', ← hh', mul_assoc, two_div hc, ← mul_assoc]; exact tight_ratio hc hc' hx (by positivity) ((two_div hc).1 h6) q4 q1
  · rw [← hw', ← hh']; exact tight_ratio hc hc' hy hr h7 q3 q2
  · rw [← hw', ← hh']; exact tight_ratio hc hc' hx hs h8 q4 q1
  · ext p; exact key p.1 p.2
  · ext p; exact key p.1 p.2
  · rintro ⟨s, d⟩ D hD hq
    have x01 : x0 ≤ x1 := by linarith
    cases s
    · have m1 := hB.hl d
      have m2 : y0 ≤ d ∧ d ≤ y1 := ⟨by linarith [hq.1, (hB.hb (V.l d)).1], by linarith [hq.2, (hB.ht (V.l d)).2]⟩
      have e1 := clp_eq m2.1 m2.2
      have e2 : clp x0 x1 (V.l d) = V.l d := clp_eq m1.1 (by linarith)
      constructor
      · simp only [Far, W, e1, e2]; exact hq
      · simp only [pt, W, e1]
    · have m1 := hB.hr d
      have m2 : y0 ≤ d ∧ d ≤ y1 := ⟨by linarith [hq.1, (hB.hb (V.r d)).1], by linarith [hq.2, (hB.ht (V.r d)).2]⟩
      have e1 := clp_eq m2.1 m2.2
      have e2 : clp x0 x1 (V.r d) = V.r d := clp_eq (by linarith) m1.2
      constructor
      · simp only [Far, W, e1, e2]; exact hq
      · simp only [pt, W, e1]
    · have m1 := hB.hb d
      have m2 : x0 ≤ d ∧ d ≤ x1 := ⟨by linarith [hq.1, (hB.hl (V.b d)).1], by linarith [hq.2, (hB.hr (V.b d)).2]⟩
      have e1 := clp_eq m2.1 m2.2
      have e2 : clp y0 y1 (V.b d) = V.b d := clp_eq m1.1 (by linarith)
      constructor
      · simp only [Far, W, e1, e2]; exact hq
      · simp only [pt, W, e1]
    · have m1 := hB.ht d
      have m2 : x0 ≤ d ∧ d ≤ x1 := ⟨by linarith [hq.1, (hB.hl (V.t d)).1], by linarith [hq.2, (hB.hr (V.t d)).2]⟩
      have e1 := clp_eq m2.1 m2.2
      have e2 : clp y0 y1 (V.t d) = V.t d := clp_eq (by linarith) m1.2
      constructor
      · simp only [Far, W, e1, e2]; exact hq
      · simp only [pt, W, e1]
  · intro s hs
    cases s <;> exact fun u v => hs _ _

end PlanarLayout
