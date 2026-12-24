import conjectures.planar_layout_area.Split
import conjectures.planar_layout_area.Glue

/-! The straight cut. -/

namespace PlanarLayout

open Reg MeasureTheory

theorem pt_swap {V : Reg} {s : Side} {c : ℤ} : V.swap.pt (s.swap, c) = (V.pt (s, c)).swap := by
  cases s <;> rfl

theorem Side.swap_swap (s : Side) : s.swap.swap = s := by cases s <;> rfl

theorem shrink_swap {V : Reg} {d : ℝ} : V.swap.shrink d = (V.shrink d).swap := rfl

theorem SplitData.swap {V W V1 V2 : Reg} {rho : ℝ} {o1 i1 o2 i2 : Side} {m : ℤ} {lam x0 x1 y0 y1 η : ℝ}
    (D : SplitData V.swap W.swap V1 V2 rho o1 i1 o2 i2 m lam y0 y1 x0 x1 η) : SplitData V W V1.swap V2.swap rho o1.swap i1.swap o2.swap i2.swap m lam x0 x1 y0 y1 η where
  hB := D.hB.swap
  h0 := D.h0
  h1 := D.h1
  hw := D.hh
  hh := D.hw
  lat := by
    ext p; have := D.lat
    have h := Set.ext_iff.1 this p.swap
    rwa [mem_lat_swap, mem_lat_swap, Prod.swap_swap] at h
  far := by
    rintro ⟨s, c⟩ d hd h
    obtain ⟨h1, h2⟩ := D.far (s.swap, c) d hd (far_swap.2 h)
    refine ⟨far_swap.1 h1, ?_⟩
    rw [pt_swap, pt_swap] at h2
    exact Prod.swap_injective h2
  sub1 := by
    intro p hp
    have := D.sub1 (mem_lat_swap.1 hp)
    rw [shrink_swap, mem_lat_swap] at this; simpa using this
  sub2 := by
    intro p hp
    have := D.sub2 (mem_lat_swap.1 hp)
    rw [shrink_swap, mem_lat_swap] at this; simpa using this
  disj := by
    intro p hp hp'
    exact D.disj _ (mem_lat_swap.1 hp) (mem_lat_swap.1 hp')
  ne1 := fun h => D.ne1 (by rw [← o1.swap_swap, h, i1.swap_swap])
  ne2 := fun h => D.ne2 (by rw [← o2.swap_swap, h, i2.swap_swap])
  neo := fun h => D.neo (by rw [← o1.swap_swap, h, o2.swap_swap])
  rows := by
    intro y hy hy'
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := D.rows y hy hy'
    have f : ∀ {X : Reg} {s : Side} {d : ℝ}, X.swap.Far (s, y) d → X.Far (s.swap, y) d := by
      intro X s d h
      rw [← s.swap_swap] at h; exact far_swap.1 h
    refine ⟨f a1, f a2, far_swap.2 a3, far_swap.2 a4, far_swap.2 a5, far_swap.2 a6, ?_, ?_, ?_⟩
    · rw [pt_swap, a7, shrink_swap, ← pt_swap]; rfl
    · rw [pt_swap, a8, shrink_swap, ← pt_swap]; rfl
    · rw [pt_swap, pt_swap]; exact a9.swap

/-- The numbers of a cut: `V1` has width `w1` and height `h1`, taken from a region with widths `w` and `h`; `p` is its share, `p'` the share of the other part. -/
structure CutNum (c : ℝ) (X : Reg) (w h p p' : ℝ) : Prop where
  nr : ∃ x0 x1 y0 y1 η, X.Box (lamOf c) x0 x1 y0 y1 η ∧ 16 * η ≤ c * (x1 - x0) ∧ 16 * η ≤ c * (y1 - y0) ∧ 0 < x1 - x0 ∧ 0 < y1 - y0 ∧
    9 / 10 * p * w ≤ x1 - x0 ∧ x1 - x0 ≤ (1 - 9 / 10 * p') * w ∧ (1 - c / 50) * h ≤ y1 - y0 ∧ y1 - y0 ≤ h

theorem CutNum.toNR {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) {X : Reg} {w h p p' r s : ℝ} (H : CutNum c X w h p p') (hw : 0 < w) (hh : 0 < h) (hp : 0 < p) (hp' : c ≤ p')
    (h1 : c * w ≤ 2 * (1 + c / 4) * h) (h2 : c * h ≤ 3 / 2 * p * w)
    (h3 : (1 - 9 / 10 * p') * w ≤ r * (1 - c / 50) * h) (h4 : h ≤ s * (9 / 10 * p * w)) (hr : 0 ≤ r) (hs : 0 ≤ s) : NR c r s X := by
  obtain ⟨x0, x1, y0, y1, η, hB, a1, a2, a3, a4, b1, b2, b3, b4⟩ := H.nr
  refine ⟨x0, x1, y0, y1, η, hB, a3, a4, a1, a2, ?_, ?_, ?_, ?_⟩
  · calc c * (x1 - x0) ≤ c * ((1 - 9 / 10 * p') * w) := mul_le_mul_of_nonneg_left b2 hc.le
      _ = (1 - 9 / 10 * p') * (c * w) := by ring
      _ ≤ (1 - 9 / 10 * c) * (c * w) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (1 - 9 / 10 * c) * (2 * (1 + c / 4) * h) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = 2 * ((1 - 9 / 10 * c) * (1 + c / 4)) * h := by ring
      _ ≤ 2 * (1 - c / 50) * h := mul_le_mul_of_nonneg_right (by nlinarith) hh.le
      _ ≤ _ := by linarith
  · linarith [mul_le_mul_of_nonneg_left b4 hc.le]
  · calc x1 - x0 ≤ _ := b2
      _ ≤ _ := h3
      _ = r * ((1 - c / 50) * h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b3 hr
  · exact b4.trans (h4.trans (mul_le_mul_of_nonneg_left b1 hs))

theorem vcut {c r s : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 4) {V W : Reg} {x0 x1 y0 y1 η : ℝ} (T : Tight c r s V W x0 x1 y0 y1 η) {rho p q : ℝ} (hr : 1 ≤ rho) (hp : c ≤ p) (hq : c ≤ q) (hpq : p + q = 1)
    (s1 : 100 * rho + 100 ≤ c * (x1 - x0)) (s2 : 100 * rho + 100 ≤ c * (y1 - y0)) :
    ∃ (V1 V2 : Reg) (m : ℤ), SplitData V W V1 V2 rho .L .R .R .L m (lamOf c) x0 x1 y0 y1 η ∧ V1.area = p * (W.shrink rho).area ∧ V2.area = q * (W.shrink rho).area ∧
      CutNum c V1 (x1 - x0) (y1 - y0) p q ∧ CutNum c V2 (x1 - x0) (y1 - y0) q p ∧
      (∀ s, Str W s → Str V1 s ∧ Str V2 s) ∧ Str V1 .R ∧ Str V2 .L := by
  have hB := T.hB
  have hl0 : 0 ≤ lamOf c := by unfold lamOf; positivity
  have hl1 : lamOf c ≤ 1 / 10 := by
    unfold lamOf
    have : c ^ 3 ≤ 1 := pow_le_one₀ hc.le (by linarith)
    linarith
  obtain ⟨w, hw⟩ : ∃ w, w = x1 - x0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = y1 - y0 := ⟨_, rfl⟩
  have hx := T.hx; have hy := T.hy; have ex := T.ex; have ey := T.ey
  rw [← hw] at hx ex s1; rw [← hh] at hy ey s2
  have hη : 0 ≤ η := by have := hB.hl 0; linarith
  have cw : c * w ≤ w / 4 := by linarith [mul_le_mul_of_nonneg_right hc' hx.le]
  have ch : c * h ≤ h / 4 := by linarith [mul_le_mul_of_nonneg_right hc' hy.le]
  have e2 : c ^ 2 * w = c * (c * w) := by ring
  have e2' : c ^ 2 * h = c * (c * h) := by ring
  have ex' : 100 * η ≤ c * w / 4 := by linarith [mul_le_mul_of_nonneg_right hc' (mul_nonneg hc.le hx.le)]
  have ey' : 100 * η ≤ c * h / 4 := by linarith [mul_le_mul_of_nonneg_right hc' (mul_nonneg hc.le hy.le)]
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hB' := hB.shrink rho
  obtain ⟨W', hW'⟩ : ∃ W', W' = W.shrink rho := ⟨_, rfl⟩
  rw [← hW'] at hB'
  have hA0 : 0 ≤ W'.area := measureReal_nonneg
  obtain ⟨s, ⟨hs0, hs1⟩, c1, c2⟩ := hB'.cut (by linarith) (by linarith) hl0 (a := p * W'.area) (mul_nonneg (by linarith) hA0) (by linarith [mul_le_mul_of_nonneg_right hp1 hA0])
  have c2' : W'.area - p * W'.area = q * W'.area := by rw [show q = 1 - p by linarith]; ring
  rw [c2'] at c2
  -- widths of the parts
  have lowA := hB'.le_area (by linarith) (by linarith)
  have wid : ∀ (w1 r : ℝ), 0 ≤ r → r * W'.area ≤ w1 * (h - 2 * rho) → 9 / 10 * r * w ≤ w1 := by
    intro w1 r hr0 hh1
    by_contra hcon
    push Not at hcon
    have h' : 0 < h - 2 * rho := by linarith
    have k1 : w * (99 / 100) ≤ x1 - rho - (x0 + rho) - 2 * η := by linarith
    have k2 : (h - 2 * rho) * (99 / 100) ≤ y1 - rho - (y0 + rho) - 2 * η := by linarith
    have k3 : (w * (99 / 100)) * ((h - 2 * rho) * (99 / 100)) ≤ W'.area := (mul_le_mul k1 k2 (by positivity) (by linarith)).trans lowA
    have k4 := mul_le_mul_of_nonneg_left k3 hr0
    have k5 : w1 * (h - 2 * rho) < 9 / 10 * r * w * (h - 2 * rho) := mul_lt_mul_of_pos_right hcon h'
    have k6 : 0 ≤ r * w * (h - 2 * rho) := by positivity
    have k7 : r * (w * (99 / 100) * ((h - 2 * rho) * (99 / 100))) = 9801 / 10000 * (r * w * (h - 2 * rho)) := by ring
    have k8 : 9 / 10 * r * w * (h - 2 * rho) = 9 / 10 * (r * w * (h - 2 * rho)) := by ring
    linarith
  have up1 : p * W'.area ≤ (s - (x0 + rho)) * (h - 2 * rho) := by
    rw [← c1, show h - 2 * rho = (y1 - rho) - (y0 + rho) by rw [hh]; ring, ← box_real hs0 (by linarith)]
    exact measureReal_mono (fun z hz => ⟨⟨(hB'.sub hz.1).1.1, hz.2⟩, (hB'.sub hz.1).2⟩) box_ne_top
  have up2 : q * W'.area ≤ (x1 - rho - s) * (h - 2 * rho) := by
    rw [← c2, show h - 2 * rho = (y1 - rho) - (y0 + rho) by rw [hh]; ring, ← box_real hs1 (by linarith)]
    exact measureReal_mono (fun z hz => ⟨⟨le_of_lt hz.2, (hB'.sub hz.1).1.2⟩, (hB'.sub hz.1).2⟩) box_ne_top
  have wp := wid _ p (by linarith) up1
  have wq := wid _ q (by linarith) up2
  have pw : c * w ≤ p * w := mul_le_mul_of_nonneg_right hp hx.le
  have qw : c * w ≤ q * w := mul_le_mul_of_nonneg_right hq hx.le
  let V1 : Reg := ⟨W'.l, fun _ => s, W'.b, W'.t⟩
  let V2 : Reg := ⟨fun _ => s, W'.r, W'.b, W'.t⟩
  have sr : ∀ y, s ≤ W'.r y := fun y => by linarith [(hB'.hr y).1]
  have sl : ∀ y, W'.l y ≤ s := fun y => by linarith [(hB'.hl y).2]
  have pts1 : V1.pts = W'.pts ∩ {z | z.1 ≤ s} := by
    ext z; constructor
    · rintro ⟨⟨a, b⟩, d⟩; exact ⟨⟨⟨a, le_trans b (sr _)⟩, d⟩, b⟩
    · rintro ⟨⟨⟨a, b⟩, d⟩, e⟩; exact ⟨⟨a, e⟩, d⟩
  have pts2 : V2.pts = W'.pts ∩ {z | s < z.1} := by
    ext z; constructor
    · rintro ⟨⟨a, b⟩, d⟩; exact ⟨⟨⟨lt_of_le_of_lt (sl _) a, b⟩, d⟩, a⟩
    · rintro ⟨⟨⟨a, b⟩, d⟩, e⟩; exact ⟨⟨e, b⟩, d⟩
  have fc : ∀ a : ℝ, Flat (lamOf c) (fun _ => a) := by
    intro a u v; simp only [sub_self, abs_zero]; positivity
  have B1 : V1.Box (lamOf c) (x0 + rho) s (y0 + rho) (y1 - rho) η := ⟨hB'.fl, fc s, hB'.fb, hB'.ft, hB'.hl, fun _ => ⟨by simp only [V1]; linarith, le_rfl⟩, hB'.hb, hB'.ht⟩
  have B2 : V2.Box (lamOf c) s (x1 - rho) (y0 + rho) (y1 - rho) η := ⟨fc s, hB'.fr, hB'.fb, hB'.ft, fun _ => ⟨le_rfl, by simp only [V2]; linarith⟩, hB'.hr, hB'.hb, hB'.ht⟩
  have cpw : 9 / 10 * (c * (c * w)) ≤ c * (s - (x0 + rho)) := by
    have := mul_le_mul_of_nonneg_left (show 9 / 10 * (c * w) ≤ s - (x0 + rho) by linarith) hc.le
    linarith
  have cqw : 9 / 10 * (c * (c * w)) ≤ c * (x1 - rho - s) := by
    have := mul_le_mul_of_nonneg_left (show 9 / 10 * (c * w) ≤ x1 - rho - s by linarith) hc.le
    linarith
  have hnn : 0 ≤ c * (c * w) := by positivity
  have hrh : 16 * η ≤ c * (y1 - rho - (y0 + rho)) := by
    have : c * (h / 2) ≤ c * (y1 - rho - (y0 + rho)) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  have hcw : 0 < c * w := by positivity
  have hrow : (1 - c / 50) * (y1 - y0) ≤ y1 - rho - (y0 + rho) := by rw [← hh]; linarith
  refine ⟨V1, V2, ⌈(y0 + y1) / 2⌉, ?_, ?_, ?_, ⟨x0 + rho, s, y0 + rho, y1 - rho, η, B1, ?_, hrh, ?_, by linarith, ?_, ?_, hrow, by linarith⟩,
    ⟨s, x1 - rho, y0 + rho, y1 - rho, η, B2, ?_, hrh, ?_, by linarith, ?_, ?_, hrow, by linarith⟩, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · refine ⟨hB, hl0, hl1, by linarith, by linarith, T.lat, T.far, ?_, ?_, ?_, by simp, by simp, by simp, ?_⟩
    · rintro z ⟨⟨a, b⟩, d⟩; rw [← hW']; exact ⟨⟨a, le_trans b (sr _)⟩, d⟩
    · rintro z ⟨⟨a, b⟩, d⟩; rw [← hW']; exact ⟨⟨lt_of_le_of_lt (sl _) a, b⟩, d⟩
    · rintro z ⟨⟨-, b⟩, -⟩ ⟨⟨a, -⟩, -⟩; exact absurd (lt_of_lt_of_le a b) (lt_irrefl _)
    · intro y hy1 hy2
      have k1 : (y0 + y1) / 2 ≤ y := (Int.le_ceil _).trans (by exact_mod_cast hy1)
      have k2 : (y : ℝ) ≤ (y0 + y1) / 2 + 1 + rho := hy2.trans (by linarith [Int.ceil_lt_add_one ((y0 + y1) / 2)])
      have b1 := fun u => hB.hb u
      have t1 := fun u => hB.ht u
      have b2 := fun u => hB'.hb u
      have t2 := fun u => hB'.ht u
      have z1 : ∀ u, W.b u + (2 * rho + 10) ≤ y ∧ (y : ℝ) ≤ W.t u - (2 * rho + 10) := fun u => ⟨by linarith [(b1 u).2], by linarith [(t1 u).1]⟩
      have z2 : ∀ u, W'.b u + (2 * rho + 10) ≤ y ∧ (y : ℝ) ≤ W'.t u - (2 * rho + 10) := fun u => ⟨by linarith [(b2 u).2], by linarith [(t2 u).1]⟩
      refine ⟨z1 _, z1 _, z2 _, z2 _, z2 _, z2 _, by rw [← hW']; rfl, by rw [← hW']; rfl, ?_⟩
      exact Or.inr ⟨rfl, Or.inl rfl⟩
  · rw [← hW', ← c1, area, pts1]
  · rw [← hW', ← c2, area, pts2]
  · linarith
  · linarith
  · rw [← hw]; exact wp
  · rw [← hw]; linarith
  · linarith
  · linarith
  · rw [← hw]; exact wq
  · rw [← hw]; linarith
  · intro s' hs'
    cases s'
    · exact ⟨fun u v => by simp only [V1, V2, hW', Reg.shrink]; rw [hs' u v], fun u v => rfl⟩
    · exact ⟨fun u v => rfl, fun u v => by simp only [V1, V2, hW', Reg.shrink]; rw [hs' u v]⟩
    · exact ⟨fun u v => by simp only [V1, V2, hW', Reg.shrink]; rw [hs' u v], fun u v => by simp only [V1, V2, hW', Reg.shrink]; rw [hs' u v]⟩
    · exact ⟨fun u v => by simp only [V1, V2, hW', Reg.shrink]; rw [hs' u v], fun u v => by simp only [V1, V2, hW', Reg.shrink]; rw [hs' u v]⟩

end PlanarLayout
