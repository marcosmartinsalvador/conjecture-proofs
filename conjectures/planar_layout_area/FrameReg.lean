import conjectures.planar_layout_area.Quad
import conjectures.planar_layout_area.Bend
import conjectures.planar_layout_area.Frame

/-! The region of a frame, and its area. -/

noncomputable section

namespace PlanarLayout

open Reg MeasureTheory

theorem strip_meas {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {c d : ℝ} : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc c d ∧ p.1 ∈ Set.Ioc (f p.2) (g p.2)} := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc c d} := (measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)) measurableSet_Ioc
  have h2 : MeasurableSet {p : ℝ × ℝ | f p.2 < p.1} := measurableSet_lt (hf.measurable.comp measurable_snd) measurable_fst
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ g p.2} := measurableSet_le measurable_fst (hg.measurable.comp measurable_snd)
  exact h1.inter (h2.inter h3)

theorem strip_y {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {c d : ℝ} (hcd : c ≤ d) (h : ∀ y, f y ≤ g y) :
    (volume : Measure (ℝ × ℝ)).real {p | p.2 ∈ Set.Ioc c d ∧ p.1 ∈ Set.Ioc (f p.2) (g p.2)} = ∫ y in c..d, (g y - f y) := by
  have hm := strip_meas (c := c) (d := d) hf hg
  have e1 : (volume : Measure (ℝ × ℝ)) {p | p.2 ∈ Set.Ioc c d ∧ p.1 ∈ Set.Ioc (f p.2) (g p.2)} = ∫⁻ y in Set.Ioc c d, ENNReal.ofReal (g y - f y) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Set.Ioc c d
    · rw [Set.indicator_of_mem hy, ← Real.volume_Ioc]
      congr 1; ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
    · rw [Set.indicator_of_notMem hy]
      have : (fun x => (x, y)) ⁻¹' {p : ℝ × ℝ | p.2 ∈ Set.Ioc c d ∧ p.1 ∈ Set.Ioc (f p.2) (g p.2)} = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact fun h => hy h.1
      rw [this, measure_empty]
  rw [Measure.real, e1, intervalIntegral.integral_of_le hcd, integral_eq_lintegral_of_nonneg_ae]
  · exact Filter.Eventually.of_forall fun y => sub_nonneg.2 (h y)
  · exact (hg.sub hf).aestronglyMeasurable

theorem strip_x {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {c d : ℝ} (hcd : c ≤ d) (h : ∀ y, f y ≤ g y) :
    (volume : Measure (ℝ × ℝ)).real {p | p.1 ∈ Set.Ioc c d ∧ p.2 ∈ Set.Ioc (f p.1) (g p.1)} = ∫ y in c..d, (g y - f y) := by
  rw [← strip_y hf hg hcd h, Measure.real, Measure.real, Measure.volume_eq_prod]
  congr 1
  have hm := strip_meas (c := c) (d := d) hf hg
  rw [← (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage hm.nullMeasurableSet]
  rfl

theorem rect_real {a b c d : ℝ} (h : a ≤ b) (h' : c ≤ d) : (volume : Measure (ℝ × ℝ)).real (Set.Ioc a b ×ˢ Set.Ioc c d) = (b - a) * (d - c) := by
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le h, Real.volume_real_Ioc_of_le h']

namespace Fr

/-- the region inside a frame -/
def reg (z : Fr) : Reg where
  l := bend z.y0 z.y6 z.x0 z.x6 z.be
  r := bend z.y2 z.y4 z.x2 z.x4 z.al
  b := bend z.x0 z.x2 z.y0 z.y2 z.ga
  t := bend z.x6 z.x4 z.y6 z.y4 z.ze

/-- a frame with flat sides -/
structure Fl (z : Fr) (lam : ℝ) : Prop where
  hl : z.y0 < z.y6
  hr : z.y2 < z.y4
  hb : z.x0 < z.x2
  ht : z.x6 < z.x4
  sl : |z.x6 - z.x0| + 2 * |z.be| ≤ lam * (z.y6 - z.y0)
  sr : |z.x4 - z.x2| + 2 * |z.al| ≤ lam * (z.y4 - z.y2)
  sb : |z.y2 - z.y0| + 2 * |z.ga| ≤ lam * (z.x2 - z.x0)
  st : |z.y4 - z.y6| + 2 * |z.ze| ≤ lam * (z.x4 - z.x6)

variable {z : Fr} {lam : ℝ}

theorem Fl.quad (h : z.Fl lam) : Quad z.reg lam (z.x0, z.y0) (z.x2, z.y2) (z.x4, z.y4) (z.x6, z.y6) where
  fl := bend_flat h.hl h.sl
  fr := bend_flat h.hr h.sr
  fb := bend_flat h.hb h.sb
  ft := bend_flat h.ht h.st
  l0 := bend_of_le h.hl le_rfl
  l6 := bend_of_ge h.hl le_rfl
  r2 := bend_of_le h.hr le_rfl
  r4 := bend_of_ge h.hr le_rfl
  b0 := bend_of_le h.hb le_rfl
  b2 := bend_of_ge h.hb le_rfl
  t6 := bend_of_le h.ht le_rfl
  t4 := bend_of_ge h.ht le_rfl

/-- the sides are apart -/
structure Apart (z : Fr) (u v : ℝ) : Prop where
  l0 : z.x0 + |z.be| ≤ u
  l6 : z.x6 + |z.be| ≤ u
  r2 : u ≤ z.x2 - |z.al|
  r4 : u ≤ z.x4 - |z.al|
  b0 : z.y0 + |z.ga| ≤ v
  b2 : z.y2 + |z.ga| ≤ v
  t6 : v ≤ z.y6 - |z.ze|
  t4 : v ≤ z.y4 - |z.ze|

theorem reg_area (h : z.Fl lam) (h0 : 0 ≤ lam) (h1 : lam ≤ 1 / 2) {u v : ℝ} (ha : z.Apart u v) : z.reg.area = z.area := by
  have Q := h.quad
  -- a large rectangle
  obtain ⟨X0, a1, a2⟩ : ∃ X0, X0 + |z.be| ≤ z.x0 ∧ X0 + |z.be| ≤ z.x6 := ⟨min z.x0 z.x6 - |z.be|, by linarith [min_le_left z.x0 z.x6], by linarith [min_le_right z.x0 z.x6]⟩
  obtain ⟨X1, a3, a4⟩ : ∃ X1, z.x2 + |z.al| ≤ X1 ∧ z.x4 + |z.al| ≤ X1 := ⟨max z.x2 z.x4 + |z.al|, by linarith [le_max_left z.x2 z.x4], by linarith [le_max_right z.x2 z.x4]⟩
  obtain ⟨Y0, a5, a6⟩ : ∃ X0, X0 + |z.ga| ≤ z.y0 ∧ X0 + |z.ga| ≤ z.y2 := ⟨min z.y0 z.y2 - |z.ga|, by linarith [min_le_left z.y0 z.y2], by linarith [min_le_right z.y0 z.y2]⟩
  obtain ⟨Y1, a7, a8⟩ : ∃ X1, z.y6 + |z.ze| ≤ X1 ∧ z.y4 + |z.ze| ≤ X1 := ⟨max z.y6 z.y4 + |z.ze|, by linarith [le_max_left z.y6 z.y4], by linarith [le_max_right z.y6 z.y4]⟩
  have n1 := abs_nonneg z.al
  have n2 := abs_nonneg z.be
  have n3 := abs_nonneg z.ga
  have n4 := abs_nonneg z.ze
  have ml : ∀ y, X0 ≤ z.reg.l y ∧ z.reg.l y ≤ u := fun y => bend_mem a1 a2 ha.l0 ha.l6
  have mr : ∀ y, u ≤ z.reg.r y ∧ z.reg.r y ≤ X1 := fun y => bend_mem (by linarith [ha.r2]) (by linarith [ha.r4]) a3 a4
  have mb : ∀ y, Y0 ≤ z.reg.b y ∧ z.reg.b y ≤ v := fun y => bend_mem a5 a6 ha.b0 ha.b2
  have mt : ∀ y, v ≤ z.reg.t y ∧ z.reg.t y ≤ Y1 := fun y => bend_mem (by linarith [ha.t6]) (by linarith [ha.t4]) a7 a8
  have cl : Continuous z.reg.l := bend_continuous
  have cr : Continuous z.reg.r := bend_continuous
  have cb : Continuous z.reg.b := bend_continuous
  have ct : Continuous z.reg.t := bend_continuous
  have hX : X0 ≤ X1 := by linarith [(ml 0).1, (ml 0).2, (mr 0).1, (mr 0).2]
  have hY : Y0 ≤ Y1 := by linarith [(mb 0).1, (mb 0).2, (mt 0).1, (mt 0).2]
  let L : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioc Y0 Y1 ∧ p.1 ∈ Set.Ioc X0 (z.reg.l p.2)}
  let R : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioc Y0 Y1 ∧ p.1 ∈ Set.Ioc (z.reg.r p.2) X1}
  let B : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Ioc X0 X1 ∧ p.2 ∈ Set.Ioc Y0 (z.reg.b p.1)}
  let T : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Ioc X0 X1 ∧ p.2 ∈ Set.Ioc (z.reg.t p.1) Y1}
  have vL : (volume : Measure (ℝ × ℝ)).real L = ∫ y in Y0..Y1, (z.reg.l y - X0) := strip_y continuous_const cl hY fun y => (ml y).1
  have vR : (volume : Measure (ℝ × ℝ)).real R = ∫ y in Y0..Y1, (X1 - z.reg.r y) := strip_y cr continuous_const hY fun y => (mr y).2
  have vB : (volume : Measure (ℝ × ℝ)).real B = ∫ y in X0..X1, (z.reg.b y - Y0) := strip_x continuous_const cb hX fun y => (mb y).1
  have vT : (volume : Measure (ℝ × ℝ)).real T = ∫ y in X0..X1, (Y1 - z.reg.t y) := strip_x ct continuous_const hX fun y => (mt y).2
  have ic : ∀ {f : ℝ → ℝ} {a b : ℝ}, Continuous f → IntervalIntegrable f volume a b := fun hf => hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (ic cl) (ic continuous_const), intervalIntegral.integral_const, smul_eq_mul] at vL
  rw [intervalIntegral.integral_sub (ic continuous_const) (ic cr), intervalIntegral.integral_const, smul_eq_mul] at vR
  rw [intervalIntegral.integral_sub (ic cb) (ic continuous_const), intervalIntegral.integral_const, smul_eq_mul] at vB
  rw [intervalIntegral.integral_sub (ic continuous_const) (ic ct), intervalIntegral.integral_const, smul_eq_mul] at vT
  have iL : ∫ y in Y0..Y1, z.reg.l y = _ := bend_integral h.hl (by linarith) (by linarith)
  have iR : ∫ y in Y0..Y1, z.reg.r y = _ := bend_integral h.hr (by linarith) (by linarith)
  have iB : ∫ y in X0..X1, z.reg.b y = _ := bend_integral h.hb (by linarith) (by linarith)
  have iT : ∫ y in X0..X1, z.reg.t y = _ := bend_integral h.ht (by linarith) (by linarith)
  have S : MeasurableSet (Set.Ioc X0 X1 ×ˢ Set.Ioc Y0 Y1 : Set (ℝ × ℝ)) := measurableSet_Ioc.prod measurableSet_Ioc
  have mL : MeasurableSet L := (measurable_snd measurableSet_Ioc).inter ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_fst (cl.measurable.comp measurable_snd)))
  have mR : MeasurableSet R := (measurable_snd measurableSet_Ioc).inter ((measurableSet_lt (cr.measurable.comp measurable_snd) measurable_fst).inter (measurableSet_le measurable_fst measurable_const))
  have mB : MeasurableSet B := (measurable_fst measurableSet_Ioc).inter ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (cb.measurable.comp measurable_fst)))
  have mT : MeasurableSet T := (measurable_fst measurableSet_Ioc).inter ((measurableSet_lt (ct.measurable.comp measurable_fst) measurable_snd).inter (measurableSet_le measurable_snd measurable_const))
  have sL : L ⊆ Set.Ioc X0 X1 ×ˢ Set.Ioc Y0 Y1 := by
    rintro p ⟨h1, h2, h3⟩; exact ⟨⟨h2, by linarith [(ml p.2).2, (mr p.2).1, (mr p.2).2]⟩, h1⟩
  have sR : R ⊆ Set.Ioc X0 X1 ×ˢ Set.Ioc Y0 Y1 := by
    rintro p ⟨h1, h2, h3⟩; exact ⟨⟨by linarith [(ml p.2).2, (mr p.2).1, (ml p.2).1], h3⟩, h1⟩
  have sB : B ⊆ Set.Ioc X0 X1 ×ˢ Set.Ioc Y0 Y1 := by
    rintro p ⟨h1, h2, h3⟩; exact ⟨h1, h2, by linarith [(mb p.1).2, (mt p.1).1, (mt p.1).2]⟩
  have sT : T ⊆ Set.Ioc X0 X1 ×ˢ Set.Ioc Y0 Y1 := by
    rintro p ⟨h1, h2, h3⟩; exact ⟨h1, by linarith [(mb p.1).2, (mt p.1).1, (mb p.1).1], h3⟩
  have fin : ∀ {A : Set (ℝ × ℝ)}, A ⊆ Set.Ioc X0 X1 ×ˢ Set.Ioc Y0 Y1 → (volume : Measure (ℝ × ℝ)) A ≠ ⊤ := fun hA =>
    measure_ne_top_of_subset (hA.trans (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)) box_ne_top
  have ev : z.reg.pts = (Set.Ioc X0 X1 ×ˢ Set.Ioc Y0 Y1) \ ((L ∪ R) ∪ (B ∪ T)) := by
    ext p
    simp only [pts, L, R, B, T, Set.mem_ofPred_eq, Set.mem_diff, Set.mem_union, Set.mem_prod, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨⟨by linarith [(ml p.2).1], by linarith [(mr p.2).2]⟩, by linarith [(mb p.1).1], by linarith [(mt p.1).2]⟩, ?_⟩
      rintro ((⟨-, -, h⟩ | ⟨-, h, -⟩) | (⟨-, -, h⟩ | ⟨-, h, -⟩)) <;> linarith
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> by_contra hh <;> apply h3
      · exact Or.inl (Or.inl ⟨h2, h1.1, not_lt.1 hh⟩)
      · exact Or.inl (Or.inr ⟨h2, not_le.1 hh, h1.2⟩)
      · exact Or.inr (Or.inl ⟨h1, h2.1, not_lt.1 hh⟩)
      · exact Or.inr (Or.inr ⟨h1, not_le.1 hh, h2.2⟩)
  -- the corners
  have corner : (L ∪ R) ∩ (B ∪ T) = ((Set.Ioc X0 z.x0 ×ˢ Set.Ioc Y0 z.y0) ∪ (Set.Ioc z.x2 X1 ×ˢ Set.Ioc Y0 z.y2)) ∪ ((Set.Ioc X0 z.x6 ×ˢ Set.Ioc z.y6 Y1) ∪ (Set.Ioc z.x4 X1 ×ˢ Set.Ioc z.y4 Y1)) := by
    have k0 : ∀ {x y : ℝ}, x ≤ z.x0 → z.reg.b x = z.y0 := fun hx => bend_of_le h.hb hx
    have k0' : ∀ {x y : ℝ}, y ≤ z.y0 → z.reg.l y = z.x0 := fun hx => bend_of_le h.hl hx
    have k2 : ∀ {x y : ℝ}, z.x2 ≤ x → z.reg.b x = z.y2 := fun hx => bend_of_ge h.hb hx
    have k2' : ∀ {x y : ℝ}, y ≤ z.y2 → z.reg.r y = z.x2 := fun hx => bend_of_le h.hr hx
    have k6 : ∀ {x y : ℝ}, x ≤ z.x6 → z.reg.t x = z.y6 := fun hx => bend_of_le h.ht hx
    have k6' : ∀ {x y : ℝ}, z.y6 ≤ y → z.reg.l y = z.x6 := fun hx => bend_of_ge h.hl hx
    have k4 : ∀ {x y : ℝ}, z.x4 ≤ x → z.reg.t x = z.y4 := fun hx => bend_of_ge h.ht hx
    have k4' : ∀ {x y : ℝ}, z.y4 ≤ y → z.reg.r y = z.x4 := fun hx => bend_of_ge h.hr hx
    ext ⟨x, y⟩
    simp only [L, R, B, T, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Ioc]
    have up := ml y
    have ur := mr y
    have ub := mb x
    have ut := mt x
    constructor
    · rintro ⟨⟨⟨q1, q2⟩, q3, q4⟩ | ⟨⟨q1, q2⟩, q3, q4⟩, ⟨-, q5, q6⟩ | ⟨-, q5, q6⟩⟩
      · left; left
        have hy : y ≤ z.y0 := by
          by_contra hh
          have := (cross Q.fl Q.fb h0 h1 Q.l0 Q.b0 (lev_up (not_le.1 hh) q6)).2
          have hx : z.x0 < x := by by_contra hx; rw [k0 (y := 0) (not_lt.1 hx)] at q6; exact hh q6
          exact not_lt.2 q4 (this hx)
        refine ⟨⟨q3, ?_⟩, q1, hy⟩
        rw [k0' (x := 0) hy] at q4; exact q4
      · right; left
        have hy : z.y6 < y := by
          by_contra hh
          have hx : z.x6 < x := by by_contra hx; rw [k6 (y := 0) (not_lt.1 hx)] at q5; exact hh q5
          rcases eq_or_lt_of_le (not_lt.1 hh) with he | hlt
          · rw [he, k6' (x := 0) le_rfl] at q4; linarith
          · exact not_lt.2 q4 ((cross Q.fl Q.ft h0 h1 Q.l6 Q.t6 (lev_dn hlt q5)).2 hx)
        refine ⟨⟨q3, ?_⟩, hy, q6⟩
        rw [k6' (x := 0) hy.le] at q4; exact q4
      · left; right
        have hy : y ≤ z.y2 := by
          by_contra hh
          have := (cross Q.fr Q.fb h0 h1 Q.r2 Q.b2 (lev_up (not_le.1 hh) q6)).1 q3
          rw [k2 (y := 0) this.le] at q6; exact hh q6
        refine ⟨⟨?_, q4⟩, q1, hy⟩
        rw [k2' (x := 0) hy] at q3; exact q3
      · right; right
        have hy : z.y4 < y := by
          by_contra hh
          rcases eq_or_lt_of_le (not_lt.1 hh) with he | hlt
          · rw [he, k4' (x := 0) le_rfl] at q3
            rw [k4 (y := 0) q3.le] at q5; exact hh q5
          · have := (cross Q.fr Q.ft h0 h1 Q.r4 Q.t4 (lev_dn hlt q5)).1 q3
            rw [k4 (y := 0) this.le] at q5; exact hh q5
        refine ⟨⟨?_, q4⟩, hy, q6⟩
        rw [k4' (x := 0) hy.le] at q3; exact q3
    · rintro ((⟨⟨q1, q2⟩, q3, q4⟩ | ⟨⟨q1, q2⟩, q3, q4⟩) | (⟨⟨q1, q2⟩, q3, q4⟩ | ⟨⟨q1, q2⟩, q3, q4⟩))
      · have e1 := k0 (y := 0) q2
        have e2 := k0' (x := 0) q4
        exact ⟨Or.inl ⟨⟨q3, by linarith⟩, q1, by rw [e2]; exact q2⟩, Or.inl ⟨⟨q1, by linarith⟩, q3, by rw [e1]; exact q4⟩⟩
      · have e1 := k2 (y := 0) q1.le
        have e2 := k2' (x := 0) q4
        exact ⟨Or.inr ⟨⟨q3, by linarith⟩, by rw [e2]; exact q1, q2⟩, Or.inl ⟨⟨by linarith, q2⟩, q3, by rw [e1]; exact q4⟩⟩
      · have e1 := k6 (y := 0) q2
        have e2 := k6' (x := 0) q3.le
        exact ⟨Or.inl ⟨⟨by linarith, q4⟩, q1, by rw [e2]; exact q2⟩, Or.inr ⟨⟨q1, by linarith⟩, by rw [e1]; exact q3, q4⟩⟩
      · have e1 := k4 (y := 0) q1.le
        have e2 := k4' (x := 0) q3.le
        exact ⟨Or.inr ⟨⟨by linarith, q4⟩, by rw [e2]; exact q1, q2⟩, Or.inr ⟨⟨by linarith, q2⟩, by rw [e1]; exact q3, q4⟩⟩
  have rm : ∀ {a b c d : ℝ}, MeasurableSet (Set.Ioc a b ×ˢ Set.Ioc c d : Set (ℝ × ℝ)) := measurableSet_Ioc.prod measurableSet_Ioc
  have rf : ∀ {a b c d : ℝ}, (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ Set.Ioc c d) ≠ ⊤ := fun {a b c d} =>
    measure_ne_top_of_subset (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self) box_ne_top
  have w1 := ha.l0; have w2 := ha.l6; have w3 := ha.r2; have w4 := ha.r4; have w5 := ha.b0; have w6 := ha.b2; have w7 := ha.t6; have w8 := ha.t4
  have vc : (volume : Measure (ℝ × ℝ)).real ((L ∪ R) ∩ (B ∪ T)) = (z.x0 - X0) * (z.y0 - Y0) + (X1 - z.x2) * (z.y2 - Y0) + ((z.x6 - X0) * (Y1 - z.y6) + (X1 - z.x4) * (Y1 - z.y4)) := by
    rw [corner, measureReal_union _ (rm.union rm) (measure_union_ne_top rf rf) (measure_union_ne_top rf rf), measureReal_union _ rm rf rf, measureReal_union _ rm rf rf,
      rect_real (by linarith) (by linarith), rect_real (by linarith) (by linarith), rect_real (by linarith) (by linarith), rect_real (by linarith) (by linarith)]
    · rw [Set.disjoint_left]; rintro p ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; linarith
    · rw [Set.disjoint_left]; rintro p ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩; linarith
    · rw [Set.disjoint_left]; rintro p (⟨-, ⟨_, _⟩⟩ | ⟨-, ⟨_, _⟩⟩) (⟨-, ⟨_, _⟩⟩ | ⟨-, ⟨_, _⟩⟩) <;> linarith
  have uLR : (volume : Measure (ℝ × ℝ)).real (L ∪ R) = (volume : Measure (ℝ × ℝ)).real L + (volume : Measure (ℝ × ℝ)).real R := by
    refine measureReal_union ?_ mR (fin sL) (fin sR)
    rw [Set.disjoint_left]; rintro p ⟨-, -, _⟩ ⟨-, _, -⟩; linarith [(ml p.2).2, (mr p.2).1]
  have uBT : (volume : Measure (ℝ × ℝ)).real (B ∪ T) = (volume : Measure (ℝ × ℝ)).real B + (volume : Measure (ℝ × ℝ)).real T := by
    refine measureReal_union ?_ mT (fin sB) (fin sT)
    rw [Set.disjoint_left]; rintro p ⟨-, -, _⟩ ⟨-, _, -⟩; linarith [(mb p.1).2, (mt p.1).1]
  have all := measureReal_union_add_inter (μ := (volume : Measure (ℝ × ℝ))) (s := L ∪ R) (t := B ∪ T) (mB.union mT) (fin (Set.union_subset sL sR)) (fin (Set.union_subset sB sT))
  have tot : z.reg.area = (X1 - X0) * (Y1 - Y0) - (volume : Measure (ℝ × ℝ)).real ((L ∪ R) ∪ (B ∪ T)) := by
    unfold Reg.area
    rw [ev, measureReal_diff (Set.union_subset (Set.union_subset sL sR) (Set.union_subset sB sT)) ((mL.union mR).union (mB.union mT)) (fin subset_rfl), rect_real hX hY]
  rw [vc, uLR, uBT, vL, vR, vB, vT, iL, iR, iB, iT] at all
  rw [tot, eq_sub_of_add_eq all]
  unfold Fr.area
  ring

end Fr

end PlanarLayout
