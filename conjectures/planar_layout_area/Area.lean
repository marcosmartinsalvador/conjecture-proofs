import conjectures.planar_layout_area.Region

/-! Areas of regions. -/

namespace PlanarLayout

open MeasureTheory Reg

namespace Reg

noncomputable def area (V : Reg) : ℝ := (volume : Measure (ℝ × ℝ)).real V.pts

variable {V : Reg} {lam x0 x1 y0 y1 η : ℝ}

theorem flat_cont {f : ℝ → ℝ} (h0 : 0 ≤ lam) (h : Flat lam f) : Continuous f := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨lam, h0⟩) fun u v => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]; exact h u v

theorem Box.meas (h0 : 0 ≤ lam) (hB : V.Box lam x0 x1 y0 y1 η) : MeasurableSet V.pts := by
  have cl := flat_cont h0 hB.fl
  have cr := flat_cont h0 hB.fr
  have cb := flat_cont h0 hB.fb
  have ct := flat_cont h0 hB.ft
  exact (((isOpen_lt (cl.comp continuous_snd) continuous_fst).measurableSet).inter ((isClosed_le continuous_fst (cr.comp continuous_snd)).measurableSet)).inter
    (((isOpen_lt (cb.comp continuous_fst) continuous_snd).measurableSet).inter ((isClosed_le continuous_snd (ct.comp continuous_fst)).measurableSet))

theorem Box.sub (hB : V.Box lam x0 x1 y0 y1 η) : V.pts ⊆ Set.Icc x0 x1 ×ˢ Set.Icc y0 y1 := by
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  exact ⟨⟨by linarith [(hB.hl p.2).1], by linarith [(hB.hr p.2).2]⟩, by linarith [(hB.hb p.1).1], by linarith [(hB.ht p.1).2]⟩

theorem box_ne_top {a b c d : ℝ} : (volume : Measure (ℝ × ℝ)) (Set.Icc a b ×ˢ Set.Icc c d) ≠ ⊤ :=
  (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

theorem box_real {a b c d : ℝ} (h : a ≤ b) (h' : c ≤ d) : (volume : Measure (ℝ × ℝ)).real (Set.Icc a b ×ˢ Set.Icc c d) = (b - a) * (d - c) := by
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Icc_of_le h, Real.volume_real_Icc_of_le h']

theorem Box.fin (hB : V.Box lam x0 x1 y0 y1 η) : (volume : Measure (ℝ × ℝ)) V.pts ≠ ⊤ :=
  measure_ne_top_of_subset hB.sub box_ne_top

theorem Box.area_le (hB : V.Box lam x0 x1 y0 y1 η) (hx : x0 ≤ x1) (hy : y0 ≤ y1) : V.area ≤ (x1 - x0) * (y1 - y0) := by
  rw [← box_real hx hy]; exact measureReal_mono hB.sub box_ne_top

theorem Box.le_area (hB : V.Box lam x0 x1 y0 y1 η) (hx : x0 + η ≤ x1 - η) (hy : y0 + η ≤ y1 - η) : (x1 - x0 - 2 * η) * (y1 - y0 - 2 * η) ≤ V.area := by
  have h : Set.Ioc (x0 + η) (x1 - η) ×ˢ Set.Ioc (y0 + η) (y1 - η) ⊆ V.pts := by
    rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨by simp only at *; linarith [(hB.hl y).2], by simp only at *; linarith [(hB.hr y).1]⟩, by simp only at *; linarith [(hB.hb x).2], by simp only at *; linarith [(hB.ht x).1]⟩
  have h2 := measureReal_mono (μ := (volume : Measure (ℝ × ℝ))) h hB.fin
  rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le hx, Real.volume_real_Ioc_of_le hy] at h2
  unfold area
  rw [Measure.volume_eq_prod]
  linarith

theorem pts_swap : V.swap.pts = Prod.swap ⁻¹' V.pts := by
  ext p; simp only [pts, swap, Set.mem_ofPred_eq, Set.mem_preimage, Prod.fst_swap, Prod.snd_swap]; tauto

theorem Box.area_swap (h0 : 0 ≤ lam) (hB : V.Box lam x0 x1 y0 y1 η) : V.swap.area = V.area := by
  unfold area
  rw [pts_swap, Measure.real, Measure.real, Measure.volume_eq_prod]
  congr 1
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage (hB.meas h0).nullMeasurableSet

/-- A set with thin horizontal slices. -/
theorem thin {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {c d rho : ℝ} (hcd : c ≤ d) (hr : 0 ≤ rho) (h1 : ∀ p ∈ A, p.2 ∈ Set.Icc c d) (h2 : ∀ y, ∃ a, ∀ x, (x, y) ∈ A → x ∈ Set.Icc a (a + rho)) :
    (volume : Measure (ℝ × ℝ)).real A ≤ rho * (d - c) := by
  have h : (volume : Measure (ℝ × ℝ)) A ≤ ENNReal.ofReal (rho * (d - c)) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hA]
    calc ∫⁻ y, volume ((fun x => (x, y)) ⁻¹' A) ≤ ∫⁻ y, (Set.Icc c d).indicator (fun _ => ENNReal.ofReal rho) y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Set.Icc c d
          · rw [Set.indicator_of_mem hy]
            obtain ⟨a, ha⟩ := h2 y
            refine (measure_mono (show _ ⊆ Set.Icc a (a + rho) from fun x hx => ha x hx)).trans ?_
            rw [Real.volume_Icc]; simp
          · rw [Set.indicator_of_notMem hy]
            have : (fun x => (x, y)) ⁻¹' A = ∅ := by
              ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
              exact fun hx => hy (h1 _ hx)
            simp [this]
      _ = ENNReal.ofReal rho * ENNReal.ofReal (d - c) := by
          rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
      _ = _ := (ENNReal.ofReal_mul hr).symm
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hr (by linarith)) h

theorem Box.shrink (hB : V.Box lam x0 x1 y0 y1 η) (d : ℝ) : (V.shrink d).Box lam (x0 + d) (x1 - d) (y0 + d) (y1 - d) η where
  fl u v := by simpa [Reg.shrink] using hB.fl u v
  fr u v := by simpa [Reg.shrink] using hB.fr u v
  fb u v := by simpa [Reg.shrink] using hB.fb u v
  ft u v := by simpa [Reg.shrink] using hB.ft u v
  hl y := ⟨by simp only [Reg.shrink]; linarith [(hB.hl y).1], by simp only [Reg.shrink]; linarith [(hB.hl y).2]⟩
  hr y := ⟨by simp only [Reg.shrink]; linarith [(hB.hr y).1], by simp only [Reg.shrink]; linarith [(hB.hr y).2]⟩
  hb y := ⟨by simp only [Reg.shrink]; linarith [(hB.hb y).1], by simp only [Reg.shrink]; linarith [(hB.hb y).2]⟩
  ht y := ⟨by simp only [Reg.shrink]; linarith [(hB.ht y).1], by simp only [Reg.shrink]; linarith [(hB.ht y).2]⟩

theorem Box.area_shrink (h0 : 0 ≤ lam) (hB : V.Box lam x0 x1 y0 y1 η) (hx : x0 ≤ x1) (hy : y0 ≤ y1) {d : ℝ} (hd : 0 ≤ d) :
    V.area - 2 * d * ((x1 - x0) + (y1 - y0)) ≤ (V.shrink d).area := by
  have key : ∀ {W : Reg} {x0 x1 y0 y1 : ℝ}, W.Box lam x0 x1 y0 y1 η → y0 ≤ y1 →
      (volume : Measure (ℝ × ℝ)).real {p | p ∈ W.pts ∧ p.1 ≤ W.l p.2 + d} ≤ d * (y1 - y0) ∧ (volume : Measure (ℝ × ℝ)).real {p | p ∈ W.pts ∧ W.r p.2 - d < p.1} ≤ d * (y1 - y0) := by
    intro W x0 x1 y0 y1 hB hy
    have cl := flat_cont h0 hB.fl
    have cr := flat_cont h0 hB.fr
    refine ⟨thin ((hB.meas h0).inter (isClosed_le continuous_fst ((cl.comp continuous_snd).add continuous_const)).measurableSet) hy hd (fun p hp => (hB.sub hp.1).2) fun y => ⟨W.l y, fun x hx => ⟨hx.1.1.1.le, hx.2⟩⟩,
      thin ((hB.meas h0).inter (isOpen_lt ((cr.comp continuous_snd).sub continuous_const) continuous_fst).measurableSet) hy hd (fun p hp => (hB.sub hp.1).2) fun y => ⟨W.r y - d, fun x hx => ⟨hx.2.le, by simpa using hx.1.1.2⟩⟩⟩
  have k1 := key hB hy
  have k2 := key hB.swap hx
  have sw : ∀ A : Set (ℝ × ℝ), MeasurableSet A → (volume : Measure (ℝ × ℝ)).real (Prod.swap ⁻¹' A) = (volume : Measure (ℝ × ℝ)).real A := by
    intro A hA
    rw [Measure.real, Measure.real, Measure.volume_eq_prod]
    congr 1
    exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage hA.nullMeasurableSet
  have cb := flat_cont h0 hB.fb
  have ct := flat_cont h0 hB.ft
  have m3 : MeasurableSet {p : ℝ × ℝ | p ∈ V.pts ∧ p.2 ≤ V.b p.1 + d} := (hB.meas h0).inter (isClosed_le continuous_snd ((cb.comp continuous_fst).add continuous_const)).measurableSet
  have m4 : MeasurableSet {p : ℝ × ℝ | p ∈ V.pts ∧ V.t p.1 - d < p.2} := (hB.meas h0).inter (isOpen_lt ((ct.comp continuous_fst).sub continuous_const) continuous_snd).measurableSet
  have k3 : (volume : Measure (ℝ × ℝ)).real {p | p ∈ V.pts ∧ p.2 ≤ V.b p.1 + d} ≤ d * (x1 - x0) := by
    rw [← sw _ m3]; refine le_trans (le_of_eq ?_) k2.1
    rw [pts_swap]; rfl
  have k4 : (volume : Measure (ℝ × ℝ)).real {p | p ∈ V.pts ∧ V.t p.1 - d < p.2} ≤ d * (x1 - x0) := by
    rw [← sw _ m4]; refine le_trans (le_of_eq ?_) k2.2
    rw [pts_swap]; rfl
  have hsub : V.pts ⊆ (V.shrink d).pts ∪ (({p | p ∈ V.pts ∧ p.1 ≤ V.l p.2 + d} ∪ {p | p ∈ V.pts ∧ V.r p.2 - d < p.1}) ∪
      ({p | p ∈ V.pts ∧ p.2 ≤ V.b p.1 + d} ∪ {p | p ∈ V.pts ∧ V.t p.1 - d < p.2})) := by
    intro p hp
    by_cases h1 : p.1 ≤ V.l p.2 + d
    · exact Or.inr (Or.inl (Or.inl ⟨hp, h1⟩))
    by_cases h2 : V.r p.2 - d < p.1
    · exact Or.inr (Or.inl (Or.inr ⟨hp, h2⟩))
    by_cases h3 : p.2 ≤ V.b p.1 + d
    · exact Or.inr (Or.inr (Or.inl ⟨hp, h3⟩))
    by_cases h4 : V.t p.1 - d < p.2
    · exact Or.inr (Or.inr (Or.inr ⟨hp, h4⟩))
    push Not at h1 h2 h3 h4
    exact Or.inl ⟨⟨h1, h2⟩, h3, h4⟩
  have fin : (volume : Measure (ℝ × ℝ)) ((V.shrink d).pts ∪ (({p | p ∈ V.pts ∧ p.1 ≤ V.l p.2 + d} ∪ {p | p ∈ V.pts ∧ V.r p.2 - d < p.1}) ∪
      ({p | p ∈ V.pts ∧ p.2 ≤ V.b p.1 + d} ∪ {p | p ∈ V.pts ∧ V.t p.1 - d < p.2}))) ≠ ⊤ := by
    refine measure_ne_top_of_subset ?_ hB.fin
    rintro p (⟨⟨h1, h2⟩, h3, h4⟩ | (h | h) | h | h)
    · simp only [Reg.shrink] at h1 h2 h3 h4
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    all_goals exact h.1
  have := (measureReal_mono hsub fin).trans ((measureReal_union_le _ _).trans (add_le_add_right ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))) _))
  unfold area
  linarith [k1.1, k1.2]

/-- Any part of the area can be cut off by a vertical line. -/
theorem Box.cut (hB : V.Box lam x0 x1 y0 y1 η) (hx : x0 ≤ x1) (hy : y0 ≤ y1) (h0 : 0 ≤ lam) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ V.area) :
    ∃ s ∈ Set.Icc x0 x1, (volume : Measure (ℝ × ℝ)).real (V.pts ∩ {p | p.1 ≤ s}) = a ∧ (volume : Measure (ℝ × ℝ)).real (V.pts ∩ {p | s < p.1}) = V.area - a := by
  let F : ℝ → ℝ := fun s => (volume : Measure (ℝ × ℝ)).real (V.pts ∩ {p | p.1 ≤ s})
  have mono : ∀ s s', s ≤ s' → F s ≤ F s' ∧ F s' ≤ F s + (s' - s) * (y1 - y0) := by
    intro s s' hs
    refine ⟨measureReal_mono (fun p hp => ⟨hp.1, le_trans hp.2 hs⟩) (measure_ne_top_of_subset Set.inter_subset_left hB.fin), ?_⟩
    rw [← box_real hs hy]
    refine (measureReal_mono ?_ ?_).trans (measureReal_union_le _ _)
    · rintro p ⟨hp, h⟩
      by_cases h' : p.1 ≤ s
      · exact Or.inl ⟨hp, h'⟩
      · exact Or.inr ⟨⟨(not_le.1 h').le, h⟩, (hB.sub hp).2⟩
    · exact measure_union_ne_top (measure_ne_top_of_subset Set.inter_subset_left hB.fin) box_ne_top
  have cont : Continuous F := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨y1 - y0, by linarith⟩) fun u v => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq]
    change |F u - F v| ≤ (y1 - y0) * |u - v|
    rcases le_total u v with h | h
    · have := mono u v h
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; nlinarith [this.2]
    · have := mono v u h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; nlinarith [this.2]
  have F0 : F x0 ≤ 0 := by
    have : F x0 ≤ (x0 - x0) * (y1 - y0) := by
      rw [← box_real le_rfl hy]
      exact measureReal_mono (fun p hp => ⟨⟨(hB.sub hp.1).1.1, hp.2⟩, (hB.sub hp.1).2⟩) box_ne_top
    simpa using this
  have F1 : F x1 = V.area := by
    simp only [F, area]; congr 1
    exact Set.inter_eq_left.2 fun p hp => (hB.sub hp).1.2
  obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hx cont.continuousOn ⟨F0.trans ha, by rw [F1]; exact ha'⟩
  refine ⟨s, hs, hs', ?_⟩
  have := measureReal_inter_add_sdiff (μ := (volume : Measure (ℝ × ℝ))) (s := V.pts) (measurableSet_le measurable_fst measurable_const : MeasurableSet {p : ℝ × ℝ | p.1 ≤ s}) (h := hB.fin)
  have e : V.pts \ {p : ℝ × ℝ | p.1 ≤ s} = V.pts ∩ {p | s < p.1} := by
    ext p; simp
  rw [e] at this
  simp only [F] at hs'
  unfold area; linarith

end Reg

end PlanarLayout
