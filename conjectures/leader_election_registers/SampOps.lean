import conjectures.leader_election_registers.Samp

/-! Three tape spaces: one slot, a pair of independent copies, and any finite number of copies. -/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory

variable {P C : Type} [Countable C] {μ : PMF C} {a : ℕ} {I J : Type}

/-- Resampling one coordinate of a finite product. -/
theorem lintegral_pi_coord {ι X : Type} [Fintype ι] [DecidableEq ι] [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (i : ι)
    (f : (ι → X) → ℝ≥0∞) :
    ∫⁻ ω, f ω ∂(Measure.pi fun _ : ι => ν) =
      ∫⁻ ω, ∫⁻ w, f (Function.update ω i w) ∂ν ∂(Measure.pi fun _ : ι => ν) := by
  have hne : Nonempty (ι → X) := by
    have : Nonempty X := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := measure_univ (μ := ν)
      simp [Set.univ_eq_empty_iff.2 h] at this
    infer_instance
  obtain ⟨x⟩ := hne
  have hm : ∀ g : (ι → X) → ℝ≥0∞, Measurable g := fun g => Measurable.of_discrete
  let F : (ι → X) → ℝ≥0∞ := fun ω => ∫⁻ w, f (Function.update ω i w) ∂ν
  have hFF : (fun ω => ∫⁻ w, F (Function.update ω i w) ∂ν) = F := by
    funext ω
    simp [F]
  change _ = ∫⁻ ω, F ω ∂_
  rw [lintegral_eq_lmarginal_univ x, lintegral_eq_lmarginal_univ x]
  rw [lmarginal_erase' (μ := fun _ : ι => ν) f (hm f) (Finset.mem_univ i),
    lmarginal_erase' (μ := fun _ : ι => ν) F (hm F) (Finset.mem_univ i), hFF]

theorem lintegral_pmf [MeasurableSpace C] [DiscreteMeasurableSpace C] (μ : PMF C)
    (f : C → ℝ≥0∞) : ∫⁻ c, f c ∂μ.toMeasure = ∑' c, μ c * f c := by
  rw [lintegral_countable']
  refine tsum_congr fun c => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c), mul_comm]

/-- One slot: a random name (with law `ν`) and a tape. -/
noncomputable def Samp.base [Countable P] [MeasurableSpace P] [DiscreteMeasurableSpace P]
    (ν : Measure P) [IsProbabilityMeasure ν] (μ : PMF C) (a : ℕ) :
    Samp P C μ a Unit :=
  letI : MeasurableSpace C := ⊤
  haveI : DiscreteMeasurableSpace C := ⟨fun _ => trivial⟩
  { Ω := P × (Fin a → C)
    Pr := ν.prod (Measure.pi fun _ => μ.toMeasure)
    nm := fun ω _ => ω.1
    coin := fun ω _ s => ω.2 s
    set := fun _ s c ω => (ω.1, Function.update ω.2 s c)
    nm_set := fun _ _ _ _ => rfl
    coin_same := fun _ s c ω => by simp
    coin_ne := fun x s c ω x' s' h => by
      have : s' ≠ s := fun e => h (by rw [e])
      simp [this]
    set_back := fun _ s c ω => by simp
    rs := fun _ s f => by
      have hm : ∀ {X : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X] (g : X → ℝ≥0∞),
        Measurable g := fun g => Measurable.of_discrete
      rw [lintegral_prod _ (hm _).aemeasurable]
      simp_rw [lintegral_prod _ (hm _).aemeasurable]
      rw [lintegral_congr (fun p => lintegral_pi_coord μ.toMeasure s (fun t => f (p, t)))]
      simp_rw [lintegral_pmf μ]
      rw [lintegral_congr (fun p => lintegral_tsum (fun c => (hm _).aemeasurable)),
        lintegral_tsum (fun c => (hm _).aemeasurable)]
      refine tsum_congr fun c => ?_
      rw [← lintegral_const_mul _ (hm _)]
      refine lintegral_congr fun p => ?_
      rw [lintegral_const_mul _ (hm _)] }

/-- Two independent copies. -/
noncomputable def Samp.pair (W : Samp P C μ a I) (W' : Samp P C μ a J) : Samp P C μ a (I ⊕ J) where
  Ω := W.Ω × W'.Ω
  Pr := W.Pr.prod W'.Pr
  nm := fun ω => Sum.elim (W.nm ω.1) (W'.nm ω.2)
  coin := fun ω => Sum.elim (W.coin ω.1) (W'.coin ω.2)
  set := fun x s c ω => Sum.elim (fun x => (W.set x s c ω.1, ω.2)) (fun y => (ω.1, W'.set y s c ω.2)) x
  nm_set := by rintro (x | x) s c ω <;> simp [W.nm_set, W'.nm_set]
  coin_same := by rintro (x | x) s c ω <;> simp [W.coin_same, W'.coin_same]
  coin_ne := by
    rintro (x | x) s c ω (y | y) s' h
    · exact W.coin_ne x s c ω.1 y s' (fun e => h (by rw [Prod.mk.injEq] at e ⊢; exact ⟨by rw [e.1], e.2⟩))
    · rfl
    · rfl
    · exact W'.coin_ne x s c ω.2 y s' (fun e => h (by rw [Prod.mk.injEq] at e ⊢; exact ⟨by rw [e.1], e.2⟩))
  set_back := by rintro (x | x) s c ω <;> simp [W.set_back, W'.set_back]
  rs := by
    have hm : ∀ {X : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X] (g : X → ℝ≥0∞),
        Measurable g := fun g => Measurable.of_discrete
    rintro (x | x) s f
    · simp only [Sum.elim_inl]
      rw [lintegral_prod_symm _ (hm _).aemeasurable]
      simp_rw [lintegral_prod_symm _ (hm _).aemeasurable]
      rw [lintegral_congr (fun ω' => W.rs x s (fun ω => f (ω, ω'))),
        lintegral_tsum (fun c => (hm _).aemeasurable)]
      refine tsum_congr fun c => ?_
      rw [lintegral_const_mul _ (hm _)]
    · simp only [Sum.elim_inr]
      rw [lintegral_prod _ (hm _).aemeasurable]
      simp_rw [lintegral_prod _ (hm _).aemeasurable]
      rw [lintegral_congr (fun ω => W'.rs x s (fun ω' => f (ω, ω'))),
        lintegral_tsum (fun c => (hm _).aemeasurable)]
      refine tsum_congr fun c => ?_
      rw [lintegral_const_mul _ (hm _)]

open Classical in
/-- `κ` independent copies. -/
noncomputable def Samp.pi (κ : Type) [Fintype κ] (W : Samp P C μ a I) : Samp P C μ a (κ × I) where
  Ω := κ → W.Ω
  Pr := Measure.pi fun _ => W.Pr
  nm := fun ω y => W.nm (ω y.1) y.2
  coin := fun ω y => W.coin (ω y.1) y.2
  set := fun y s c ω => Function.update ω y.1 (W.set y.2 s c (ω y.1))
  nm_set := by
    rintro ⟨q, x⟩ s c ω
    funext ⟨q', x'⟩
    by_cases h : q' = q
    · subst h; simp [W.nm_set]
    · simp [h]
  coin_same := by rintro ⟨q, x⟩ s c ω; simp [W.coin_same]
  coin_ne := by
    rintro ⟨q, x⟩ s c ω ⟨q', x'⟩ s' h
    by_cases hq : q' = q
    · subst hq
      simp only [Function.update_self]
      refine W.coin_ne x s c _ x' s' (fun e => h ?_)
      rw [Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1], e.2⟩
    · simp [hq]
  set_back := by rintro ⟨q, x⟩ s c ω; simp [W.set_back]
  rs := by
    have hm : ∀ {X : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X] (g : X → ℝ≥0∞),
        Measurable g := fun g => Measurable.of_discrete
    rintro ⟨q, x⟩ s f
    rw [lintegral_pi_coord W.Pr q]
    rw [lintegral_congr (fun ω => W.rs x s (fun w => f (Function.update ω q w))),
        lintegral_tsum (fun c => (hm _).aemeasurable)]
    refine tsum_congr fun c => ?_
    rw [lintegral_const_mul _ (hm _), lintegral_pi_coord W.Pr q (fun ω => f _)]
    simp

end LeaderElection
