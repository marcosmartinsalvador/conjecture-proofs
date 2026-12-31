import conjectures.robot_wall_problem.Level

/-! From a path to the heights at which it last leaves each abscissa. -/

namespace RobotWall

open Set

/-- The heights `Q` of a route from abscissa `0` to `n`: they stay within `T`, avoid the left sides of the obstacles,
and vary by at most `T`, measured by `V`. -/
structure Route (S : Scene) (n T : ℝ) (Q V : ℝ → ℝ) : Prop where
  mem : ∀ s, 0 ≤ s → s ≤ n → |Q s| ≤ T
  avoid : ∀ O ∈ S.obstacles, 0 ≤ O.left → O.left < n → ¬(O.bottom < Q O.left ∧ Q O.left < O.top)
  var : ∀ a b, 0 ≤ a → a ≤ b → b ≤ n → |Q b - Q a| ≤ V b - V a
  total : V n - V 0 ≤ T

theorem exists_route {S : Scene} {n : ℝ} (hn : 0 ≤ n) {w : ℂ} (hw : w.re = n) (γ : Path 0 w)
    (hfree : ∀ t, γ t ∈ S.free) (hfin : eVariationOn γ univ ≠ ⊤) :
    n ≤ (eVariationOn γ univ).toReal ∧
      ∃ Q V : ℝ → ℝ, Route S n (eVariationOn γ univ).toReal Q V := by
  set f : ℝ → ℂ := fun t => γ.extend t with hf
  have hfc : Continuous f := γ.extend.continuous
  have hf0 : f 0 = 0 := γ.extend_zero
  have hf1 : f 1 = w := γ.extend_one
  have hvar : eVariationOn γ univ = eVariationOn f (Icc 0 1) := by
    have h1 := eVariationOn.comp_eq_of_monotoneOn f (t := (univ : Set unitInterval))
      (fun t : unitInterval => (t : ℝ)) (fun a _ b _ hab => hab)
    have h2 : (fun t : unitInterval => (t : ℝ)) '' univ = Icc 0 1 := by
      rw [image_univ]; exact Subtype.range_coe
    rw [h2] at h1
    rw [← h1]
    congr 1
    funext t
    exact (γ.extend_apply t.2).symm
  have hff : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ S.free := fun t ht => by
    have : f t = γ ⟨t, ht⟩ := γ.extend_apply ht
    rw [this]; exact hfree _
  rw [hvar] at hfin ⊢
  set T := (eVariationOn f (Icc 0 1)).toReal with hT
  have hdist : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, dist (f a) (f b) ≤ T := by
    intro a ha b hb
    have := eVariationOn.edist_le f ha hb
    rw [edist_dist] at this
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 this
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_⟩
  · have h1 := hdist 1 h11 0 h01
    rw [hf0, hf1, dist_zero_right] at h1
    have := Complex.re_le_norm w
    linarith
  -- the last time at abscissa at most `x`
  have hex : ∀ x : ℝ, 0 ≤ x → ∃ t, IsGreatest {t | t ∈ Icc (0 : ℝ) 1 ∧ (f t).re ≤ x} t := by
    intro x hx
    have hc : IsCompact {t | t ∈ Icc (0 : ℝ) 1 ∧ (f t).re ≤ x} :=
      isCompact_Icc.inter_right (isClosed_le (Complex.continuous_re.comp hfc) continuous_const)
    exact hc.exists_isGreatest ⟨0, h01, by rw [hf0]; simpa using hx⟩
  choose! τ hτ using hex
  have hτm : ∀ x, 0 ≤ x → τ x ∈ Icc (0 : ℝ) 1 := fun x hx => (hτ x hx).1.1
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → τ a ≤ τ b := fun a b ha hab =>
    (hτ b (ha.trans hab)).2 ⟨hτm a ha, (hτ a ha).1.2.trans hab⟩
  have hfinI : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → eVariationOn f (Icc a b) ≠ ⊤ :=
    fun a b ha hb => ne_top_of_le_ne_top hfin (eVariationOn.mono f (Icc_subset_Icc ha.1 hb.2))
  refine ⟨fun x => (f (τ x)).im, fun x => (eVariationOn f (Icc 0 (τ x))).toReal, ?_, ?_, ?_, ?_⟩
  · intro s h0 _
    have h1 := hdist (τ s) (hτm s h0) 0 h01
    rw [hf0, dist_zero_right] at h1
    exact (Complex.abs_im_le_norm _).trans h1
  · intro O hO h0 hlt ⟨h1, h2⟩
    set t := τ O.left with ht
    have htm := hτm O.left h0
    have ht1 : t < 1 := by
      refine lt_of_le_of_ne htm.2 fun hc => ?_
      have := (hτ O.left h0).1.2
      rw [← ht, hc, hf1, hw] at this
      linarith
    have hafter : ∀ s, t < s → s ≤ 1 → O.left < (f s).re := by
      intro s hs hs1
      by_contra hc
      push Not at hc
      exact absurd ((hτ O.left h0).2 ⟨⟨htm.1.trans hs.le, hs1⟩, hc⟩) (not_le.2 hs)
    have hw1 := O.one_le_width
    have e1 : ∀ᶠ s in nhdsWithin t (Ioi t), (f s).re < O.right := by
      refine nhdsWithin_le_nhds ?_
      refine (Complex.continuous_re.comp hfc).continuousAt.eventually_lt continuousAt_const ?_
      have := (hτ O.left h0).1.2
      simp only [Function.comp]
      linarith
    have e2 : ∀ᶠ s in nhdsWithin t (Ioi t), O.bottom < (f s).im :=
      nhdsWithin_le_nhds (continuousAt_const.eventually_lt
        (Complex.continuous_im.comp hfc).continuousAt h1)
    have e3 : ∀ᶠ s in nhdsWithin t (Ioi t), (f s).im < O.top :=
      nhdsWithin_le_nhds ((Complex.continuous_im.comp hfc).continuousAt.eventually_lt
        continuousAt_const h2)
    have e4 : ∀ᶠ s in nhdsWithin t (Ioi t), s < 1 := nhdsWithin_le_nhds (Iio_mem_nhds ht1)
    obtain ⟨s, ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩⟩ :=
      ((((e1.and e2).and e3).and e4).and self_mem_nhdsWithin).exists
    have a5 : t < s := a5
    exact hff s ⟨htm.1.trans a5.le, a4.le⟩ O hO ⟨hafter s a5 a4.le, a1, a2, a3⟩
  · intro a b ha hab hb
    have hb0 := ha.trans hab
    have h1 := hmono a b ha hab
    have h2 := eVariationOn.Icc_add_Icc f (s := univ) (hτm a ha).1 h1 (mem_univ _)
    simp only [univ_inter] at h2
    have f1 := hfinI 0 (τ a) h01 (hτm a ha)
    have f2 := hfinI (τ a) (τ b) (hτm a ha) (hτm b hb0)
    have h3 : (eVariationOn f (Icc (τ a) (τ b))).toReal =
        (eVariationOn f (Icc 0 (τ b))).toReal - (eVariationOn f (Icc 0 (τ a))).toReal := by
      rw [← h2, ENNReal.toReal_add f1 f2]; ring
    show |(f (τ b)).im - (f (τ a)).im| ≤ _
    rw [← h3, ← ENNReal.ofReal_le_iff_le_toReal f2]
    refine le_trans ?_ (eVariationOn.edist_le f (s := Icc (τ a) (τ b))
      (right_mem_Icc.2 h1) (left_mem_Icc.2 h1))
    rw [edist_dist, Complex.dist_eq, ← Complex.sub_im]
    exact ENNReal.ofReal_le_ofReal (Complex.abs_im_le_norm _)
  · have h1 : (eVariationOn f (Icc 0 (τ n))).toReal ≤ T :=
      ENNReal.toReal_mono hfin (eVariationOn.mono f (Icc_subset_Icc le_rfl (hτm n hn).2))
    have h2 : 0 ≤ (eVariationOn f (Icc 0 (τ 0))).toReal := ENNReal.toReal_nonneg
    show (eVariationOn f (Icc 0 (τ n))).toReal - (eVariationOn f (Icc 0 (τ 0))).toReal ≤ T
    linarith

/-- In every scene there is a route far above all obstacles. -/
theorem exists_high_route (S : Scene) (n : ℝ) : ∃ Y : ℝ, 0 ≤ Y ∧
    Route S n Y (fun _ => Y) (fun _ => 0) := by
  obtain ⟨Y, hY⟩ := (S.finite.image Obstacle.top).bddAbove
  refine ⟨max Y 0, le_max_right _ _, fun s _ _ => by rw [abs_of_nonneg (le_max_right _ _)], ?_, ?_, ?_⟩
  · intro O hO _ _ h
    have := hY (mem_image_of_mem _ hO)
    exact absurd h.2 (not_lt.2 (this.trans (le_max_left _ _)))
  · intro a b _ _ _; simp
  · simp

end RobotWall
