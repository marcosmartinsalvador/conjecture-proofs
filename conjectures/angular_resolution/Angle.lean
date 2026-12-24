import conjectures.angular_resolution.Geometry

/-!
From `Good` to angles, and a small push that makes the points general.
-/

open Finset Function Filter Topology
open scoped EuclideanGeometry RealInnerProductSpace

namespace AngRes

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Twice the signed area. -/
def det3 (p q r : E2) : ℝ := (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1)

/-- The point over `t`, at height `h` above the parabola. -/
noncomputable def pt (t h : ℝ) : E2 := !₂[t, t ^ 2 + h]

theorem pt0 (t h : ℝ) : pt t h 0 = t := by simp [pt]
theorem pt1 (t h : ℝ) : pt t h 1 = t ^ 2 + h := by simp [pt]

theorem det3_pt (ta ha tb hb tc hc : ℝ) :
    det3 (pt ta ha) (pt tb hb) (pt tc hc) = area ta ha tb hb tc hc := by
  unfold det3 area; simp only [pt0, pt1]; ring

theorem norm_le_len (ta ha tb hb : ℝ) : ‖pt tb hb - pt ta ha‖ ≤ len ta ha tb hb := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨len_nonneg _ _ _ _, ?_⟩
  simp only [PiLp.sub_apply, pt0, pt1, Real.norm_eq_abs]
  unfold len
  rw [abs_sub_comm tb ta, abs_sub_comm (tb ^ 2 + hb)]
  nlinarith [abs_nonneg (ta - tb), abs_nonneg (ta ^ 2 + ha - (tb ^ 2 + hb))]

theorem det_le_angle (p q r : E2) : |det3 p q r| ≤ ∠ q p r * (‖q - p‖ * ‖r - p‖) := by
  have h1 := InnerProductGeometry.sin_angle_mul_norm_mul_norm (q - p) (r - p)
  have h2 : ⟪q - p, q - p⟫ * ⟪r - p, r - p⟫ - ⟪q - p, r - p⟫ * ⟪q - p, r - p⟫ =
      det3 p q r ^ 2 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, det3]
    simp
    ring
  rw [h2, Real.sqrt_sq_eq_abs] at h1
  rw [← h1]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Real.sin_le (InnerProductGeometry.angle_nonneg _ _)

/-- `Good θ` gives the angle at the first point. -/
theorem Good.angle {θ ta ha tb hb tc hc : ℝ} (h : Good θ ta ha tb hb tc hc) :
    pt tb hb ≠ pt ta ha ∧ pt tc hc ≠ pt ta ha ∧ θ ≤ ∠ (pt tb hb) (pt ta ha) (pt tc hc) := by
  obtain ⟨h0, h1, -, -⟩ := h
  rw [← det3_pt] at h0 h1
  refine ⟨?_, ?_, ?_⟩
  · intro e; apply h0; rw [e]; unfold det3; ring
  · intro e; apply h0; rw [e]; unfold det3; ring
  · have h2 := det_le_angle (pt ta ha) (pt tb hb) (pt tc hc)
    have h3 : ‖pt tb hb - pt ta ha‖ * ‖pt tc hc - pt ta ha‖ ≤ len ta ha tb hb * len ta ha tc hc :=
      mul_le_mul (norm_le_len _ _ _ _) (norm_le_len _ _ _ _) (norm_nonneg _) (len_nonneg _ _ _ _)
    have h4 : 0 ≤ ∠ (pt tb hb) (pt ta ha) (pt tc hc) := EuclideanGeometry.angle_nonneg _ _ _
    have h5 := h2.trans (mul_le_mul_of_nonneg_left h3 h4)
    have h6 : 0 < |det3 (pt ta ha) (pt tb hb) (pt tc hc)| := abs_pos.2 h0
    have h7 : 0 < len ta ha tb hb * len ta ha tc hc := by
      by_contra hn
      have : len ta ha tb hb * len ta ha tc hc = 0 :=
        le_antisymm (not_lt.1 hn) (mul_nonneg (len_nonneg _ _ _ _) (len_nonneg _ _ _ _))
      rw [this, mul_zero] at h5
      linarith
    exact le_of_mul_le_mul_right (h1.trans h5) h7

theorem det3_of_collinear {p q r : E2} (h : Collinear ℝ {p, q, r}) : det3 p q r = 0 := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (p₀ := p) (by simp)).1 h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  rw [ha, hb]
  unfold det3
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem quad_ne {a b c : ℝ} (ha : a ≠ 0) : ∀ᶠ e : ℝ in 𝓝[≠] 0, a * e ^ 2 + b * e + c ≠ 0 := by
  by_cases hc : c = 0
  · subst hc
    have h2 : ∀ᶠ e : ℝ in 𝓝[≠] 0, a * e + b ≠ 0 := by
      by_cases hb : b = 0
      · subst hb
        filter_upwards [self_mem_nhdsWithin] with e he
        simpa using ⟨ha, he⟩
      · refine (ContinuousAt.eventually_ne (g := fun e => a * e + b) (by fun_prop) ?_).filter_mono
          nhdsWithin_le_nhds
        simpa using hb
    filter_upwards [h2, self_mem_nhdsWithin] with e h3 he
    have : a * e ^ 2 + b * e + 0 = e * (a * e + b) := by ring
    rw [this]; exact mul_ne_zero he h3
  · refine (ContinuousAt.eventually_ne (g := fun e => a * e ^ 2 + b * e + c) (by fun_prop)
      ?_).filter_mono nhdsWithin_le_nhds
    simpa using hc

/-- A small push makes the points different, with no three on a line, and hardly changes the angles. -/
theorem push {V : Type*} [Fintype V] (p : V → E2) (A : V → V → V → Prop) {θ θ' : ℝ} (hθ : θ' < θ)
    (h : ∀ u v w, A v u w → p u ≠ p v ∧ p w ≠ p v ∧ θ ≤ ∠ (p u) (p v) (p w)) :
    ∃ q : V → E2, Injective q ∧
      (∀ u v w, u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ {q u, q v, q w}) ∧
      ∀ u v w, A v u w → θ' ≤ ∠ (q u) (q v) (q w) := by
  classical
  let g : V → ℝ := fun v => ((Fintype.equivFin V v : Fin _) : ℕ)
  have hg : ∀ u v, u ≠ v → g u - g v ≠ 0 := by
    intro u v huv e
    apply huv
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    have : g u = g v := by linarith
    exact Nat.cast_injective (R := ℝ) this
  let q : ℝ → V → E2 := fun e v => p v + e • pt (g v) 0
  have q0 : ∀ e v, q e v 0 = p v 0 + e * g v := by intro e v; simp [q, pt0]
  have q1 : ∀ e v, q e v 1 = p v 1 + e * g v ^ 2 := by intro e v; simp [q, pt1]
  have hcont : ∀ v, Continuous fun e => q e v := by intro v; fun_prop
  have hz : ∀ v, q 0 v = p v := by intro v; simp [q]
  have h1 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ u v, u ≠ v → q e u ≠ q e v := by
    rw [eventually_all]; intro u
    rw [eventually_all]; intro v
    by_cases huv : u = v
    · exact Eventually.of_forall fun e hne => absurd huv hne
    · have h2 : ∀ᶠ e : ℝ in 𝓝[≠] 0, (g u - g v) * e + (p u 0 - p v 0) ≠ 0 := by
        by_cases hb : p u 0 - p v 0 = 0
        · rw [hb]
          filter_upwards [self_mem_nhdsWithin] with e he
          simpa using ⟨hg u v huv, he⟩
        · refine (ContinuousAt.eventually_ne
            (g := fun e => (g u - g v) * e + (p u 0 - p v 0)) (by fun_prop) ?_).filter_mono
            nhdsWithin_le_nhds
          simpa using hb
      filter_upwards [h2] with e he _ heq
      apply he
      have := congrArg (fun x : E2 => x 0) heq
      simp only [q0] at this
      linarith
  have h2 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ u v w, u ≠ v → v ≠ w → u ≠ w →
      ¬ Collinear ℝ {q e u, q e v, q e w} := by
    rw [eventually_all]; intro u
    rw [eventually_all]; intro v
    rw [eventually_all]; intro w
    by_cases hd : u ≠ v ∧ v ≠ w ∧ u ≠ w
    swap
    · exact Eventually.of_forall fun e a b c => absurd ⟨a, b, c⟩ hd
    obtain ⟨n1, n2, n3⟩ := hd
    have ha : (g v - g u) * (g w - g u) * (g w - g v) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hg _ _ n1.symm) (hg _ _ n3.symm)) (hg _ _ n2.symm)
    filter_upwards [quad_ne (b := (g v - g u) * (p w 1 - p u 1) + (p v 0 - p u 0) *
      (g w ^ 2 - g u ^ 2) - (g w - g u) * (p v 1 - p u 1) - (p w 0 - p u 0) * (g v ^ 2 - g u ^ 2))
      (c := det3 (p u) (p v) (p w)) ha] with e he _ _ _ hcol
    apply he
    rw [← det3_of_collinear hcol]
    unfold det3
    simp only [q0, q1]
    ring
  have h3 : ∀ᶠ e in 𝓝[≠] (0 : ℝ), ∀ u v w, A v u w → θ' ≤ ∠ (q e u) (q e v) (q e w) := by
    rw [eventually_all]; intro u
    rw [eventually_all]; intro v
    rw [eventually_all]; intro w
    by_cases hA : A v u w
    swap
    · exact Eventually.of_forall fun e a => absurd a hA
    obtain ⟨n1, n2, n3⟩ := h u v w hA
    have hc : ContinuousAt (fun e => ∠ (q e u) (q e v) (q e w)) 0 := by
      have h4 : ContinuousAt (fun y : E2 × E2 × E2 => ∠ y.1 y.2.1 y.2.2) (q 0 u, q 0 v, q 0 w) :=
        EuclideanGeometry.continuousAt_angle (by simpa only [hz] using n1)
          (by simpa only [hz] using n2)
      exact ContinuousAt.comp (f := fun e => (q e u, q e v, q e w))
        (g := fun y : E2 × E2 × E2 => ∠ y.1 y.2.1 y.2.2) h4
        ((hcont u).prodMk ((hcont v).prodMk (hcont w))).continuousAt
    have h5 : θ' < (fun e => ∠ (q e u) (q e v) (q e w)) 0 := by
      simp only [hz]; linarith
    filter_upwards [(hc.eventually (lt_mem_nhds h5)).filter_mono nhdsWithin_le_nhds] with e he _
    exact he.le
  obtain ⟨e, k1, k2, k3⟩ := (h1.and (h2.and h3)).exists
  refine ⟨q e, ?_, k2, k3⟩
  intro u v huv
  by_contra hne
  exact k1 u v hne huv

end AngRes
