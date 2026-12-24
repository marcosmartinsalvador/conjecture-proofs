import conjectures.torus_grid_crossing.Statement
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The cylinder in the plane

`cyl n (x, h)` is the point of the plane at distance `exp h` from the origin and angle
`2 π x / n`: the cylinder `(ℝ / n) × ℝ`, embedded in the plane. Also: how to get a chart around
a crossing from an open map.
-/

namespace TorusGridCrossing

open Set

/-- The cylinder of circumference `n`, embedded in the plane. -/
noncomputable def cyl (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (Complex.exp (Complex.equivRealProdCLM.symm (p.2, 2 * Real.pi / n * p.1)))

lemma re_symm (p : ℝ × ℝ) : (Complex.equivRealProdCLM.symm p).re = p.1 := rfl
lemma im_symm (p : ℝ × ℝ) : (Complex.equivRealProdCLM.symm p).im = p.2 := rfl

lemma cyl_cont (n : ℕ) : Continuous (cyl n) := by
  unfold cyl
  exact Complex.equivRealProdCLM.continuous.comp (Complex.continuous_exp.comp
    (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)))

lemma cyl_open {n : ℕ} (hn : 0 < n) : IsOpenMap (cyl n) := by
  have hc : 2 * Real.pi / n ≠ 0 := by positivity
  let L : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    (Homeomorph.prodComm ℝ ℝ).trans ((Homeomorph.refl ℝ).prodCongr (Homeomorph.mulLeft₀ _ hc))
  have : cyl n = Complex.equivRealProdCLM ∘ Complex.exp ∘ Complex.equivRealProdCLM.symm ∘ L := rfl
  rw [this]
  exact Complex.equivRealProdCLM.toHomeomorph.isOpenMap.comp (Complex.isOpenMap_exp.comp
    (Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap.comp L.isOpenMap))

lemma cyl_eq {n : ℕ} (hn : 0 < n) (x h x' h' : ℝ) :
    cyl n (x, h) = cyl n (x', h') ↔ h = h' ∧ ∃ k : ℤ, x = x' + k * n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hp := Real.pi_ne_zero
  unfold cyl
  rw [Complex.equivRealProdCLM.injective.eq_iff, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    have h1 := congrArg Complex.re hk
    have h2 := congrArg Complex.im hk
    simp only [Complex.add_re, Complex.add_im, re_symm, im_symm] at h1 h2
    simp at h1 h2
    refine ⟨h1, k, ?_⟩
    field_simp at h2
    linear_combination h2
  · rintro ⟨rfl, k, rfl⟩
    refine ⟨k, ?_⟩
    apply Complex.ext
    · simp only [Complex.add_re, re_symm]; simp
    · simp only [Complex.add_im, im_symm]; simp
      field_simp

lemma ProperCrossing.symm {A B : Set (ℝ × ℝ)} {p : ℝ × ℝ} (h : ProperCrossing A B p) :
    ProperCrossing B A p := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  let s := (Homeomorph.prodComm ℝ ℝ)
  have key : ∀ (S : Set (ℝ × ℝ)) (P Q : ℝ × ℝ → Prop), (∀ q, P q ↔ Q (s q)) →
      c '' (c.source ∩ S) = c.target ∩ {q | P q} →
      (c.transHomeomorph s) '' ((c.transHomeomorph s).source ∩ S) =
        (c.transHomeomorph s).target ∩ {q | Q q} := by
    intro S P Q hPQ hS
    have e1 : (c.transHomeomorph s).source = c.source := rfl
    have e2 : (c.transHomeomorph s).target = s '' c.target := by
      ext ⟨a, b⟩
      constructor
      · intro h; exact ⟨(b, a), h, rfl⟩
      · rintro ⟨⟨x, y⟩, h, e⟩; cases e; exact h
    have e3 : ⇑(c.transHomeomorph s) = s ∘ c := rfl
    rw [e1, e2, e3, image_comp, hS]
    ext q
    constructor
    · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨r, h1, rfl⟩, (hPQ r).1 h2⟩
    · rintro ⟨⟨r, h1, rfl⟩, h2⟩
      exact ⟨r, ⟨h1, (hPQ r).2 h2⟩, rfl⟩
  refine ⟨c.transHomeomorph s, by simpa using h1, ?_, ?_, ?_⟩
  · simp [h2, s]
  · exact key B (fun q => q.1 = 0) (fun q => q.2 = 0) (fun q => by simp [s]) h4
  · exact key A (fun q => q.2 = 0) (fun q => q.1 = 0) (fun q => by simp [s]) h3

/-- A chart from an open map that is injective on an open set. -/
lemma proper_of_map (g : ℝ × ℝ → ℝ × ℝ) (hc : Continuous g) (ho : IsOpenMap g)
    (r : Set (ℝ × ℝ)) (hr : IsOpen r) (hi : InjOn g r) (A B : Set (ℝ × ℝ)) (h0 : (0, 0) ∈ r)
    (hA : ∀ p ∈ r, g p ∈ A ↔ p.2 = 0) (hB : ∀ p ∈ r, g p ∈ B ↔ p.1 = 0) :
    ProperCrossing A B (g (0, 0)) := by
  let Θ := OpenPartialHomeomorph.ofContinuousOpen (hi.toPartialEquiv g r) hc.continuousOn ho hr
  have e1 : Θ.source = r := rfl
  have e2 : ∀ p, Θ p = g p := fun _ => rfl
  have im : ∀ (S : Set (ℝ × ℝ)) (P : ℝ × ℝ → Prop), (∀ p ∈ r, g p ∈ S ↔ P p) →
      Θ.symm '' (Θ.symm.source ∩ S) = Θ.symm.target ∩ {p | P p} := by
    intro S P hS
    rw [OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.symm_target,
      OpenPartialHomeomorph.symm_image_target_inter_eq]
    ext p
    constructor
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, (hS p h1).1 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, Θ.map_source h1, (hS p h1).2 h2⟩
  refine ⟨Θ.symm, Θ.map_source h0, Θ.left_inv h0, im A _ hA, im B _ hB⟩

end TorusGridCrossing
