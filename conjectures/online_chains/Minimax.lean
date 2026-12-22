import conjectures.online_chains.Basic

/-! Sion's minimax theorem in the form used here, and the two facts about real colours. -/

namespace OnlineChains
open Finset Topology
open scoped Classical

variable {n : ℕ}

theorem minimax_le {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {Y : Set E} {X : Set F} (neY : Y.Nonempty) (kY : IsCompact Y) (cY : Convex ℝ Y)
    (cX : Convex ℝ X) (f : E → F → ℝ)
    (h1 : ∀ x ∈ X, ContinuousOn (fun y => f y x) Y)
    (h2 : ∀ x ∈ X, ConcaveOn ℝ Y (fun y => f y x))
    (h3 : ∀ y ∈ Y, ContinuousOn (f y) X)
    (h4 : ∀ y ∈ Y, ConvexOn ℝ X (f y)) (v : ℝ)
    (hv : ∀ y ∈ Y, ∀ ε > 0, ∃ x ∈ X, f y x ≤ v + ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ X, ∀ y ∈ Y, f y x ≤ v + ε := by
  have hv' : ∀ y ∈ Y, ∃ x ∈ X, f y x < v + ε := by
    intro y hy
    obtain ⟨x, hx, h⟩ := hv y hy (ε / 2) (by linarith)
    exact ⟨x, hx, by linarith⟩
  choose! g hgX hg using hv'
  obtain ⟨t, htY, ht⟩ := kY.elim_nhdsWithin_subcover (fun y => {z | f z (g y) < v + ε})
    (fun y hy => (h1 _ (hgX y hy)).continuousWithinAt hy |>.eventually_lt_const (hg y hy))
  obtain ⟨x, hx, h⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite (X := Y) (Y := X)
    (f := fun y x => - f y x) neY kY
    (fun x hx => (h1 x hx).neg.lowerSemicontinuousOn)
    (fun x hx => (h2 x hx).neg.quasiconvexOn) cX
    (fun y hy => (h3 y hy).neg.upperSemicontinuousOn)
    (fun y hy => (h4 y hy).neg.quasiconcaveOn) cY
    (s := g '' t) (t := -(v + ε)) (t.finite_toSet.image g)
    (by rintro _ ⟨y, hy, rfl⟩; exact hgX y (htY y hy))
    (by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (ht hy)
      exact ⟨g z, ⟨z, hz, rfl⟩, neg_lt_neg hyz⟩)
  exact ⟨x, hx, fun y hy => (neg_lt_neg_iff.1 (h y hy)).le⟩

theorem inv_convex {u v a b d : ℝ} (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hd : 0 ≤ d) : d / (a * u + b * v) ≤ a * (d / u) + b * (d / v) := by
  have h : 0 < a * u + b * v := by
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · have := mul_pos ha hu
      have := mul_nonneg hb hv.le
      linarith
  rw [div_le_iff₀ h]
  have e : (a * (d / u) + b * (d / v)) * (a * u + b * v) - d
      = d * (a * b) * ((u - v) ^ 2 / (u * v)) + d * ((a + b) ^ 2 - 1) := by
    field_simp; ring
  have : 0 ≤ d * (a * b) * ((u - v) ^ 2 / (u * v)) := by positivity
  rw [hab] at e
  linarith

/-- Titu's form of Cauchy-Schwarz with weights: if `∑ q = 1`, then `1 / ∑ x ≤ ∑ q² / x`. -/
theorem titu {ι : Type*} (s : Finset ι) (q x : ι → ℝ) (hx : ∀ i ∈ s, 0 < x i)
    (hq : ∑ i ∈ s, q i = 1) : 1 / ∑ i ∈ s, x i ≤ ∑ i ∈ s, q i ^ 2 / x i := by
  have := sq_sum_div_le_sum_sq_div s q hx
  rwa [hq, one_pow] at this

end OnlineChains
