import conjectures.cone_fixed_point_growth.Weak
import conjectures.cone_fixed_point_growth.Average
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-! Subexponential groups have the fixed-point property for cones (Monod 2017, Theorem 8(3)). -/

namespace ConeFixedPoint

open Filter Topology
open scoped Pointwise

variable {G : Type*} [Group G] {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

theorem rep_mul (ρ : G →* (E →L[ℝ] E)) (g h : G) (x : E) : ρ (g * h) x = ρ g (ρ h x) := by
  rw [map_mul]; rfl

/-- The dominating form can be taken positive on the cone. -/
theorem exists_positive_form {ρ : G →* (E →L[ℝ] E)} {C : PointedCone ℝ E}
    (hC : PreservesCone ρ C) (h : CoboundedType ρ C) :
    ∃ φ : E →L[ℝ] ℝ, (∀ x ∈ C, 0 ≤ φ x) ∧ ∀ l : E →L[ℝ] ℝ, ∃ (n : ℕ) (g : Fin n → G),
      ∀ x ∈ C, |l x| ≤ ∑ i, φ (ρ (g i) x) := by
  obtain ⟨φ₀, h⟩ := h
  obtain ⟨n, g, hg⟩ := h φ₀
  have e : ∀ x, (∑ i, φ₀ ∘L ρ (g i)⁻¹ : E →L[ℝ] ℝ) x = ∑ i, φ₀ (ρ (g i)⁻¹ x) := fun x => by
    simp
  refine ⟨∑ i, φ₀ ∘L ρ (g i)⁻¹, fun x hx => ?_, fun l => ?_⟩
  · rw [e]; linarith [(hg x hx).1, (hg x hx).2]
  · obtain ⟨m, k, hk⟩ := h l
    refine ⟨m, fun i => (k i)⁻¹, fun x hx => ?_⟩
    have h1 : ∑ i, φ₀ (ρ (k i)⁻¹ x) ≤ ∑ i, (∑ i, φ₀ ∘L ρ (g i)⁻¹ : E →L[ℝ] ℝ) (ρ (k i)⁻¹ x) :=
      Finset.sum_le_sum fun i _ => by rw [e]; exact (hg _ (hC _ x hx)).1
    exact abs_le.2 ⟨by linarith [(hk x hx).2], (hk x hx).1.trans h1⟩

/-- The values of a form on the orbit of `x`. -/
def orb (ρ : G →* (E →L[ℝ] E)) (x : E) (l : E →L[ℝ] ℝ) (g : G) : ℝ := l (ρ g x)

theorem orb_bounded {ρ : G →* (E →L[ℝ] E)} {x : E}
    (h : Bornology.IsVonNBounded ℝ (Set.range fun g => ρ g x)) (l : E →L[ℝ] ℝ) :
    ∃ M, ∀ g, |orb ρ x l g| ≤ M := by
  obtain ⟨M, hM⟩ := (NormedSpace.isVonNBounded_iff' ℝ).1 (h.image l)
  exact ⟨M, fun g => hM _ ⟨_, ⟨g, rfl⟩, rfl⟩⟩

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

omit [ContinuousSMul ℝ E] in
/-- The normalised average is a pointwise limit of points of the cone. -/
theorem average_mem_closure [DecidableEq G] {ρ : G →* (E →L[ℝ] E)} {C : PointedCone ℝ E}
    (hC : PreservesCone ρ C) {x : E} (hx : x ∈ C)
    (hb : Bornology.IsVonNBounded ℝ (Set.range fun g => ρ g x)) {T : Finset G} {q c : ℝ}
    (hT : Summable fun n => q ^ n * ((T ^ n).card : ℝ)) (hq0 : 0 < q) (hc : 0 ≤ c) :
    (fun l : E →L[ℝ] ℝ => c * av T q (orb ρ x l)) ∈
      closure ((fun (y : E) (l : E →L[ℝ] ℝ) => l y) '' (C : Set E)) := by
  refine mem_closure_of_tendsto (b := atTop) (f := fun (N : ℕ) (l : E →L[ℝ] ℝ) =>
    l (c • ∑ n ∈ Finset.range N, q ^ n • ∑ g ∈ T ^ n, ρ g x)) ?_ (Eventually.of_forall fun N => ?_)
  · refine tendsto_pi_nhds.2 fun l => ?_
    simp only [map_smul, map_sum, smul_eq_mul]
    exact ((av_summable hT hq0 (orb_bounded hb l)).hasSum.tendsto_sum_nat).const_mul c
  · refine ⟨_, ?_, rfl⟩
    refine C.smul_mem hc (Submodule.sum_mem _ fun n _ => ?_)
    exact C.smul_mem (by positivity) (Submodule.sum_mem _ fun g _ => hC g x hx)

/-- A point of the closure of a weakly complete cone, seen as a form on the dual, is in the cone. -/
theorem exists_of_mem_closure {C : PointedCone ℝ E} (hC : WeaklyComplete C)
    {μ : (E →L[ℝ] ℝ) → ℝ}
    (h : μ ∈ closure ((fun (y : E) (l : E →L[ℝ] ℝ) => l y) '' (C : Set E))) :
    ∃ y ∈ C, ∀ l : E →L[ℝ] ℝ, l y = μ l := by
  let ι : E → (E →L[ℝ] ℝ) → ℝ := fun y l => l y
  let F : Filter E := comap ι (𝓝 μ) ⊓ 𝓟 (C : Set E)
  have hF : F.NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU => ?_
    obtain ⟨V, hV, hVU⟩ := mem_comap.1 hU
    obtain ⟨_, h1, y, hy, rfl⟩ := mem_closure_iff_nhds.1 h V hV
    exact ⟨y, hVU h1, hy⟩
  have hl : ∀ l : E →L[ℝ] ℝ, Tendsto l F (𝓝 (μ l)) := fun l =>
    (tendsto_pi_nhds.1 (tendsto_comap.mono_left inf_le_left : Tendsto ι F (𝓝 μ))) l
  obtain ⟨y, hy, h1⟩ := (weaklyComplete_iff C).1 hC F hF
    (mem_inf_of_right (mem_principal_self _)) fun l => ⟨_, hl l⟩
  exact ⟨y, hy, fun l => tendsto_nhds_unique (h1 l) (hl l)⟩

universe u v

theorem property_of_subexponential {G : Type u} [Group G] (hG : Subexponential G) :
    FixedPointPropertyForCones.{u, v} G := by
  classical
  intro E _ _ _ _ _ _ _ ρ C hC _ hcomp ⟨x₀, hx₀, hx₀', hb₀⟩ hcob
  obtain ⟨φ, hφ, hdom⟩ := exists_positive_form hC hcob
  obtain ⟨g₀, hg₀⟩ : ∃ g, 0 < φ (ρ g x₀) := by
    by_contra hc
    push Not at hc
    obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hx₀'
    obtain ⟨n, g, h⟩ := hdom l
    exact hl (abs_nonpos_iff.1 ((h x₀ hx₀).trans (Finset.sum_nonpos fun i _ => hc _)))
  obtain ⟨x, hx, hb, hpos⟩ : ∃ x ∈ C, Bornology.IsVonNBounded ℝ (Set.range fun g => ρ g x) ∧
      0 < φ x := by
    refine ⟨ρ g₀ x₀, hC _ _ hx₀, hb₀.subset ?_, hg₀⟩
    rintro _ ⟨g, rfl⟩
    exact ⟨g * g₀, rep_mul ρ g g₀ x₀⟩
  let T : Finset G × ℕ → Finset G := fun i => i.1 ∪ i.1⁻¹ ∪ {1}
  let q : Finset G × ℕ → ℝ := fun i => 1 - 1 / ((i.2 : ℝ) + 2)
  have hq2 : ∀ i, 2⁻¹ ≤ q i := fun i => by
    have : 1 / ((i.2 : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [i.2.cast_nonneg (α := ℝ)])
    simp only [q]; linarith
  have hq0 : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by norm_num) (hq2 i)
  have hq1 : ∀ i, q i < 1 := fun i => sub_lt_self _ (by positivity)
  have hT : ∀ i, Summable fun n => q i ^ n * ((T i ^ n).card : ℝ) := fun i =>
    summable_card hG (by simp [T]) (hq0 i) (hq1 i)
  have hob := orb_bounded (ρ := ρ) hb
  have horb0 : ∀ ψ : E →L[ℝ] ℝ, (∀ x ∈ C, 0 ≤ ψ x) → ∀ g, 0 ≤ orb ρ x ψ g := fun ψ h g =>
    h _ (hC g x hx)
  let U : Ultrafilter (Finset G × ℕ) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset G × ℕ)) ≤ atTop := Ultrafilter.of_le _
  let a : Finset G × ℕ → (E →L[ℝ] ℝ) → ℝ := fun i l => av (T i) (q i) (orb ρ x l)
  have ha : ∀ i, 0 < a i φ := fun i => by
    have := le_av (hT i) (hq0 i) (hob φ) (horb0 φ hφ)
    have h1 : orb ρ x φ 1 = φ x := by simp [orb]
    rw [h1] at this
    exact hpos.trans_le this
  have hmem : ∀ g, ∀ᶠ i in (U : Filter (Finset G × ℕ)), g ∈ T i := fun g => by
    refine hU ((eventually_ge_atTop (({g} : Finset G), 0)).mono fun i hi => ?_)
    have : g ∈ i.1 := hi.1 (Finset.mem_singleton_self g)
    simp [T, this]
  have hshift : ∀ ψ : E →L[ℝ] ℝ, (∀ x ∈ C, 0 ≤ ψ x) → ∀ g i, g ∈ T i →
      a i (ψ ∘L ρ g) ≤ (q i)⁻¹ * a i ψ := fun ψ h g i hg => by
    have h1 := av_shift (hT i) (hq0 i) (hob ψ) (horb0 ψ h) hg
    have h2 : (fun k => orb ρ x ψ (g * k)) = orb ρ x (ψ ∘L ρ g) := by
      ext k; exact congrArg ψ (rep_mul ρ g k x)
    rwa [h2] at h1
  have hlim : ∀ l : E →L[ℝ] ℝ, ∃ b, Tendsto (fun i => (a i φ)⁻¹ * a i l) U (𝓝 b) := by
    intro l
    obtain ⟨n, g, h⟩ := hdom l
    have h1 : ∀ᶠ i in (U : Filter (Finset G × ℕ)),
        (a i φ)⁻¹ * a i l ∈ Set.Icc (-(n * 2 : ℝ)) (n * 2) := by
      filter_upwards [eventually_all.2 fun j => hmem (g j)] with i hi
      have e1 : av (T i) (q i) (fun k => ∑ j, orb ρ x (φ ∘L ρ (g j)) k) ≤ n * 2 * a i φ := by
        rw [av_sum (hT i) (hq0 i) _ fun j => hob (φ ∘L ρ (g j))]
        calc ∑ j, av (T i) (q i) (orb ρ x (φ ∘L ρ (g j))) ≤ ∑ _j : Fin n, 2 * a i φ := by
              refine Finset.sum_le_sum fun j _ => (hshift φ hφ (g j) i (hi j)).trans ?_
              refine mul_le_mul_of_nonneg_right ?_ (ha i).le
              rw [inv_le_comm₀ (hq0 i) two_pos]; exact hq2 i
          _ = _ := by simp [mul_assoc]
      have hsb : ∃ M, ∀ k, |∑ j, orb ρ x (φ ∘L ρ (g j)) k| ≤ M := by
        choose M hM using fun j => hob (φ ∘L ρ (g j))
        exact ⟨∑ j, M j, fun k => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => hM j k)⟩
      have h2 : ∀ k, |orb ρ x l k| ≤ ∑ j, orb ρ x (φ ∘L ρ (g j)) k := fun k => h _ (hC k x hx)
      have e2 : a i l ≤ n * 2 * a i φ := (av_mono (hT i) (hq0 i) (hob l) hsb fun k =>
        (abs_le.1 (h2 k)).2).trans e1
      have hnb : ∃ M, ∀ k, |-orb ρ x l k| ≤ M := by
        obtain ⟨M, hM⟩ := hob l; exact ⟨M, fun k => by rw [abs_neg]; exact hM k⟩
      have e3 : -a i l ≤ n * 2 * a i φ := by
        rw [← av_neg]
        exact (av_mono (hT i) (hq0 i) hnb hsb fun k => (neg_le_abs _).trans (h2 k)).trans e1
      rw [inv_mul_eq_div]
      exact ⟨by rw [le_div_iff₀ (ha i)]; linarith, by rw [div_le_iff₀ (ha i)]; exact e2⟩
    obtain ⟨b, _, hb⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun i => (a i φ)⁻¹ * a i l)
      (le_principal_iff.2 (Ultrafilter.mem_map.2 h1))
    exact ⟨b, hb⟩
  choose μ hμ using hlim
  obtain ⟨y, hy, hyμ⟩ := exists_of_mem_closure hcomp (μ := μ)
    (isClosed_closure.mem_of_tendsto (tendsto_pi_nhds.2 hμ) (Eventually.of_forall fun i =>
      average_mem_closure hC hx hb (hT i) (hq0 i) (inv_nonneg.2 (ha i).le)))
  have hqlim : Tendsto (fun i => (q i)⁻¹) U (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      simpa using (this.inv_tendsto_atTop).const_sub 1
    have h2 : Tendsto q U (𝓝 1) := (h1.comp (by rw [← prod_atTop_atTop_eq]; exact tendsto_snd)).mono_left hU
    simpa using h2.inv₀ one_ne_zero
  have hle : ∀ ψ : E →L[ℝ] ℝ, (∀ x ∈ C, 0 ≤ ψ x) → ∀ g, ψ (ρ g y) ≤ ψ y := by
    intro ψ h g
    have h1 : ψ (ρ g y) = μ (ψ ∘L ρ g) := hyμ (ψ ∘L ρ g)
    rw [h1, hyμ ψ]
    have h2 := hqlim.mul (hμ ψ)
    rw [one_mul] at h2
    refine le_of_tendsto_of_tendsto (hμ (ψ ∘L ρ g)) h2 ?_
    filter_upwards [hmem g] with i hi
    have h3 := mul_le_mul_of_nonneg_left (hshift ψ h g i hi) (inv_nonneg.2 (ha i).le)
    linarith
  have heq : ∀ ψ : E →L[ℝ] ℝ, (∀ x ∈ C, 0 ≤ ψ x) → ∀ g, ψ (ρ g y) = ψ y := by
    intro ψ h g
    refine le_antisymm (hle ψ h g) ?_
    have h1 := hle (ψ ∘L ρ g) (fun z hz => h _ (hC g z hz)) g⁻¹
    have h2 : ρ g (ρ g⁻¹ y) = y := by rw [← rep_mul, mul_inv_cancel, map_one]; rfl
    simpa [h2] using h1
  refine ⟨y, hy, ?_, fun g => ?_⟩
  · rintro rfl
    have h1 := hyμ φ
    have h2 : μ φ = 1 := tendsto_nhds_unique (hμ φ) (by
      simp only [inv_mul_cancel₀ (ha _).ne']; exact tendsto_const_nhds)
    rw [h2, map_zero] at h1
    exact zero_ne_one h1
  · by_contra hne
    obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.2 hne)
    obtain ⟨n, k, h⟩ := hdom l
    have e : ∀ z, (∑ i, φ ∘L ρ (k i) : E →L[ℝ] ℝ) z = ∑ i, φ (ρ (k i) z) := fun z => by simp
    have h1 := heq (∑ i, φ ∘L ρ (k i)) (fun z hz => by
      rw [e]; exact Finset.sum_nonneg fun i _ => hφ _ (hC _ z hz)) g
    have h2 := heq (l + ∑ i, φ ∘L ρ (k i)) (fun z hz => by
      have := (abs_le.1 (h z hz)).1
      rw [add_apply, e]; linarith) g
    rw [add_apply, add_apply, h1] at h2
    exact hl (by rw [map_sub]; linarith)

end ConeFixedPoint
