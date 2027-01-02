import conjectures.cone_fixed_point_growth.Weak
import Mathlib.Algebra.Order.Group.PosPart

/-! A bounded function that can be cut into finitely many pieces whose right translates add up to
more than the function gives a cone without a non-zero fixed point. -/

namespace ConeFixedPoint

open Filter Topology

universe u

variable {G : Type u} [Group G]

/-- The functions that are dominated by finitely many right translates of `f`. -/
def dominated (f : G → ℝ) : Submodule ℝ (G → ℝ) where
  carrier := {φ | ∃ (n : ℕ) (g : Fin n → G), ∀ x, |φ x| ≤ ∑ i, f (x * g i)}
  zero_mem' := ⟨0, Fin.elim0, by simp⟩
  add_mem' := by
    rintro φ ψ ⟨n, g, hg⟩ ⟨m, k, hk⟩
    refine ⟨n + m, Fin.append g k, fun x => ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact (abs_add_le _ _).trans (add_le_add (hg x) (hk x))
  smul_mem' := by
    rintro c φ ⟨n, g, hg⟩
    obtain ⟨N, hN⟩ := exists_nat_ge |c|
    refine ⟨N * n, fun i => g (finProdFinEquiv.symm i).2, fun x => ?_⟩
    have h0 : 0 ≤ ∑ i, f (x * g i) := (abs_nonneg _).trans (hg x)
    calc |(c • φ) x| = |c| * |φ x| := by simp [abs_mul]
      _ ≤ N * ∑ i, f (x * g i) := mul_le_mul hN (hg x) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = ∑ p : Fin N × Fin n, f (x * g p.2) := by
          rw [Fintype.sum_prod_type]; simp
      _ = _ := (finProdFinEquiv.symm.sum_comp fun p : Fin N × Fin n => f (x * g p.2)).symm

/-- Right translation on the dominated functions. -/
def rt (f : G → ℝ) (g : G) : dominated f →ₗ[ℝ] dominated f where
  toFun φ := ⟨fun x => φ.1 (x * g), by
    obtain ⟨n, k, hk⟩ := φ.2
    exact ⟨n, fun i => g * k i, fun x => by simpa [mul_assoc] using hk (x * g)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The algebraic dual of the dominated functions, with the topology of pointwise convergence. -/
def Dl (f : G → ℝ) : Type u :=
  WeakBilin (LinearMap.id : (dominated f →ₗ[ℝ] ℝ) →ₗ[ℝ] (dominated f →ₗ[ℝ] ℝ))

noncomputable instance (f : G → ℝ) : AddCommGroup (Dl f) := WeakBilin.instAddCommGroup _
noncomputable instance (f : G → ℝ) : Module ℝ (Dl f) := WeakBilin.instModule_1 _
instance (f : G → ℝ) : TopologicalSpace (Dl f) := WeakBilin.instTopologicalSpace _
instance (f : G → ℝ) : IsTopologicalAddGroup (Dl f) := WeakBilin.instIsTopologicalAddGroup _
instance (f : G → ℝ) : ContinuousSMul ℝ (Dl f) := WeakBilin.instContinuousSMul _
instance (f : G → ℝ) : LocallyConvexSpace ℝ (Dl f) :=
  WeakBilin.locallyConvexSpace (𝕜 := ℝ) (B := LinearMap.id)

/-- The value of a form at a dominated function. -/
def ev {f : G → ℝ} (m : Dl f) (φ : dominated f) : ℝ := (show dominated f →ₗ[ℝ] ℝ from m) φ

theorem ev_continuous {f : G → ℝ} (φ : dominated f) : Continuous fun m : Dl f => ev m φ :=
  WeakBilin.eval_continuous (LinearMap.id : (dominated f →ₗ[ℝ] ℝ) →ₗ[ℝ] _) φ

theorem ev_ext {f : G → ℝ} {m m' : Dl f} (h : ∀ φ, ev m φ = ev m' φ) : m = m' :=
  LinearMap.ext (f := (show dominated f →ₗ[ℝ] ℝ from m)) h

/-- The representation on the dual. -/
def dualRep (f : G → ℝ) : G →* (Dl f →L[ℝ] Dl f) where
  toFun g :=
    { toFun := fun m => (show dominated f →ₗ[ℝ] ℝ from m) ∘ₗ rt f g⁻¹
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := WeakBilin.continuous_of_continuous_eval _ fun φ => ev_continuous (rt f g⁻¹ φ) }
  map_one' := by
    ext m
    refine ev_ext fun φ => ?_
    show ev m (rt f 1⁻¹ φ) = ev m φ
    congr 1
    ext x
    simp [rt]
  map_mul' g h := by
    ext m
    refine ev_ext fun φ => ?_
    show ev m (rt f (g * h)⁻¹ φ) = ev m (rt f h⁻¹ (rt f g⁻¹ φ))
    congr 1
    ext x
    simp [rt, mul_assoc]

theorem ev_dualRep {f : G → ℝ} (g : G) (m : Dl f) (φ : dominated f) :
    ev (dualRep f g m) φ = ev m (rt f g⁻¹ φ) := rfl

/-- The cone of positive forms. -/
def posCone (f : G → ℝ) : PointedCone ℝ (Dl f) where
  carrier := {m | ∀ φ : dominated f, (∀ x, 0 ≤ φ.1 x) → 0 ≤ ev m φ}
  zero_mem' := fun _ _ => le_rfl
  add_mem' := fun ha hb φ h => add_nonneg (ha φ h) (hb φ h)
  smul_mem' := fun c _ ha φ h => mul_nonneg c.2 (ha φ h)

section

variable {f : G → ℝ}

theorem ev_add (m : Dl f) (φ ψ : dominated f) : ev m (φ + ψ) = ev m φ + ev m ψ :=
  map_add (show dominated f →ₗ[ℝ] ℝ from m) φ ψ

theorem ev_sub (m : Dl f) (φ ψ : dominated f) : ev m (φ - ψ) = ev m φ - ev m ψ :=
  map_sub (show dominated f →ₗ[ℝ] ℝ from m) φ ψ

theorem ev_sum (m : Dl f) {ι : Type*} (s : Finset ι) (φ : ι → dominated f) :
    ev m (∑ i ∈ s, φ i) = ∑ i ∈ s, ev m (φ i) :=
  map_sum (show dominated f →ₗ[ℝ] ℝ from m) φ s

theorem ev_smul (m : Dl f) (c : ℝ) (φ : dominated f) : ev m (c • φ) = c * ev m φ :=
  map_smul (show dominated f →ₗ[ℝ] ℝ from m) c φ

theorem ev_mono {m : Dl f} (hm : m ∈ posCone f) {φ ψ : dominated f} (h : ∀ x, φ.1 x ≤ ψ.1 x) :
    ev m φ ≤ ev m ψ := by
  have := hm (ψ - φ) fun x => sub_nonneg.2 (h x)
  rw [ev_sub] at this
  linarith

theorem exists_form (l : Dl f →L[ℝ] ℝ) : ∃ φ : dominated f, ∀ m, l m = ev m φ := by
  obtain ⟨φ, rfl⟩ := LinearMap.dualEmbedding_surjective
    (LinearMap.id : (dominated f →ₗ[ℝ] ℝ) →ₗ[ℝ] _) l
  exact ⟨φ, fun _ => rfl⟩

/-- The absolute value of a dominated function. -/
def absD (φ : dominated f) : dominated f :=
  ⟨fun x => |φ.1 x|, by obtain ⟨n, g, h⟩ := φ.2; exact ⟨n, g, fun x => by simpa using h x⟩⟩

instance : T2Space (Dl f) :=
  (WeakBilin.isEmbedding (B := (LinearMap.id : (dominated f →ₗ[ℝ] ℝ) →ₗ[ℝ] _))
    Function.injective_id).t2Space

theorem posCone_proper : Proper (posCone f) := by
  intro m hm hm'
  have h0 : ∀ φ : dominated f, (∀ x, 0 ≤ φ.1 x) → ev m φ = 0 := fun φ h =>
    le_antisymm (neg_nonneg.1 (hm' φ h)) (hm φ h)
  refine ev_ext fun φ => ?_
  show ev m φ = 0
  have h1 : φ = absD φ - (absD φ - φ) := by abel
  rw [h1, ev_sub, h0 _ fun x => abs_nonneg _, h0 _ fun x => sub_nonneg.2 (le_abs_self _), sub_zero]

theorem posCone_complete : WeaklyComplete (posCone f) := by
  rw [weaklyComplete_iff]
  intro F hF hCF hl
  have h1 : ∀ φ : dominated f, ∃ a, Tendsto (fun m : Dl f => ev m φ) F (𝓝 a) := fun φ =>
    hl ⟨⟨⟨fun m => ev m φ, fun _ _ => rfl⟩, fun _ _ => rfl⟩, ev_continuous φ⟩
  choose a ha using h1
  let m : Dl f := (show dominated f →ₗ[ℝ] ℝ from
    { toFun := a
      map_add' := fun φ ψ => tendsto_nhds_unique (ha (φ + ψ))
        (((ha φ).add (ha ψ)).congr fun m => (ev_add m φ ψ).symm)
      map_smul' := fun c φ => tendsto_nhds_unique (ha (c • φ))
        (((ha φ).const_mul c).congr fun m => (ev_smul m c φ).symm) })
  refine ⟨m, fun φ h => ?_, fun l => ?_⟩
  · refine ge_of_tendsto (ha φ) ?_
    filter_upwards [hCF] with m' hm'
    exact hm' φ h
  · obtain ⟨φ, hφ⟩ := exists_form l
    rw [hφ]
    exact (ha φ).congr fun m' => (hφ m').symm

theorem posCone_preserved : PreservesCone (dualRep f) (posCone f) :=
  fun g _ hm φ h => hm (rt f g⁻¹ φ) fun x => h (x * g⁻¹)

/-- `f` itself. -/
def self (hf : ∀ x, 0 ≤ f x) : dominated f :=
  ⟨f, 1, fun _ => 1, fun x => by simp [abs_of_nonneg (hf x)]⟩

theorem le_sum_translates (hf : ∀ x, 0 ≤ f x) (φ : dominated f) :
    ∃ (n : ℕ) (g : Fin n → G), ∀ m ∈ posCone f,
      |ev m φ| ≤ ∑ i, ev (dualRep f (g i)⁻¹ m) (self hf) := by
  obtain ⟨n, g, h⟩ := φ.2
  refine ⟨n, g, fun m hm => ?_⟩
  simp only [ev_dualRep, inv_inv]
  rw [← ev_sum]
  have hs : ∀ x, (∑ i, rt f (g i) (self hf)).1 x = ∑ i, f (x * g i) := by
    intro x
    rw [Submodule.coe_sum, Finset.sum_apply]
    rfl
  refine abs_le.2 ⟨?_, ev_mono hm fun x => (le_abs_self _).trans ((h x).trans (hs x).ge)⟩
  have h2 : ev m (-φ) = -ev m φ := map_neg (show dominated f →ₗ[ℝ] ℝ from m) φ
  have h3 := ev_mono hm (φ := -φ) fun x => (neg_le_abs (φ.1 x)).trans ((h x).trans (hs x).ge)
  linarith

theorem posCone_cobounded (hf : ∀ x, 0 ≤ f x) : CoboundedType (dualRep f) (posCone f) := by
  refine ⟨⟨⟨⟨fun m => ev m (self hf), fun _ _ => rfl⟩, fun _ _ => rfl⟩, ev_continuous _⟩,
    fun l => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_form l
  obtain ⟨n, g, h⟩ := le_sum_translates hf φ
  refine ⟨n, g, fun m hm => ?_⟩
  rw [hφ]
  have := abs_le.1 (h m hm)
  exact ⟨this.2, neg_le.1 this.1⟩

theorem posCone_bounded (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (h1 : f 1 = 1) :
    LocallyBoundedType (dualRep f) (posCone f) := by
  let δ : Dl f := (show dominated f →ₗ[ℝ] ℝ from
    { toFun := fun φ => φ.1 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
  refine ⟨δ, fun φ h => h 1, fun h => ?_, ?_⟩
  · have h2 : ev δ (self hf) = 0 := by rw [h]; rfl
    have h3 : ev δ (self hf) = f 1 := rfl
    rw [h3, h1] at h2
    exact one_ne_zero h2
  · refine (LinearMap.weakBilin_withSeminorms (LinearMap.id : (dominated f →ₗ[ℝ] ℝ) →ₗ[ℝ]
      (dominated f →ₗ[ℝ] ℝ))).isVonNBounded_iff_seminorm_bounded.2 fun φ => ?_
    obtain ⟨n, g, h⟩ := φ.2
    refine ⟨n + 1, by positivity, ?_⟩
    rintro _ ⟨k, rfl⟩
    show ‖φ.1 (1 * k⁻¹)‖ < n + 1
    rw [Real.norm_eq_abs]
    refine (h _).trans_lt (lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hf1 _) ?_)
    simp

/-- A function with a paradoxical cutting gives a cone without a non-zero fixed point. -/
theorem not_property {T : Finset G} {q : ℝ} {c : G → G → ℝ} (hq : 1 < q) (hf : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) (h1 : f 1 = 1) (hc : ∀ t x, 0 ≤ c t x) (hs : ∀ x, ∑ t ∈ T, c t x ≤ f x)
    (hp : ∀ x, ∑ t ∈ T, c t (x * t) = q * f x) : ¬ FixedPointPropertyForCones.{u, u} G := by
  classical
  intro H
  obtain ⟨m, hm, hm0, hfix⟩ := H (Dl f) (dualRep f) (posCone f) posCone_preserved posCone_proper
    posCone_complete (posCone_bounded hf hf1 h1) (posCone_cobounded hf)
  have hinv : ∀ g φ, ev m (rt f g φ) = ev m φ := by
    intro g φ
    have := ev_dualRep g⁻¹ m φ
    rw [hfix, inv_inv] at this
    exact this.symm
  let d : G → dominated f := fun t => if h : t ∈ T then ⟨c t, 1, fun _ => 1, fun x => by
    rw [abs_of_nonneg (hc t x)]
    simpa using (Finset.single_le_sum (fun t _ => hc t x) h).trans (hs x)⟩ else 0
  have hd : ∀ t ∈ T, ∀ x, (d t).1 x = c t x := fun t ht x => by simp only [d, dite_eq_left ht]
  have e1 : ev m (∑ t ∈ T, d t) ≤ ev m (self hf) := ev_mono hm fun x => by
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_congr rfl fun t ht => hd t ht x]
    exact hs x
  have e2 : ∑ t ∈ T, rt f t (d t) = q • self hf := by
    ext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    exact (Finset.sum_congr rfl fun t ht => hd t ht (x * t)).trans (hp x)
  have e3 : ev m (∑ t ∈ T, d t) = q * ev m (self hf) := by
    rw [← ev_smul, ← e2, ev_sum, ev_sum]
    exact Finset.sum_congr rfl fun t _ => (hinv t _).symm
  have e4 : 0 ≤ ev m (self hf) := hm _ hf
  have e5 : ev m (self hf) = 0 := by nlinarith
  refine hm0 (ev_ext fun φ => ?_)
  show ev m φ = 0
  obtain ⟨n, g, h⟩ := le_sum_translates hf φ
  have h2 := h m hm
  simp only [hfix, e5, Finset.sum_const_zero] at h2
  exact abs_nonpos_iff.1 h2

end

end ConeFixedPoint
