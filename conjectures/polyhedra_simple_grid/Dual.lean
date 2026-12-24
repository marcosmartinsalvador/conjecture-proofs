import conjectures.polyhedra_simple_grid.Faces
import conjectures.polyhedra_simple_grid.Triangles

/-! Section 1 of `PROOF.md`: the sides of a polyhedron with three sides at each corner are the corners of a polyhedron with
triangular faces. -/

namespace PolyhedraGrid

open Finset Classical

variable {n : ℕ} {p : Fin n → Fin 3 → ℝ}

/-- every face other than the whole lies on a side -/
theorem exists_side {S : Finset (Fin n)} (h : IsFace p S) (hS : S ≠ univ) : ∃ T, IsSide p T ∧ S ⊆ T := by
  obtain ⟨T, hT, hT'⟩ := Finite.exists_le_maximal (p := fun S => IsFace p S ∧ S ≠ univ) (a := S) ⟨h, hS⟩
  exact ⟨T, hT', hT⟩

theorem mem_hull {ι : Type} [Fintype ι] {P : ι → Fin 3 → ℝ} {v : Fin 3 → ℝ} (h : v ∈ convexHull ℝ (Set.range P)) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ u : Fin 3 → ℝ, u ⬝ᵥ v = ∑ i, w i * (u ⬝ᵥ P i) := by
  refine convexHull_min (t := {v | ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ u : Fin 3 → ℝ, u ⬝ᵥ v = ∑ i, w i * (u ⬝ᵥ P i)})
    ?_ ?_ h
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun j => if j = i then 1 else 0, fun j => by beta_reduce; split_ifs <;> norm_num, by simp, fun u => by simp⟩
  · rintro x ⟨w, h1, h2, h3⟩ y ⟨w', h1', h2', h3'⟩ a b ha hb hab
    refine ⟨fun i => a * w i + b * w' i, fun i => add_nonneg (mul_nonneg ha (h1 i)) (mul_nonneg hb (h1' i)), ?_, fun u => ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, h2, h2']; linarith
    · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, h3, h3', smul_eq_mul, smul_eq_mul, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring

theorem exists_dot (f : StrongDual ℝ (Fin 3 → ℝ)) : ∃ u : Fin 3 → ℝ, ∀ v, f v = u ⬝ᵥ v := by
  refine ⟨fun k => f (Pi.single k 1), fun v => ?_⟩
  have := LinearMap.pi_apply_eq_sum_univ f.toLinearMap v
  rw [ContinuousLinearMap.coe_coe] at this
  rw [this, dotProduct]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, mul_comm]; congr 2; funext j; simp [Pi.single_apply, eq_comm]

/-- a mean of numbers `≤ 1` is `1` only if all of them are -/
theorem mean_eq {ι : Type} [Fintype ι] {w a : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (ha : ∀ i, a i ≤ 1) (h : ∑ i, w i * a i = 1)
    {i : ι} (hi : w i ≠ 0) : a i = 1 := by
  have e : ∑ i, w i * (1 - a i) = 0 := by simp only [mul_sub, mul_one, sum_sub_distrib]; rw [h1, h]; ring
  have := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (h0 i) (sub_nonneg.2 (ha i))).1 e i (mem_univ i)
  have := (mul_eq_zero.1 this).resolve_left hi
  linarith

/-- the polyhedron moved so that the mean of its corners is the origin, and a linear function for each side -/
structure Centred (p P : Fin n → Fin 3 → ℝ) {N : ℕ} (F : Fin N → Finset (Fin n)) (M : Fin N → Fin 3 → ℝ) : Prop where
  shift : ∃ o : Fin 3 → ℝ, ∀ i, P i = p i - o
  sum : ∀ u : Fin 3 → ℝ, ∑ i, u ⬝ᵥ P i = 0
  inj : Function.Injective F
  side : ∀ S, IsSide p S ↔ ∃ f, F f = S
  on : ∀ f, ∀ i ∈ F f, M f ⬝ᵥ P i = 1
  inside : ∀ f, ∀ i ∉ F f, M f ⬝ᵥ P i < 1

theorem normal {P : Fin n → Fin 3 → ℝ} {o : Fin 3 → ℝ} (ho : ∀ i, P i = p i - o) (hs : ∀ u : Fin 3 → ℝ, ∑ i, u ⬝ᵥ P i = 0)
    {S : Finset (Fin n)} (h : IsFace p S) (hS : S ≠ univ) : ∃ u : Fin 3 → ℝ, (∀ i ∈ S, u ⬝ᵥ P i = 1) ∧ ∀ i ∉ S, u ⬝ᵥ P i < 1 := by
  obtain ⟨u, c, h1, h2⟩ := h
  have e : ∀ i, u ⬝ᵥ P i = u ⬝ᵥ p i - u ⬝ᵥ o := fun i => by rw [ho, dotProduct_sub]
  obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by by_contra hcon; push Not at hcon; exact hS (eq_univ_iff_forall.2 hcon)
  have hc : 0 < c - u ⬝ᵥ o := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ i, u ⬝ᵥ P i ≤ 0 := fun i => by
      rw [e]; by_cases hi : i ∈ S
      · rw [h1 i hi]; exact hcon
      · have := h2 i hi; linarith
    have := sum_lt_sum (s := univ) (f := fun i => u ⬝ᵥ P i) (g := fun _ => (0 : ℝ)) (fun i _ => hle i)
      ⟨j, mem_univ j, by have := h2 j hj; rw [e]; linarith⟩
    rw [hs, sum_const_zero] at this; exact lt_irrefl _ this
  refine ⟨(c - u ⬝ᵥ o)⁻¹ • u, fun i hi => ?_, fun i hi => ?_⟩
  · rw [smul_dotProduct, e, h1 i hi, smul_eq_mul, inv_mul_cancel₀ hc.ne']
  · rw [smul_dotProduct, e, smul_eq_mul, inv_mul_lt_iff₀ hc, mul_one]; linarith [h2 i hi]

theorem exists_centred (hn : 0 < n) (p : Fin n → Fin 3 → ℝ) : ∃ (P : Fin n → Fin 3 → ℝ) (N : ℕ) (F : Fin N → Finset (Fin n)) (M : Fin N → Fin 3 → ℝ),
    Centred p P F M := by
  let o : Fin 3 → ℝ := (n : ℝ)⁻¹ • ∑ i, p i
  let P : Fin n → Fin 3 → ℝ := fun i => p i - o
  have hs : ∀ u : Fin 3 → ℝ, ∑ i, u ⬝ᵥ P i = 0 := fun u => by
    simp only [P, o, dotProduct_sub, sum_sub_distrib, dotProduct_smul, dotProduct_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp; ring
  let E := Fintype.equivFin {S // IsSide p S}
  let F : Fin (Fintype.card {S // IsSide p S}) → Finset (Fin n) := fun f => (E.symm f).1
  have hF : ∀ f, IsSide p (F f) := fun f => (E.symm f).2
  choose M h1 h2 using fun f => normal (P := P) (o := o) (fun i => rfl) hs (hF f).prop.1 (hF f).prop.2
  refine ⟨P, _, F, M, ⟨o, fun i => rfl⟩, hs, fun f g h => E.symm.injective (Subtype.ext h), fun S => ⟨fun h => ⟨E ⟨S, h⟩, ?_⟩, ?_⟩, h1, h2⟩
  · simp only [F, Equiv.symm_apply_apply]
  · rintro ⟨f, rfl⟩; exact hF f

namespace Centred

variable {P : Fin n → Fin 3 → ℝ} {N : ℕ} {F : Fin N → Finset (Fin n)} {M : Fin N → Fin 3 → ℝ}

theorem le (E : Centred p P F M) (f : Fin N) (i : Fin n) : M f ⬝ᵥ P i ≤ 1 := by
  by_cases h : i ∈ F f
  exacts [(E.on f i h).le, (E.inside f i h).le]

theorem on_iff (E : Centred p P F M) (f : Fin N) (i : Fin n) : M f ⬝ᵥ P i = 1 ↔ i ∈ F f :=
  ⟨fun h => by by_contra hi; exact (E.inside f i hi).ne h, E.on f i⟩

theorem const (E : Centred p P F M) (H : affineSpan ℝ (Set.range p) = ⊤) {u : Fin 3 → ℝ} {c : ℝ} (h : ∀ i, u ⬝ᵥ P i = c) : u = 0 := by
  obtain ⟨o, ho⟩ := E.shift
  refine const_of_solid (c := c + u ⬝ᵥ o) H fun i => ?_
  have := h i; rw [ho, dotProduct_sub] at this; linarith

theorem face_of (E : Centred p P F M) {u : Fin 3 → ℝ} {c : ℝ} (h : ∀ i, u ⬝ᵥ P i ≤ c) : IsFace p (univ.filter fun i => u ⬝ᵥ P i = c) := by
  obtain ⟨o, ho⟩ := E.shift
  have e : ∀ i, u ⬝ᵥ P i = u ⬝ᵥ p i - u ⬝ᵥ o := fun i => by rw [ho, dotProduct_sub]
  refine ⟨u, c + u ⬝ᵥ o, fun i hi => ?_, fun i hi => ?_⟩
  · have := (mem_filter.1 hi).2; rw [e] at this; linarith
  · have := lt_of_le_of_ne (h i) fun h' => hi (mem_filter.2 ⟨mem_univ _, h'⟩); rw [e] at this; linarith

/-- (1.1) -/
theorem mem (E : Centred p P F M) (hn : 0 < n) (H : affineSpan ℝ (Set.range p) = ⊤) {v : Fin 3 → ℝ} (hv : ∀ f, M f ⬝ᵥ v ≤ 1) :
    v ∈ convexHull ℝ (Set.range P) := by
  set C := convexHull ℝ (Set.range P) with hC
  have hP : ∀ i, P i ∈ C := fun i => subset_convexHull _ _ ⟨i, rfl⟩
  have cC : Convex ℝ C := convex_convexHull _ _
  have clC : IsClosed C := (Set.finite_range P).isClosed_convexHull ℝ
  have hint : (interior C).Nonempty := interior_convexHull_nonempty_iff_affineSpan_eq_top.2
    (solid_of_const ⟨0, hn⟩ fun u hu => E.const H hu)
  have h0 : (0 : Fin 3 → ℝ) ∈ interior C := by
    by_contra hcon
    obtain ⟨g, hg, hle⟩ := geometric_hahn_banach_of_nonempty_interior_point cC hcon hint
    obtain ⟨u, hu⟩ := exists_dot g
    apply hg
    have h1 : ∀ i, u ⬝ᵥ P i ≤ 0 := fun i => by have := hle _ (hP i); rw [map_zero, hu] at this; exact this
    have h2 : ∀ i, u ⬝ᵥ P i = 0 := fun i => (sum_eq_zero_iff_of_nonpos fun i _ => h1 i).1 (E.sum u) i (mem_univ i)
    ext v; rw [hu, E.const H h2]; simp
  have hnh : C ∈ nhds (0 : Fin 3 → ℝ) := mem_interior_iff_mem_nhds.1 h0
  by_contra hvC
  have hg : 1 < gauge C v := by
    by_contra hcon
    push Not at hcon
    rw [gauge_le_one_iff_mem_closure cC hnh, clC.closure_eq] at hcon
    exact hvC hcon
  have hg0 : 0 < gauge C v := by linarith
  set y := (gauge C v)⁻¹ • v with hy
  have hy1 : gauge C y = 1 := by
    rw [hy, gauge_smul_of_nonneg (inv_nonneg.2 hg0.le), smul_eq_mul, inv_mul_cancel₀ hg0.ne']
  have hyC : y ∈ C := by rw [← clC.closure_eq, ← gauge_le_one_iff_mem_closure cC hnh]; exact hy1.le
  have hyI : y ∉ interior C := by rw [← gauge_lt_one_iff_mem_interior cC hnh, hy1]; exact lt_irrefl _
  obtain ⟨g, hg', hle⟩ := geometric_hahn_banach_of_nonempty_interior_point cC hyI hint
  obtain ⟨u, hu⟩ := exists_dot g
  have hle' : ∀ i, u ⬝ᵥ P i ≤ u ⬝ᵥ y := fun i => by have := hle _ (hP i); rw [hu, hu] at this; exact this
  obtain ⟨T, hT, hST⟩ := exists_side (E.face_of hle') (fun h => hg' (by
    have : u = 0 := E.const H fun i => (mem_filter.1 (eq_univ_iff_forall.1 h i)).2
    ext v; rw [hu, this]; simp))
  obtain ⟨f, rfl⟩ := (E.side T).1 hT
  obtain ⟨w, w0, w1, w2⟩ := mem_hull hyC
  have hs : ∀ i, w i ≠ 0 → i ∈ F f := by
    intro i hi
    refine hST (mem_filter.2 ⟨mem_univ i, ?_⟩)
    have e : ∑ i, w i * (u ⬝ᵥ y - u ⬝ᵥ P i) = 0 := by
      simp only [mul_sub, sum_sub_distrib]; rw [← sum_mul, w1, ← w2 u]; ring
    have := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (w0 i) (sub_nonneg.2 (hle' i))).1 e i (mem_univ i)
    have := (mul_eq_zero.1 this).resolve_left hi; linarith
  have e : M f ⬝ᵥ y = 1 := by
    rw [w2, ← w1]; refine sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0
    · rw [hi, zero_mul]
    · rw [E.on f i (hs i hi), mul_one]
  rw [hy, dotProduct_smul, smul_eq_mul, inv_mul_eq_one₀ hg0.ne'] at e
  linarith [hv f]

/-- the polyhedron is bounded -/
theorem bounded (E : Centred p P F M) (hn : 0 < n) (H : affineSpan ℝ (Set.range p) = ⊤) {v : Fin 3 → ℝ} (hv : ∀ f, M f ⬝ᵥ v ≤ 0) : v = 0 := by
  by_contra hne
  have hpos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun k _ => mul_self_nonneg (v k)) fun h => hne (dotProduct_self_eq_zero.1 h.symm)
  let B := ∑ i, |v ⬝ᵥ P i|
  have hB : 0 ≤ B := sum_nonneg fun i _ => abs_nonneg _
  let t := (B + 1) / (v ⬝ᵥ v)
  have ht : 0 ≤ t := div_nonneg (by linarith) hpos.le
  obtain ⟨w, w0, w1, w2⟩ := mem_hull (E.mem hn H (v := t • v) fun f => by
    rw [dotProduct_smul, smul_eq_mul]; have := mul_nonpos_of_nonneg_of_nonpos ht (hv f); linarith)
  have h1 := w2 v
  rw [dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h1
  have h2 : ∑ i, w i * (v ⬝ᵥ P i) ≤ ∑ i, w i * B := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (single_le_sum (f := fun i => |v ⬝ᵥ P i|) (fun i _ => abs_nonneg _) (mem_univ i))) (w0 i)
  rw [← sum_mul, w1] at h2; linarith

/-- a linear function that is at most `1` on the corners is a mixture of the functions of the sides -/
theorem mem' (E : Centred p P F M) (hn : 0 < n) (H : affineSpan ℝ (Set.range p) = ⊤) {u : Fin 3 → ℝ} (hu : ∀ i, u ⬝ᵥ P i ≤ 1) :
    u ∈ convexHull ℝ (Set.range M) := by
  by_contra hcon
  obtain ⟨g, c, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) ((Set.finite_range M).isClosed_convexHull ℝ) hcon
  obtain ⟨v, hv⟩ := exists_dot g
  have h1' : ∀ f, M f ⬝ᵥ v < c := fun f => by have := h1 _ (subset_convexHull ℝ _ ⟨f, rfl⟩); rw [hv, dotProduct_comm] at this; exact this
  rw [hv, dotProduct_comm] at h2
  rcases le_or_gt c 0 with hc | hc
  · have h0 := E.bounded hn H (v := v) fun f => (h1' f).le.trans hc
    obtain ⟨f⟩ : Nonempty (Fin N) := by
      by_contra hN
      have := congrFun (E.bounded hn H (v := fun _ => 1) fun f => (hN ⟨f⟩).elim) 0
      norm_num at this
    have := h1' f
    rw [h0, dotProduct_zero] at h2 this; linarith
  · obtain ⟨w, w0, w1, w2⟩ := mem_hull (E.mem hn H (v := c⁻¹ • v) fun f => by
      rw [dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hc, mul_one]; exact (h1' f).le)
    have h3 := w2 u
    have h4 : ∑ i, w i * (u ⬝ᵥ P i) ≤ ∑ i, w i * 1 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (w0 i)
    rw [← h3, ← sum_mul, w1, dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hc] at h4
    linarith

/-- (1.3) -/
theorem face_iff (E : Centred p P F M) (hn : 0 < n) (H : affineSpan ℝ (Set.range p) = ⊤) {I : Fin n → Finset (Fin N)} (hI : ∀ i f, f ∈ I i ↔ i ∈ F f)
    (S : Finset (Fin n)) : IsFace p S ↔ ∃ A : Finset (Fin N), S = univ.filter fun i => A ⊆ I i := by
  constructor
  · intro h
    by_cases hu : S = univ
    · exact ⟨∅, by rw [hu]; simp⟩
    obtain ⟨o, ho⟩ := E.shift
    obtain ⟨u, h1, h2⟩ := normal ho E.sum h hu
    have hle : ∀ i, u ⬝ᵥ P i ≤ 1 := fun i => by by_cases hi : i ∈ S; exacts [(h1 i hi).le, (h2 i hi).le]
    obtain ⟨w, w0, w1, w2⟩ := mem_hull (E.mem' hn H hle)
    refine ⟨univ.filter fun f => w f ≠ 0, ?_⟩
    ext i
    have e : u ⬝ᵥ P i = ∑ f, w f * (M f ⬝ᵥ P i) := by
      rw [dotProduct_comm, w2]; exact sum_congr rfl fun f _ => by rw [dotProduct_comm]
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hi f hf
      exact (hI i f).2 ((E.on_iff f i).1 (mean_eq w0 w1 (fun f => E.le f i) (by rw [← e, h1 i hi]) (mem_filter.1 hf).2))
    · intro hi
      by_contra hiS
      have := h2 i hiS
      rw [e, ← w1] at this
      refine this.ne (sum_congr rfl fun f _ => ?_)
      by_cases hf : w f = 0
      · rw [hf, zero_mul]
      · rw [E.on f i ((hI i f).1 (hi (mem_filter.2 ⟨mem_univ f, hf⟩))), mul_one]
  · rintro ⟨A, rfl⟩
    obtain ⟨o, ho⟩ := E.shift
    have e : ∀ f i, M f ⬝ᵥ P i = M f ⬝ᵥ p i - M f ⬝ᵥ o := fun f i => by rw [ho, dotProduct_sub]
    have hP : Planes p M (fun f => 1 + M f ⬝ᵥ o) I := by
      refine ⟨fun i f hf => ?_, fun i f hf => ?_⟩
      · have := E.on f i ((hI i f).1 hf); rw [e] at this; linarith
      · have := E.inside f i fun h => hf ((hI i f).2 h); rw [e] at this; linarith
    convert hP.isFace A

end Centred

/-- (1.2) and (1.3): the dual polyhedron `M`; `I i` are the sides at the corner `i` -/
theorem exists_dual (H : IsSimplePolyhedron p) (hn : 0 < n) : ∃ (N : ℕ) (M : Fin N → Fin 3 → ℝ) (I : Fin n → Finset (Fin N)),
    IsTriangulatedPolyhedron M ∧ (∀ i, (I i).card = 3) ∧ (∀ i, IsFace M (I i)) ∧ (∀ A, IsFace M A → A ≠ univ → ∃ i, A ⊆ I i) ∧
    ∀ S : Finset (Fin n), IsFace p S ↔ ∃ A : Finset (Fin N), S = univ.filter fun i => A ⊆ I i := by
  obtain ⟨P, N, F, M, E⟩ := exists_centred hn p
  let I : Fin n → Finset (Fin N) := fun i => univ.filter fun f => i ∈ F f
  have hI : ∀ i f, f ∈ I i ↔ i ∈ F f := fun i f => by simp [I]
  have hc : ∀ i, (I i).card = 3 := fun i => by
    rw [← H.three i, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ E.inj]
    congr 1; ext S
    simp only [Set.mem_image, mem_coe, hI, Set.mem_ofPred_eq, E.side]
    constructor
    · rintro ⟨f, h, rfl⟩; exact ⟨⟨f, rfl⟩, h⟩
    · rintro ⟨⟨f, rfl⟩, h⟩; exact ⟨f, h, rfl⟩
  have hside : ∀ f, IsSide p (F f) := fun f => (E.side _).2 ⟨f, rfl⟩
  have hcor : ∀ i : Fin n, ({i} : Finset (Fin n)) ≠ univ := fun i h => by
    obtain ⟨f, hf⟩ := card_pos.1 (by rw [hc i]; norm_num : 0 < (I i).card)
    refine (hside f).prop.2 (univ_subset_iff.1 ?_)
    rw [← h]; exact singleton_subset_iff.2 ((hI i f).1 hf)
  have hne : ∀ f, (F f).Nonempty := fun f => by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have := (hside f).le_of_ge ⟨H.corner ⟨0, hn⟩, hcor _⟩ (by rw [hcon]; exact empty_subset _)
    rw [hcon] at this
    exact notMem_empty _ (this (mem_singleton_self _))
  have hA : ∀ A, IsFace M A → A ≠ univ → ∃ i, A ⊆ I i := by
    rintro A ⟨u, c, h1, h2⟩ hA
    have hle : ∀ f, M f ⬝ᵥ u ≤ c := fun f => by
      rw [dotProduct_comm]; by_cases hf : f ∈ A; exacts [(h1 f hf).le, (h2 f hf).le]
    have hcpos : 0 < c := by
      by_contra hcon
      push Not at hcon
      have h0 := E.bounded hn H.solid (v := u) fun f => (hle f).trans hcon
      obtain ⟨j, hj⟩ : ∃ j, j ∉ A := by by_contra hcon; push Not at hcon; exact hA (eq_univ_iff_forall.2 hcon)
      have := h2 j hj; rw [h0, zero_dotProduct] at this; linarith
    obtain ⟨w, w0, w1, w2⟩ := mem_hull (E.mem hn H.solid (v := c⁻¹ • u) fun f => by
      rw [dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hcpos, mul_one]; exact hle f)
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra hcon; push Not at hcon; rw [sum_eq_zero fun i _ => hcon i] at w1; norm_num at w1
    refine ⟨i, fun f hf => (hI i f).2 ((E.on_iff f i).1 (mean_eq w0 w1 (fun i => E.le f i) ?_ hi))⟩
    rw [← w2, dotProduct_smul, smul_eq_mul, dotProduct_comm, h1 f hf, inv_mul_cancel₀ hcpos.ne']
  have hN : 0 < N := by
    obtain ⟨f, -⟩ := card_pos.1 (by rw [hc ⟨0, hn⟩]; norm_num : 0 < (I ⟨0, hn⟩).card)
    exact lt_of_le_of_lt (Nat.zero_le _) f.2
  refine ⟨N, M, I, ⟨?_, fun f => ?_, fun A h1 h2 => ?_⟩, hc, fun i => ?_, hA, E.face_iff hn H.solid hI⟩
  · refine solid_of_const ⟨0, hN⟩ fun u hu => ?_
    rcases le_or_gt (u ⬝ᵥ M ⟨0, hN⟩) 0 with h | h
    · exact E.bounded hn H.solid fun f => by rw [dotProduct_comm, hu]; exact h
    · refine neg_eq_zero.1 (E.bounded hn H.solid fun f => ?_)
      rw [dotProduct_neg, dotProduct_comm, hu]; linarith
  · have e : ∀ g, (∑ i ∈ F f, P i) ⬝ᵥ M g = ∑ i ∈ F f, M g ⬝ᵥ P i := fun g => by
      rw [sum_dotProduct]; exact sum_congr rfl fun i _ => dotProduct_comm _ _
    refine ⟨∑ i ∈ F f, P i, ∑ i ∈ F f, 1, fun g hg => ?_, fun g hg => ?_⟩
    · rw [mem_singleton] at hg; subst hg
      rw [e]; exact sum_congr rfl fun i hi => E.on _ i hi
    · rw [e]
      obtain ⟨i, hi, hi'⟩ : ∃ i ∈ F f, i ∉ F g := by
        by_contra hcon
        push Not at hcon
        refine hg (mem_singleton.2 (E.inj ?_))
        exact subset_antisymm ((hside f).le_of_ge (hside g).prop hcon) hcon
      exact sum_lt_sum (fun i _ => E.le g i) ⟨i, hi, E.inside g i hi'⟩
  · obtain ⟨i, hi⟩ := hA A h1 h2; rw [← hc i]; exact card_le_card hi
  · refine ⟨P i, 1, fun f hf => ?_, fun f hf => ?_⟩
    · rw [dotProduct_comm]; exact E.on f i ((hI i f).1 hf)
    · rw [dotProduct_comm]; exact E.inside f i fun h => hf ((hI i f).2 h)

end PolyhedraGrid
