import conjectures.simple_symmetric_venn.Statement

/-! Curves `r = f (angle)`: simple closed, and what is inside and outside. -/

open Set Bornology Complex

namespace SymmVenn

/-- The unit vector at time `t`, one turn taking the time `T`. -/
noncomputable def e (T t : ℝ) : ℂ := Complex.exp ((2 * Real.pi * t / T : ℝ) * Complex.I)

variable {T : ℝ}

lemma norm_e (t : ℝ) : ‖e T t‖ = 1 := by
  unfold e; exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_e : Continuous (e T) := by
  unfold e; fun_prop

lemma e_add_int (hT : T ≠ 0) (t : ℝ) (k : ℤ) : e T (t + k * T) = e T t := by
  unfold e
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  push_cast
  have : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  field_simp

lemma e_add (s t : ℝ) : e T (s + t) = e T s * e T t := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_eq (hT : T ≠ 0) {s t : ℝ} (h : e T s = e T t) : ∃ k : ℤ, s = t + k * T := by
  unfold e at h
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have h2 : (2 * Real.pi * s / T : ℝ) = 2 * Real.pi * t / T + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have hpi := Real.pi_pos.ne'
  field_simp at h2
  linarith

lemma exists_polar (hT : T ≠ 0) (z : ℂ) : ∃ s t : ℝ, 0 ≤ s ∧ z = s * e T t := by
  refine ⟨‖z‖, T * z.arg / (2 * Real.pi), norm_nonneg _, ?_⟩
  unfold e
  have hpi := Real.pi_pos.ne'
  have : 2 * Real.pi * (T * z.arg / (2 * Real.pi)) / T = z.arg := by field_simp
  rw [this]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- Moving the time into one turn. -/
lemma exists_mem_Icc (hT : 0 < T) (t : ℝ) : ∃ t' ∈ Icc 0 T, ∃ k : ℤ, t' = t + k * T := by
  refine ⟨toIcoMod hT 0 t, ?_, -toIcoDiv hT 0 t, ?_⟩
  · have := toIcoMod_mem_Ico hT 0 t
    exact ⟨this.1, by linarith [this.2]⟩
  · have := toIcoMod_add_toIcoDiv_zsmul hT 0 t
    simp only [zsmul_eq_mul] at this
    push_cast
    linarith

lemma norm_smul_e {s t : ℝ} (hs : 0 ≤ s) : ‖(s : ℂ) * e T t‖ = s := by
  rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg hs]

lemma polar_inj (hT : T ≠ 0) {s s' t t' : ℝ} (hs : 0 ≤ s) (hs' : 0 < s')
    (h : (s : ℂ) * e T t = s' * e T t') : s = s' ∧ ∃ k : ℤ, t = t' + k * T := by
  have h1 : s = s' := by
    have := congrArg norm h
    rwa [norm_smul_e hs, norm_smul_e hs'.le] at this
  subst h1
  refine ⟨rfl, e_eq hT (mul_left_cancel₀ ?_ h)⟩
  exact_mod_cast hs'.ne'

/-- The curve `r = f t`. -/
noncomputable def star (T : ℝ) (f : ℝ → ℝ) : Set ℂ := range fun t => (f t : ℂ) * e T t

/-- What a function has to satisfy to give a curve around the origin. -/
structure Good (T : ℝ) (f : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < f t
  cont : Continuous f
  per : Function.Periodic f T

variable {f : ℝ → ℝ}

lemma Good.per_int (hf : Good T f) (t : ℝ) (k : ℤ) : f (t + k * T) = f t := by
  have := hf.per.int_mul k t
  simpa using this

lemma mem_star (hT : T ≠ 0) (hf : Good T f) {s t : ℝ} (hs : 0 ≤ s) :
    (s : ℂ) * e T t ∈ star T f ↔ s = f t := by
  constructor
  · rintro ⟨t', h⟩
    obtain ⟨h1, k, hk⟩ := polar_inj hT hs (hf.pos t') h.symm
    rw [h1, hk, hf.per_int]
  · rintro rfl
    exact ⟨t, rfl⟩

lemma star_isSimpleClosedCurve (hT : 0 < T) (hf : Good T f) : IsSimpleClosedCurve (star T f) := by
  have : Fact (0 < T) := ⟨hT⟩
  have hg : Function.Periodic (fun t => (f t : ℂ) * e T t) T := by
    intro t
    have h1 := e_add_int hT.ne' t 1
    simp only [Int.cast_one, one_mul] at h1
    simp only [hf.per t, h1]
  have hgc : Continuous (hg.lift : AddCircle T → ℂ) := by
    refine continuous_coinduced_dom.2 ?_
    have : Continuous fun t => (f t : ℂ) * e T t :=
      (Complex.continuous_ofReal.comp hf.cont).mul continuous_e
    exact this
  refine ⟨hg.lift ∘ (AddCircle.homeomorphCircle hT.ne').symm, hgc.comp (Homeomorph.continuous _), ?_, ?_⟩
  · refine Function.Injective.comp ?_ (Homeomorph.injective _)
    intro x y
    induction x using QuotientAddGroup.induction_on with | _ x
    induction y using QuotientAddGroup.induction_on with | _ y
    intro h
    have h' : (f x : ℂ) * e T x = f y * e T y := h
    obtain ⟨-, k, hk⟩ := polar_inj hT.ne' (hf.pos x).le (hf.pos y) h'
    subst hk
    refine (QuotientAddGroup.eq).2 ?_
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-k, by simp⟩
  · rw [(Homeomorph.surjective _).range_comp]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      induction x using QuotientAddGroup.induction_on with | _ x
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(x : AddCircle T), rfl⟩

lemma exists_bound (hT : 0 < T) (hf : Good T f) : ∃ M, ∀ t, f t < M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).bddAbove_image hf.cont.continuousOn
  refine ⟨M + 1, fun t => ?_⟩
  obtain ⟨t', ht', k, hk⟩ := exists_mem_Icc hT t
  have := hM ⟨t', ht', rfl⟩
  rw [hk, hf.per_int] at this
  linarith

/-- The points closer to the origin than the curve. -/
def inn (T : ℝ) (f : ℝ → ℝ) : Set ℂ := {z | ∃ s t : ℝ, 0 ≤ s ∧ s < f t ∧ z = s * e T t}
/-- The points farther from the origin than the curve. -/
def out (T : ℝ) (f : ℝ → ℝ) : Set ℂ := {z | ∃ s t : ℝ, f t < s ∧ z = s * e T t}

lemma mem_inn (hT : T ≠ 0) (hf : Good T f) {s t : ℝ} (hs : 0 ≤ s) :
    (s : ℂ) * e T t ∈ inn T f ↔ s < f t := by
  constructor
  · rintro ⟨s', t', hs', h1, h2⟩
    rcases hs'.eq_or_lt with rfl | hs''
    · have := congrArg norm h2
      rw [norm_smul_e hs, norm_smul_e le_rfl] at this
      rw [this]; exact hf.pos t
    · obtain ⟨h3, k, hk⟩ := polar_inj hT hs hs'' h2
      rw [h3, hk, hf.per_int]; exact h1
  · intro h
    exact ⟨s, t, hs, h, rfl⟩

lemma mem_out (hT : T ≠ 0) (hf : Good T f) {s t : ℝ} (hs : 0 ≤ s) :
    (s : ℂ) * e T t ∈ out T f ↔ f t < s := by
  constructor
  · rintro ⟨s', t', h1, h2⟩
    obtain ⟨h3, k, hk⟩ := polar_inj hT hs ((hf.pos t').trans h1) h2
    rw [h3, hk, hf.per_int]; exact h1
  · intro h
    exact ⟨s, t, h, rfl⟩

lemma compl_star (hT : T ≠ 0) (hf : Good T f) : (star T f)ᶜ = inn T f ∪ out T f := by
  ext z
  obtain ⟨s, t, hs, rfl⟩ := exists_polar hT z
  rw [mem_compl_iff, mem_star hT hf hs, mem_union, mem_inn hT hf hs, mem_out hT hf hs]
  exact ne_iff_lt_or_gt

lemma disjoint_inn_out (hT : T ≠ 0) (hf : Good T f) : Disjoint (inn T f) (out T f) := by
  rw [Set.disjoint_left]
  intro z
  obtain ⟨s, t, hs, rfl⟩ := exists_polar hT z
  rw [mem_inn hT hf hs, mem_out hT hf hs]
  intro h1 h2; linarith

lemma isCompact_band (hT : 0 < T) (a : ℝ) (g : ℝ → ℝ → Prop)
    (hg : IsClosed {p : ℝ × ℝ | g p.1 p.2}) (hp : ∀ s t (k : ℤ), g s t → g s (t + k * T)) :
    IsCompact {z : ℂ | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ a ∧ g s t ∧ z = s * e T t} := by
  have h1 : IsCompact ((Icc 0 a ×ˢ Icc 0 T) ∩ {p : ℝ × ℝ | g p.1 p.2}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right hg
  have h2 : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * e T p.2 :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (continuous_e.comp continuous_snd)
  convert h1.image h2 using 1
  ext z
  constructor
  · rintro ⟨s, t, h0, ha, h, rfl⟩
    obtain ⟨t', ht', k, rfl⟩ := exists_mem_Icc hT t
    exact ⟨(s, t + k * T), ⟨⟨⟨h0, ha⟩, ht'⟩, hp _ _ _ h⟩, by simp only [e_add_int hT.ne']⟩
  · rintro ⟨⟨s, t⟩, ⟨⟨⟨h0, ha⟩, -⟩, h⟩, rfl⟩
    exact ⟨s, t, h0, ha, h, rfl⟩

lemma isOpen_out (hT : 0 < T) (hf : Good T f) : IsOpen (out T f) := by
  obtain ⟨M, hM⟩ := exists_bound hT hf
  have h := isCompact_band hT M (fun s t => s ≤ f t)
    (isClosed_le continuous_fst (hf.cont.comp continuous_snd))
    (fun s t k h => by rwa [hf.per_int])
  convert h.isClosed.isOpen_compl using 1
  ext z
  obtain ⟨s, t, hs, rfl⟩ := exists_polar hT.ne' z
  rw [mem_out hT.ne' hf hs, mem_compl_iff]
  constructor
  · rintro h1 ⟨s', t', h0, -, h2, h3⟩
    have : (s : ℂ) * e T t ∈ out T f := (mem_out hT.ne' hf hs).2 h1
    rw [h3, mem_out hT.ne' hf h0] at this
    linarith
  · intro h1
    by_contra h2
    push Not at h2
    exact h1 ⟨s, t, hs, h2.trans (hM t).le, h2, rfl⟩

lemma isOpen_inn (hT : 0 < T) (hf : Good T f) : IsOpen (inn T f) := by
  obtain ⟨M, hM⟩ := exists_bound hT hf
  have h := isCompact_band hT M (fun s t => f t ≤ s)
    (isClosed_le (hf.cont.comp continuous_snd) continuous_fst)
    (fun s t k h => by rwa [hf.per_int])
  convert (Metric.isOpen_ball (x := (0:ℂ)) (ε := M)).inter h.isClosed.isOpen_compl using 1
  ext z
  obtain ⟨s, t, hs, rfl⟩ := exists_polar hT.ne' z
  rw [mem_inn hT.ne' hf hs, mem_inter_iff, mem_compl_iff, mem_ball_zero_iff, norm_smul_e hs]
  constructor
  · intro h1
    refine ⟨h1.trans (hM t), ?_⟩
    rintro ⟨s', t', h0, -, h2, h3⟩
    have : (s : ℂ) * e T t ∈ inn T f := (mem_inn hT.ne' hf hs).2 h1
    rw [h3, mem_inn hT.ne' hf h0] at this
    linarith
  · rintro ⟨h1, h2⟩
    by_contra h3
    push Not at h3
    exact h2 ⟨s, t, hs, h1.le, h3, rfl⟩

lemma isPreconnected_inn (hf : Good T f) : IsPreconnected (inn T f) := by
  have h2 : Continuous fun p : ℝ × ℝ => ((p.1 * f p.2 : ℝ) : ℂ) * e T p.2 :=
    (Complex.continuous_ofReal.comp (continuous_fst.mul (hf.cont.comp continuous_snd))).mul
      (continuous_e.comp continuous_snd)
  convert ((isPreconnected_Ico (a := (0:ℝ)) (b := 1)).prod (isPreconnected_univ (α := ℝ))).image _
    h2.continuousOn using 1
  ext z
  constructor
  · rintro ⟨s, t, h0, h, rfl⟩
    have := hf.pos t
    refine ⟨(s / f t, t), ⟨⟨by positivity, (div_lt_one this).2 h⟩, trivial⟩, ?_⟩
    simp only [div_mul_cancel₀ _ this.ne']
  · rintro ⟨⟨s, t⟩, ⟨⟨h0, h1⟩, -⟩, rfl⟩
    have := hf.pos t
    exact ⟨s * f t, t, mul_nonneg h0 this.le, by nlinarith, rfl⟩

lemma isPreconnected_out (hf : Good T f) : IsPreconnected (out T f) := by
  have h2 : Continuous fun p : ℝ × ℝ => ((p.1 + f p.2 : ℝ) : ℂ) * e T p.2 :=
    (Complex.continuous_ofReal.comp (continuous_fst.add (hf.cont.comp continuous_snd))).mul
      (continuous_e.comp continuous_snd)
  convert ((isPreconnected_Ioi (a := (0:ℝ))).prod (isPreconnected_univ (α := ℝ))).image _
    h2.continuousOn using 1
  ext z
  constructor
  · rintro ⟨s, t, h, rfl⟩
    exact ⟨(s - f t, t), ⟨by simpa using h, trivial⟩, by simp⟩
  · rintro ⟨⟨s, t⟩, ⟨h0, -⟩, rfl⟩
    exact ⟨s + f t, t, by simpa using h0, rfl⟩

lemma component_inn (hT : 0 < T) (hf : Good T f) {z : ℂ} (hz : z ∈ inn T f) :
    connectedComponentIn (star T f)ᶜ z = inn T f := by
  have hc := compl_star hT.ne' hf
  apply Subset.antisymm
  · refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_inn hT hf)
      (isOpen_out hT hf) (disjoint_inn_out hT.ne' hf) ?_ ⟨z, ?_, hz⟩
    · rw [← hc]; exact connectedComponentIn_subset _ _
    · exact mem_connectedComponentIn (by rw [hc]; exact Or.inl hz)
  · exact (isPreconnected_inn hf).subset_connectedComponentIn hz (by rw [hc]; exact subset_union_left)

lemma component_out (hT : 0 < T) (hf : Good T f) {z : ℂ} (hz : z ∈ out T f) :
    connectedComponentIn (star T f)ᶜ z = out T f := by
  have hc := compl_star hT.ne' hf
  apply Subset.antisymm
  · refine isPreconnected_connectedComponentIn.subset_right_of_subset_union (isOpen_inn hT hf)
      (isOpen_out hT hf) (disjoint_inn_out hT.ne' hf) ?_ ⟨z, ?_, hz⟩
    · rw [← hc]; exact connectedComponentIn_subset _ _
    · exact mem_connectedComponentIn (by rw [hc]; exact Or.inr hz)
  · exact (isPreconnected_out hf).subset_connectedComponentIn hz (by rw [hc]; exact subset_union_right)

lemma isBounded_inn (hT : 0 < T) (hf : Good T f) : IsBounded (inn T f) := by
  obtain ⟨M, hM⟩ := exists_bound hT hf
  refine (Metric.isBounded_ball (x := (0:ℂ)) (r := M)).subset ?_
  rintro z ⟨s, t, hs, h, rfl⟩
  rw [mem_ball_zero_iff, norm_smul_e hs]
  exact h.trans (hM t)

lemma not_isBounded_out (hf : Good T f) : ¬ IsBounded (out T f) := by
  intro h
  obtain ⟨M, hM⟩ := h.exists_norm_le
  have h0 : 0 < f 0 + |M| + 1 := by have := hf.pos 0; positivity
  have := hM ((f 0 + |M| + 1 : ℝ) * e T 0) ⟨_, 0, by linarith [abs_nonneg M], rfl⟩
  rw [norm_smul_e h0.le] at this
  linarith [hf.pos 0, le_abs_self M]

lemma inside_star (hT : 0 < T) (hf : Good T f) : inside (star T f) = inn T f := by
  have hc := compl_star hT.ne' hf
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have : z ∈ inn T f ∪ out T f := by rw [← hc]; exact h1
    rcases this with h | h
    · exact h
    · rw [component_out hT hf h] at h2; exact absurd h2 (not_isBounded_out hf)
  · intro h
    refine ⟨?_, by rw [component_inn hT hf h]; exact isBounded_inn hT hf⟩
    have : z ∈ (star T f)ᶜ := by rw [hc]; exact Or.inl h
    exact this

lemma outside_star (hT : 0 < T) (hf : Good T f) : outside (star T f) = out T f := by
  have hc := compl_star hT.ne' hf
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    have : z ∈ inn T f ∪ out T f := by rw [← hc]; exact h1
    rcases this with h | h
    · rw [component_inn hT hf h] at h2; exact absurd (isBounded_inn hT hf) h2
    · exact h
  · intro h
    refine ⟨?_, by rw [component_out hT hf h]; exact not_isBounded_out hf⟩
    have : z ∈ (star T f)ᶜ := by rw [hc]; exact Or.inr h
    exact this

end SymmVenn
