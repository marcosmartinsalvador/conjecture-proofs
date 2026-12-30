import conjectures.leader_election_registers.SampOps

/-!
Events along a sequence of probability spaces. An event is positive if its probability stays above some
bound for most indices (along a fixed ultrafilter), and null otherwise.
-/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory Filter

/-- "For most `i`". -/
noncomputable def most : Ultrafilter ℕ := hyperfilter ℕ

variable {Ω : ℕ → Type} [∀ i, Countable (Ω i)] [∀ i, MeasurableSpace (Ω i)]
  [∀ i, DiscreteMeasurableSpace (Ω i)] (Pr : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (Pr i)]

def Pos (G : ∀ i, Ω i → Prop) : Prop := ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ᶠ i in (most : Filter ℕ), ε ≤ Pr i {ω | G i ω}

def Null (G : ∀ i, Ω i → Prop) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in (most : Filter ℕ), Pr i {ω | G i ω} < ε

variable {Pr}

omit [∀ i, Countable (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (Pr i)] in
theorem null_iff {G : ∀ i, Ω i → Prop} : Null Pr G ↔ ¬ Pos Pr G := by
  unfold Null Pos
  push Not
  exact Iff.rfl

omit [∀ i, Countable (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (Pr i)] in
theorem Pos.mono {G G' : ∀ i, Ω i → Prop} (h : Pos Pr G) (hs : ∀ i ω, G i ω → G' i ω) : Pos Pr G' := by
  obtain ⟨ε, h0, h⟩ := h
  exact ⟨ε, h0, h.mono fun i hi => hi.trans (measure_mono fun ω hω => hs i ω hω)⟩

omit [∀ i, Countable (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (Pr i)] in
theorem Null.mono {G G' : ∀ i, Ω i → Prop} (h : Null Pr G) (hs : ∀ i ω, G' i ω → G i ω) : Null Pr G' :=
  fun ε h0 => (h ε h0).mono fun i hi => (measure_mono fun ω hω => hs i ω hω).trans_lt hi

omit [∀ i, Countable (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (Pr i)] in
theorem Null.or {G G' : ∀ i, Ω i → Prop} (h : Null Pr G) (h' : Null Pr G') :
    Null Pr fun i ω => G i ω ∨ G' i ω := by
  intro ε h0
  have h2 : 0 < ε / 2 := ENNReal.half_pos h0.ne'
  filter_upwards [h _ h2, h' _ h2] with i a b
  calc Pr i {ω | G i ω ∨ G' i ω} ≤ Pr i {ω | G i ω} + Pr i {ω | G' i ω} :=
        measure_union_le {ω | G i ω} {ω | G' i ω}
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add a b
    _ = ε := ENNReal.add_halves ε

omit [∀ i, Countable (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (Pr i)] in
theorem Pos.or {G G1 G2 : ∀ i, Ω i → Prop} (h : Pos Pr G) (hs : ∀ i ω, G i ω → G1 i ω ∨ G2 i ω) :
    Pos Pr G1 ∨ Pos Pr G2 := by
  by_contra hc
  push Not at hc
  exact null_iff.1 ((null_iff.2 hc.1).or (null_iff.2 hc.2)) (h.mono hs)

omit [∀ i, Countable (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (Pr i)] in
/-- Remove a null event. -/
theorem Pos.sdiff {G N : ∀ i, Ω i → Prop} (h : Pos Pr G) (hN : Null Pr N) :
    Pos Pr fun i ω => G i ω ∧ ¬ N i ω := by
  rcases h.or (G1 := fun i ω => G i ω ∧ ¬ N i ω) (G2 := N) (fun i ω hG => by tauto) with h1 | h1
  · exact h1
  · exact absurd h1 (null_iff.1 hN)

omit [∀ i, Countable (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (Pr i)] in
/-- Remove finitely many null events. -/
theorem Null.exists_mem {X : Type} (l : List X) {N : X → ∀ i, Ω i → Prop} (h : ∀ x ∈ l, Null Pr (N x)) :
    Null Pr fun i ω => ∃ x ∈ l, N x i ω := by
  induction l with
  | nil => intro ε h0; simp [h0]
  | cons x l ih =>
    refine ((h x (by simp)).or (ih fun y hy => h y (by simp [hy]))).mono fun i ω => ?_
    simp

omit [∀ i, Countable (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (Pr i)] in
theorem Pos.nonempty {G : ∀ i, Ω i → Prop} (h : Pos Pr G) : ∃ i ω, G i ω := by
  obtain ⟨ε, h0, h⟩ := h
  obtain ⟨i, hi⟩ := h.exists
  by_contra hc
  push Not at hc
  have : {ω | G i ω} = ∅ := by ext ω; simp [hc i ω]
  rw [this, measure_empty] at hi
  exact absurd h0 (not_lt.2 hi)

/-- Two independent copies are both in a positive event with positive probability. -/
theorem Pos.prod {G G' : ∀ i, Ω i → Prop} (h : Pos Pr G) (h' : Pos Pr G') :
    Pos (fun i => (Pr i).prod (Pr i)) fun i (ω : Ω i × Ω i) => G i ω.1 ∧ G' i ω.2 := by
  obtain ⟨ε, h0, h⟩ := h
  obtain ⟨ε', h0', h'⟩ := h'
  refine ⟨ε * ε', ENNReal.mul_pos h0.ne' h0'.ne', ?_⟩
  filter_upwards [h, h'] with i a b
  have : {ω : Ω i × Ω i | G i ω.1 ∧ G' i ω.2} = {ω | G i ω} ×ˢ {ω | G' i ω} := rfl
  rw [this, Measure.prod_prod]
  exact mul_le_mul' a b

theorem Null.fst {G : ∀ i, Ω i → Prop} (h : Null Pr G) :
    Null (fun i => (Pr i).prod (Pr i)) fun i (ω : Ω i × Ω i) => G i ω.1 := by
  intro ε h0
  filter_upwards [h ε h0] with i a
  have : {ω : Ω i × Ω i | G i ω.1} = {ω | G i ω} ×ˢ Set.univ := by ext; simp
  rw [this, Measure.prod_prod, measure_univ, mul_one]
  exact a

theorem Null.snd {G : ∀ i, Ω i → Prop} (h : Null Pr G) :
    Null (fun i => (Pr i).prod (Pr i)) fun i (ω : Ω i × Ω i) => G i ω.2 := by
  intro ε h0
  filter_upwards [h ε h0] with i a
  have : {ω : Ω i × Ω i | G i ω.2} = Set.univ ×ˢ {ω | G i ω} := by ext; simp
  rw [this, Measure.prod_prod, measure_univ, one_mul]
  exact a

variable (Pr) in
/-- No single item is on the list with a probability that stays above a bound. -/
def Diff {X : ℕ → Type} (l : ∀ i, Ω i → List (X i)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in (most : Filter ℕ), ∀ m, Pr i {ω | m ∈ l i ω} < ε

theorem Diff.list {X : ℕ → Type} {l : ∀ i, Ω i → List (X i)} (h : Diff Pr l) (L : ℕ)
    {ε : ℝ≥0∞} (h0 : 0 < ε) : ∀ᶠ i in (most : Filter ℕ), ∀ q : List (X i), q.length ≤ L →
      Pr i {ω | ∃ m ∈ l i ω, m ∈ q} ≤ ε / 2 := by
  have hL0 : ((L : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  have h2 : 0 < ε / 2 / (L + 1) := ENNReal.div_pos (ENNReal.half_pos h0.ne').ne' hL0
  filter_upwards [h _ h2] with i a
  have key : ∀ (q : List (X i)), Pr i {ω | ∃ m ∈ l i ω, m ∈ q} ≤ q.length * (ε / 2 / (L + 1)) := by
    intro q
    induction q with
    | nil => simp
    | cons x q ih =>
      have : {ω | ∃ m ∈ l i ω, m ∈ x :: q} ⊆ {ω | x ∈ l i ω} ∪ {ω | ∃ m ∈ l i ω, m ∈ q} := by
        rintro ω ⟨m, hm, hm'⟩
        rcases List.mem_cons.1 hm' with e | e
        · subst e; exact Or.inl hm
        · exact Or.inr ⟨m, hm, e⟩
      refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact add_le_add ih (a x).le
  intro q hq
  refine (key q).trans ?_
  calc (q.length : ℝ≥0∞) * (ε / 2 / (L + 1)) ≤ (L + 1) * (ε / 2 / (L + 1)) := by
        gcongr
        exact le_trans (by exact_mod_cast hq) le_self_add
    _ = ε / 2 := ENNReal.mul_div_cancel (by simp) hL0

/-- Two copies collide with small probability. -/
theorem Diff.collide {X : ℕ → Type} {l l' : ∀ i, Ω i → List (X i)} (h : Diff Pr l) (L : ℕ)
    (hL : ∀ i ω, (l' i ω).length ≤ L) :
    Null (fun i => (Pr i).prod (Pr i)) fun i (ω : Ω i × Ω i) => ∃ m ∈ l i ω.2, m ∈ l' i ω.1 := by
  intro ε h0
  by_cases ht : ε = ⊤
  · subst ht
    exact Eventually.of_forall fun i => measure_lt_top _ _
  filter_upwards [h.list L h0] with i a
  rw [Measure.prod_apply (MeasurableSet.of_discrete)]
  calc ∫⁻ x, Pr i (Prod.mk x ⁻¹' {ω : Ω i × Ω i | ∃ m ∈ l i ω.2, m ∈ l' i ω.1}) ∂Pr i
      ≤ ∫⁻ _, ε / 2 ∂Pr i := lintegral_mono fun x => a (l' i x) (hL i x)
    _ = ε / 2 := by simp
    _ < ε := ENNReal.half_lt_self h0.ne' ht

/-- The same with the two copies in the other order. -/
theorem Diff.collide' {X : ℕ → Type} {l l' : ∀ i, Ω i → List (X i)} (h : Diff Pr l) (L : ℕ)
    (hL : ∀ i ω, (l' i ω).length ≤ L) :
    Null (fun i => (Pr i).prod (Pr i)) fun i (ω : Ω i × Ω i) => ∃ m ∈ l i ω.1, m ∈ l' i ω.2 := by
  intro ε h0
  by_cases ht : ε = ⊤
  · subst ht
    exact Eventually.of_forall fun i => measure_lt_top _ _
  filter_upwards [h.list L h0] with i a
  rw [Measure.prod_apply_symm (MeasurableSet.of_discrete)]
  calc ∫⁻ y, Pr i ((fun x => (x, y)) ⁻¹' {ω : Ω i × Ω i | ∃ m ∈ l i ω.1, m ∈ l' i ω.2}) ∂Pr i
      ≤ ∫⁻ _, ε / 2 ∂Pr i := lintegral_mono fun x => a (l' i x) (hL i x)
    _ = ε / 2 := by simp
    _ < ε := ENNReal.half_lt_self h0.ne' ht

/-- Two of finitely many copies collide with small probability. -/
theorem Diff.collide_pi {X : ℕ → Type} {l l' : ∀ i, Ω i → List (X i)} (h : Diff Pr l) (L : ℕ)
    (hL : ∀ i ω, (l' i ω).length ≤ L) {κ : Type} [Fintype κ] {q q' : κ} (hq : q ≠ q') :
    Null (fun i => Measure.pi fun _ : κ => Pr i) fun i (ω : κ → Ω i) =>
      ∃ m ∈ l i (ω q), m ∈ l' i (ω q') := by
  classical
  intro ε h0
  by_cases ht : ε = ⊤
  · subst ht
    exact Eventually.of_forall fun i => measure_lt_top _ _
  filter_upwards [h.list L h0] with i a
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete), lintegral_pi_coord (Pr i) q]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ε / 2) fun ω => ?_) ?_
  · refine le_trans (le_of_eq ?_) (a (l' i (ω q')) (hL i _))
    rw [← lintegral_indicator_one (MeasurableSet.of_discrete)]
    refine lintegral_congr fun w => ?_
    simp only [Set.indicator, Set.mem_setOf_eq, Function.update_self, Function.update_of_ne hq.symm,
      Pi.one_apply]
  · simpa using ENNReal.half_lt_self h0.ne' ht

theorem Null.eval {G : ∀ i, Ω i → Prop} (h : Null Pr G) {κ : Type} [Fintype κ] (q : κ) :
    Null (fun i => Measure.pi fun _ : κ => Pr i) fun i (ω : κ → Ω i) => G i (ω q) := by
  classical
  intro ε h0
  filter_upwards [h ε h0] with i a
  have := (measurePreserving_eval (fun _ : κ => Pr i) q).measure_preimage
    (s := {ω | G i ω}) (MeasurableSet.of_discrete.nullMeasurableSet)
  rw [← this] at a
  exact a

omit [∀ i, Countable (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (Pr i)] in
theorem Diff.or {X : ℕ → Type} {l l1 l2 : ∀ i, Ω i → List (X i)} (h1 : Diff Pr l1) (h2 : Diff Pr l2)
    (hs : ∀ i ω, ∀ m ∈ l i ω, m ∈ l1 i ω ∨ m ∈ l2 i ω) : Diff Pr l := by
  intro ε h0
  have h3 : 0 < ε / 2 := ENNReal.half_pos h0.ne'
  filter_upwards [h1 _ h3, h2 _ h3] with i a b m
  calc Pr i {ω | m ∈ l i ω} ≤ Pr i ({ω | m ∈ l1 i ω} ∪ {ω | m ∈ l2 i ω}) :=
        measure_mono fun ω hω => hs i ω m hω
    _ ≤ Pr i {ω | m ∈ l1 i ω} + Pr i {ω | m ∈ l2 i ω} := measure_union_le _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (a m) (b m)
    _ = ε := ENNReal.add_halves ε

omit [∀ i, Countable (Ω i)] [∀ i, DiscreteMeasurableSpace (Ω i)] [∀ i, IsProbabilityMeasure (Pr i)] in
theorem Diff.null {X : ℕ → Type} {l : ∀ i, Ω i → List (X i)} (h : Diff Pr l) (m : ∀ i, X i) :
    Null Pr fun i ω => m i ∈ l i ω := fun ε h0 => (h ε h0).mono fun i hi => hi (m i)

/-- A random register `f` on a positive event `G` is either one fixed register on a positive event, or
it lies in a set `T` in which every register is rare, on a positive event. -/
theorem heavy_or_light {R : ℕ → Type} {G : ∀ i, Ω i → Prop} (hG : Pos Pr G)
    (f : ∀ i, Ω i → Option (R i)) (hf : ∀ i ω, G i ω → f i ω ≠ none) :
    (∃ ρ : ∀ i, Option (R i), Pos Pr fun i ω => G i ω ∧ f i ω = ρ i) ∨
    (∃ T : ∀ i, Set (R i), Pos Pr (fun i ω => G i ω ∧ ∀ r, f i ω = some r → r ∈ T i) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in (most : Filter ℕ), ∀ r ∈ T i, Pr i {ω | f i ω = some r} < ε) := by
  classical
  let m : ℕ → ℝ≥0∞ := fun i => ⨆ r : R i, Pr i {ω | G i ω ∧ f i ω = some r}
  by_cases hm : ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ᶠ i in (most : Filter ℕ), ε ≤ m i
  · left
    obtain ⟨ε, h0, h⟩ := hm
    have h0' : 0 < min ε 1 := lt_min h0 one_pos
    have hlt : min ε 1 / 2 < min ε 1 := ENNReal.half_lt_self h0'.ne' (by simp)
    have ex : ∀ i, ∃ r : Option (R i), ε ≤ m i →
        min ε 1 / 2 ≤ Pr i {ω | G i ω ∧ f i ω = r} := by
      intro i
      by_cases hi : ε ≤ m i
      · obtain ⟨r, hr⟩ := lt_iSup_iff.1 (lt_of_lt_of_le hlt ((min_le_left _ _).trans hi))
        exact ⟨some r, fun _ => hr.le⟩
      · exact ⟨none, fun h => absurd h hi⟩
    choose r hr using ex
    exact ⟨r, min ε 1 / 2, ENNReal.half_pos h0'.ne', h.mono fun i hi => hr i hi⟩
  · right
    push Not at hm
    have m1 : ∀ i, m i ≤ 1 := fun i => iSup_le fun r => prob_le_one
    let δ : ℕ → ℝ≥0∞ := fun i => m i ^ (1 / 2 : ℝ) + ((i : ℝ≥0∞) + 1)⁻¹
    have δ0 : ∀ i, δ i ≠ 0 := fun i => by simp [δ]
    have δt : ∀ i, δ i ≠ ⊤ := fun i => by
      have : m i ^ (1 / 2 : ℝ) ≠ ⊤ :=
        ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top ENNReal.one_ne_top (m1 i))
      have h2 : m i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (m1 i)
      simp [δ, h2]
    have mδ : ∀ i, m i ≤ δ i * δ i := fun i => by
      have : m i = m i ^ (1 / 2 : ℝ) * m i ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
      calc m i = m i ^ (1 / 2 : ℝ) * m i ^ (1 / 2 : ℝ) := this
        _ ≤ δ i * δ i := mul_le_mul' le_self_add le_self_add
    have δs : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ i in (most : Filter ℕ), δ i < ε := by
      intro ε h0
      have h2 : 0 < ε / 2 := ENNReal.half_pos h0.ne'
      have h3 : (0 : ℝ≥0∞) < (ε / 2) ^ (2 : ℝ) := ENNReal.rpow_pos_of_nonneg h2 (by norm_num)
      have h4 : ∀ᶠ i : ℕ in (most : Filter ℕ), ((i : ℝ≥0∞) + 1)⁻¹ < ε / 2 := by
        have : Tendsto (fun i : ℕ => ((i : ℝ≥0∞) + 1)⁻¹) atTop (nhds 0) := by
          have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
          simpa [Function.comp_def] using this
        have h5 := this.eventually (gt_mem_nhds h2)
        rw [← Nat.cofinite_eq_atTop] at h5
        exact h5.filter_mono hyperfilter_le_cofinite
      filter_upwards [hm _ h3, h4] with i a b
      have : m i ^ (1 / 2 : ℝ) < ε / 2 := by
        have := ENNReal.rpow_lt_rpow a (show (0 : ℝ) < 1 / 2 by norm_num)
        rw [← ENNReal.rpow_mul] at this
        norm_num at this
        simpa using this
      calc δ i < ε / 2 + ε / 2 := ENNReal.add_lt_add this b
        _ = ε := ENNReal.add_halves ε
    let T : ∀ i, Set (R i) := fun i => {r | Pr i {ω | f i ω = some r} ≤ δ i}
    refine ⟨T, ?_, fun ε h0 => (δs ε h0).mono fun i hi r hr => lt_of_le_of_lt hr hi⟩
    have bad : Null Pr fun i ω => G i ω ∧ δ i ≤ Pr i {ω' | f i ω' = f i ω} := by
      intro ε h0
      filter_upwards [δs ε h0] with i hi
      refine lt_of_le_of_lt ?_ hi
      let g : Ω i → ℝ≥0∞ := fun ω => if G i ω then Pr i {ω' | f i ω' = f i ω} else 0
      have hg : ∫⁻ ω, g ω ∂Pr i ≤ m i := by
        let Z : Set (Ω i × Ω i) := {z | G i z.1 ∧ f i z.2 = f i z.1}
        have hZ : MeasurableSet Z := MeasurableSet.of_discrete
        have e1 : ∫⁻ ω, g ω ∂Pr i = ((Pr i).prod (Pr i)) Z := by
          rw [Measure.prod_apply hZ]
          refine lintegral_congr fun ω => ?_
          by_cases h : G i ω <;> simp [g, Z, h, Set.preimage]
        rw [e1, Measure.prod_apply_symm hZ]
        calc ∫⁻ y, Pr i ((fun x => (x, y)) ⁻¹' Z) ∂Pr i ≤ ∫⁻ _, m i ∂Pr i := by
              refine lintegral_mono fun y => ?_
              rcases h : f i y with _ | r
              · have : (fun x => (x, y)) ⁻¹' Z = ∅ := by
                  ext x
                  simp only [Z, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
                  rintro ⟨hx, e⟩
                  exact hf i x hx (e.symm.trans h)
                rw [this]; simp
              · have : (fun x => (x, y)) ⁻¹' Z = {ω | G i ω ∧ f i ω = some r} := by
                  ext x
                  simp only [Z, Set.mem_preimage, Set.mem_setOf_eq, h]
                  constructor <;> rintro ⟨hx, e⟩ <;> exact ⟨hx, e.symm⟩
                rw [this]
                exact le_iSup (fun r : R i => Pr i {ω | G i ω ∧ f i ω = some r}) r
          _ = m i := by simp
      have mk := mul_meas_ge_le_lintegral (μ := Pr i) (f := g) Measurable.of_discrete (δ i)
      have sub : {ω | G i ω ∧ δ i ≤ Pr i {ω' | f i ω' = f i ω}} ⊆ {ω | δ i ≤ g ω} := by
        rintro ω ⟨h1, h2⟩
        simpa [g, h1] using h2
      have h5 : δ i * Pr i {ω | δ i ≤ g ω} ≤ δ i * δ i := mk.trans (hg.trans (mδ i))
      exact (measure_mono sub).trans ((ENNReal.mul_le_mul_iff_right (δ0 i) (δt i)).1 h5)
    refine (hG.sdiff bad).mono fun i ω h => ⟨h.1, fun r hr => ?_⟩
    have := h.2
    simp only [h.1, true_and, not_le, hr] at this
    exact this.le

end LeaderElection
