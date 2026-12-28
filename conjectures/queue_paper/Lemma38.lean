import conjectures.queue_paper.Section3

/-! Samples and Lemma 3.8 (merging two samples), by Hoeffding's inequality. -/

namespace QueuePaper

open MeasureTheory ProbabilityTheory

/-- A sample: a list of `N` steps, in which repetitions are allowed. -/
abbrev Sample (D : ℕ) := Fin (N D) → ℕ

open Classical in
/-- The density of a set `H` of steps in a sample. -/
noncomputable def density {D : ℕ} (σ : Sample D) (H : Finset ℕ) : ℝ :=
  ((Finset.univ.filter fun i => σ i ∈ H).card : ℝ) / N D

/-- The indicator of `s ∈ H`. -/
noncomputable def ind (H : Finset ℕ) (s : ℕ) : ℝ := if s ∈ H then 1 else 0

theorem density_eq {D : ℕ} (σ : Sample D) (H : Finset ℕ) :
    density σ H = (∑ i, ind H (σ i)) / N D := by
  classical
  unfold density ind
  rw [Finset.sum_boole]

theorem N_pos {D : ℕ} (hD : 1 ≤ D) : 0 < N D := by unfold N; positivity

/-- The uniform distribution on two values. -/
noncomputable def coin : Measure Bool := uniformOn Set.univ

instance : IsProbabilityMeasure coin := by
  unfold coin
  exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

theorem integral_coin (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  rw [integral_fintype (Integrable.of_finite)]
  have h : ∀ b, coin.real {b} = 1 / 2 := by
    intro b
    unfold coin
    rw [measureReal_def, uniformOn_univ]
    simp
  rw [Fintype.sum_bool, h, h]
  simp only [smul_eq_mul]
  ring

/-- Hoeffding's inequality for the random merge of two samples. -/
theorem merge_tail {D : ℕ} (hD : 1 ≤ D) (σ₁ σ₂ : Sample D) (H : Finset ℕ) :
    (Measure.pi fun _ : Fin (N D) => coin).real
      {ω | (N D : ℝ) / D ≤ ∑ i, ((if ω i then ind H (σ₁ i) else ind H (σ₂ i)) * 2 -
        (ind H (σ₁ i) + ind H (σ₂ i)))} ≤ Real.exp (-(3 / 2 * D)) := by
  let X : Fin (N D) → Bool → ℝ := fun i b =>
    (if b then ind H (σ₁ i) else ind H (σ₂ i)) * 2 - (ind H (σ₁ i) + ind H (σ₂ i))
  have bound : ∀ i b, X i b ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i b
    simp only [X, ind]
    cases b <;> split_ifs <;> norm_num at *
  have mean : ∀ i, ∫ b, X i b ∂coin = 0 := by
    intro i
    rw [integral_coin]
    simp only [X, ite_true, Bool.false_eq_true, ite_false]
    ring
  have sub1 : ∀ i, HasSubgaussianMGF (X i) 1 coin := by
    intro i
    have := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := coin) (X := X i)
      (measurable_of_finite _).aemeasurable (.of_forall (bound i)) (mean i)
    convert this using 1
    have : ‖(1 : ℝ) - -1‖₊ = 2 := by
      rw [show (1 : ℝ) - -1 = 2 by norm_num]; exact NNReal.eq (by simp)
    rw [this]; norm_num
  have indep := iIndepFun_pi (μ := fun _ : Fin (N D) => coin) (X := X)
    fun i => (measurable_of_finite _).aemeasurable
  have sub2 : ∀ i ∈ (Finset.univ : Finset (Fin (N D))),
      HasSubgaussianMGF (fun ω : Fin (N D) → Bool => X i (ω i)) 1
        (Measure.pi fun _ : Fin (N D) => coin) := by
    intro i _
    refine HasSubgaussianMGF.of_map (X := X i) (Y := fun ω : Fin (N D) → Bool => ω i)
      (measurable_pi_apply i).aemeasurable ?_
    rw [(measurePreserving_eval (fun _ : Fin (N D) => coin) i).map_eq]
    exact sub1 i
  have hN : (0 : ℝ) < N D := by exact_mod_cast N_pos hD
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun indep sub2
    (ε := (N D : ℝ) / D) (by positivity)
  refine this.trans (le_of_eq ?_)
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    NNReal.coe_natCast]
  have e : (N D : ℝ) = 3 * D ^ 3 := by unfold N; push_cast; ring
  rw [e]
  field_simp

/-- `4^D < e^(3D/2)`. -/
theorem four_pow_lt {D : ℕ} (hD : 1 ≤ D) : (4 : ℝ) ^ D < Real.exp (3 / 2 * D) := by
  have e : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have e' : (4 : ℝ) < Real.exp (3 / 2) := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le ?_
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (3 / 2) = 1 + 1 + 1 by norm_num, Real.exp_add,
      Real.exp_add]
    nlinarith [mul_lt_mul'' e e (by norm_num) (by norm_num)]
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ e' (by norm_num) (by omega)

/-- **Lemma 3.8** for any family of at most `4^D` sets of steps. -/
theorem merge {D : ℕ} (hD : 1 ≤ D) (σ₁ σ₂ : Sample D) (F : Finset (Finset ℕ))
    (hF : F.card ≤ 4 ^ D) : ∃ σ : Sample D, (∀ i, σ i = σ₁ i ∨ σ i = σ₂ i) ∧
      ∀ H ∈ F, density σ H ≤ (density σ₁ H + density σ₂ H) / 2 + 1 / (2 * D) := by
  classical
  let μ := Measure.pi fun _ : Fin (N D) => coin
  let bad (H : Finset ℕ) : Set (Fin (N D) → Bool) :=
      {ω | (N D : ℝ) / D ≤ ∑ i, ((if ω i then ind H (σ₁ i) else ind H (σ₂ i)) * 2 -
        (ind H (σ₁ i) + ind H (σ₂ i)))}
  -- the union bound
  have small : μ.real (⋃ H ∈ F, bad H) < 1 := by
    calc μ.real (⋃ H ∈ F, bad H) ≤ ∑ H ∈ F, μ.real (bad H) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _H ∈ F, Real.exp (-(3 / 2 * D)) :=
          Finset.sum_le_sum fun H _ => merge_tail hD σ₁ σ₂ H
      _ = F.card * Real.exp (-(3 / 2 * D)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < 1 := by
          have h1 : (F.card : ℝ) < Real.exp (3 / 2 * D) :=
            lt_of_le_of_lt (by exact_mod_cast hF) (four_pow_lt hD)
          have h2 := Real.exp_pos (3 / 2 * (D : ℝ))
          rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one h2]
          exact h1
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ ⋃ H ∈ F, bad H := by
    by_contra! all
    rw [Set.eq_univ_of_forall all, probReal_univ] at small
    exact lt_irrefl _ small
  have hN : (0 : ℝ) < N D := by exact_mod_cast N_pos hD
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨fun i => if ω i then σ₁ i else σ₂ i, fun i => ?_, fun H hH => ?_⟩
  · by_cases h : ω i = true
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  · have h : ω ∉ bad H := fun h => hω (Set.mem_iUnion₂.mpr ⟨H, hH, h⟩)
    have h := (not_le.mp (show ¬ (N D : ℝ) / D ≤ _ from h)).le
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib] at h
    have e : ∀ i, ind H (if ω i then σ₁ i else σ₂ i) =
        if ω i then ind H (σ₁ i) else ind H (σ₂ i) := fun i => by split_ifs <;> rfl
    rw [density_eq, density_eq, density_eq]
    simp only [e]
    generalize (∑ i, if ω i = true then ind H (σ₁ i) else ind H (σ₂ i)) = a at h ⊢
    generalize (∑ i, ind H (σ₁ i)) = b at h ⊢
    generalize (∑ i, ind H (σ₂ i)) = c at h ⊢
    have : a ≤ (b + c) / 2 + N D / D / 2 := by linarith
    calc a / N D ≤ ((b + c) / 2 + N D / D / 2) / N D := by gcongr
      _ = _ := by field_simp

end QueuePaper
