import conjectures.leader_election_registers.Family
import conjectures.leader_election_registers.Statement

/-! The claim: with enough processes the expected max-step complexity passes every bound. -/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory Filter

/-- If no adversary reaches `b`, then nobody is likely to take `2 b` steps. -/
theorem val_le_half {P R V C : Type} {A : Algorithm P R V C} {μ : PMF C} {b : ℕ} (hb : 0 < b)
    (h : ∀ D : Adversary P C, expMaxSteps A μ D A.start < b) : Val A μ (2 * b) A.start ≤ 1 / 2 := by
  refine iSup_le fun D => ?_
  have h1 := (mul_pOld_le A μ (2 * b) D A.start).trans (h D).le
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb.ne'
  have hbt : (b : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top b
  have h2 : (b : ℝ≥0∞) * (2 * pOld A μ (2 * b) D A.start) ≤ b * 1 := by
    rw [mul_one, ← mul_assoc, mul_comm (b : ℝ≥0∞) 2]
    exact_mod_cast h1
  have h3 := (ENNReal.mul_le_mul_iff_right hb0 hbt).1 h2
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)), mul_comm]
  exact h3

/-- A coin on a tape is a possible coin. -/
theorem Samp.coin_support {P C : Type} [Countable C] {μ : PMF C} {a : ℕ} {I : Type}
    (W : Samp P C μ a I) (x : I) : W.Pr {ω | ¬ ∀ s, W.coin ω x s ∈ μ.support} = 0 := by
  classical
  have : {ω | ¬ ∀ s, W.coin ω x s ∈ μ.support} = ⋃ s, {ω | W.coin ω x s ∉ μ.support} := by
    ext ω; simp
  rw [this, measure_iUnion_null_iff]
  intro s
  rw [← lintegral_indicator_one (MeasurableSet.of_discrete), W.rs x s, ENNReal.tsum_eq_zero]
  intro c
  by_cases hc : c ∈ μ.support
  · have : ∀ ω, Set.indicator {ω | W.coin ω x s ∉ μ.support} (1 : W.Ω → ℝ≥0∞) (W.set x s c ω) = 0 := by
      intro ω
      refine Set.indicator_of_notMem ?_ _
      simpa [W.coin_same] using hc
    rw [lintegral_congr this, lintegral_zero, mul_zero]
  · rw [PMF.mem_support_iff, not_not] at hc
    rw [hc, zero_mul]

/-- The uniform law on `N` names. -/
noncomputable def unif (N : ℕ) : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • Measure.count

theorem unif_prob {N : ℕ} (hN : 0 < N) : IsProbabilityMeasure (unif N) := by
  refine ⟨?_⟩
  unfold unif
  rw [Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N)

theorem unif_singleton (N : ℕ) (p : Fin N) : unif N {p} = (N : ℝ≥0∞)⁻¹ := by
  unfold unif
  rw [Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

end LeaderElection

open LeaderElection ENNReal in
theorem result : Claim := by
  classical
  intro b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact ⟨0, fun N _ R V C _ μ A _ => ⟨.stop, by simp⟩⟩
  by_contra hcon
  push Not at hcon
  choose N hN R V C hC μ A hLE hA using fun i : ℕ => hcon (i + 1)
  let E : ℕ → Inst := fun i => ⟨Fin (N i), R i, V i, C i, μ i, A i⟩
  haveI : ∀ i, MeasureTheory.IsProbabilityMeasure (unif (N i)) := fun i =>
    unif_prob (lt_of_lt_of_le (Nat.succ_pos i) (hN i))
  let W : Tapes E (2 * b) Unit := fun i => Samp.base (P := Fin (N i)) (unif (N i)) (μ i) (2 * b)
  refine no_family (E := E) W (by omega) ?_ (fun i => (W i).coin_support ()) hLE
    fun i => val_le_half hb (hA i)
  intro ε h0
  have h1 : ∀ i (p : Fin (N i)), (W i).Pr {ω | (W i).nm ω () = p} = ((N i : ℕ) : ℝ≥0∞)⁻¹ := by
    intro i p
    letI : MeasurableSpace (C i) := ⊤
    haveI : DiscreteMeasurableSpace (C i) := ⟨fun _ => trivial⟩
    have e : {ω : Fin (N i) × (Fin (2 * b) → C i) | ω.1 = p} = {p} ×ˢ Set.univ := by ext; simp
    change ((unif (N i)).prod (MeasureTheory.Measure.pi fun _ => (μ i).toMeasure))
      {ω : Fin (N i) × (Fin (2 * b) → C i) | ω.1 = p} = _
    rw [e, MeasureTheory.Measure.prod_prod, unif_singleton, MeasureTheory.measure_univ, mul_one]
  have h2 : ∀ᶠ i : ℕ in Filter.atTop, ((i : ℝ≥0∞))⁻¹ < ε :=
    ENNReal.tendsto_inv_nat_nhds_zero.eventually (gt_mem_nhds h0)
  rw [← Nat.cofinite_eq_atTop] at h2
  filter_upwards [h2.filter_mono Filter.hyperfilter_le_cofinite] with i hi p
  rw [h1 i p]
  refine lt_of_le_of_lt (ENNReal.inv_le_inv.2 ?_) hi
  exact_mod_cast (Nat.le_succ i).trans (hN i)
