import conjectures.leader_election_registers.World2
import conjectures.leader_election_registers.Prob

/-!
A sequence of supposed algorithms, for more and more processes, in which nobody gets old. Along such a
sequence, a member of a group has `a` steps only on a null event.
-/

namespace LeaderElection
open scoped ENNReal
open MeasureTheory Filter

structure Inst where
  P : Type
  R : Type
  V : Type
  C : Type
  [cC : Countable C]
  μ : PMF C
  A : Algorithm P R V C

attribute [instance] Inst.cC

/-- A tape space for each index. -/
abbrev Tapes (E : ℕ → Inst) (a : ℕ) (I : Type) := ∀ i, Samp (E i).P (E i).C (E i).μ a I

/-- The state of one copy, for each index. -/
abbrev States {E : ℕ → Inst} {a : ℕ} {I : Type} (W : Tapes E a I) :=
  ∀ i, (W i).Ω → LS I (E i).P (E i).R (E i).V (E i).C

variable {E : ℕ → Inst} {a : ℕ} {I : Type}

/-- Everything that is kept about a group. -/
structure Fine (W : Tapes E a I) (S : ∀ i, Set (E i).R) (gd : ∀ i, (W i).Ω → Prop)
    (st : States W) : Prop where
  loc : ∀ i, (W i).Loc (st i)
  inv : ∀ i ω, LInv (S i) ((W i).nm ω) (st i ω)
  gdok : ∀ i, (W i).GdOK (gd i)
  world : ∀ i, (W i).WorldAll (E i).A (gd i) (S i) (st i)
  gdnull : Null (fun i => (W i).Pr) fun i ω => ¬ gd i ω
  diff : Diff (fun i => (W i).Pr) fun i ω => (st i ω).lw
  bdd : ∃ L : ℕ, ∀ i ω, (st i ω).acc.length ≤ L

theorem Fine.not_old {W : Tapes E a I} {S : ∀ i, Set (E i).R} {gd : ∀ i, (W i).Ω → Prop}
    {st : States W} (h : Fine W S gd st) (hV : ∀ i, Val (E i).A (E i).μ a (E i).A.start ≤ 1 / 2)
    (x : I) : Null (fun i => (W i).Pr) fun i ω => a ≤ ((st i ω).view x).length := by
  rw [null_iff]
  rintro ⟨ε, h0, hG⟩
  have h0' : 0 < min ε 1 := lt_min h0 one_pos
  have hlt : 1 - min ε 1 < 1 := ENNReal.sub_lt_self (by simp) (by simp) h0'.ne'
  have h8 : (0 : ℝ≥0∞) < 1 / 4 := by simp
  obtain ⟨Q, hQ⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt).eventually
    (gt_mem_nhds h8)).exists
  obtain ⟨L, hL⟩ := h.bdd
  have n1 : Null (fun i => Measure.pi fun _ : Fin Q => (W i).Pr) fun i ω =>
      ∃ q ∈ List.finRange Q, ¬ gd i (ω q) :=
    Null.exists_mem _ fun q _ => h.gdnull.eval q
  have n2 : Null (fun i => Measure.pi fun _ : Fin Q => (W i).Pr) fun i ω =>
      ∃ q ∈ List.finRange Q, ∃ q' ∈ List.finRange Q, q ≠ q' ∧
        ∃ m ∈ (st i (ω q)).lw, m ∈ (st i (ω q')).acc := by
    refine Null.exists_mem _ fun q _ => Null.exists_mem _ fun q' _ => ?_
    by_cases hq : q = q'
    · intro ε h0; simp [hq, h0]
    · exact (h.diff.collide_pi L hL hq).mono fun i ω h => h.2
  obtain ⟨i, hGi, b⟩ := (hG.and ((n1.or n2) _ h8)).exists
  obtain ⟨cfg, -, hP, hM⟩ := h.world i (Fin Q)
  let Pq : Measure (Fin Q → (W i).Ω) := Measure.pi fun _ : Fin Q => (W i).Pr
  let H : Set (W i).Ω := {ω | a ≤ ((st i ω).view x).length}
  have none' : Pq (Set.univ.pi fun _ => Hᶜ) < 1 / 4 := by
    refine lt_of_le_of_lt ?_ hQ
    rw [Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    rw [prob_compl_eq_one_sub MeasurableSet.of_discrete]
    exact tsub_le_tsub_left ((min_le_left _ _).trans hGi) _
  let F : Set (Fin Q → (W i).Ω) := {ω | (W i).Good (gd i) (fun _ => st i) ω ∧ ∃ q, ω q ∈ H}
  have hF : Pq F ≤ 1 / 2 := by
    refine le_trans ?_ (hP.trans (hV i))
    rw [← lintegral_indicator_one (MeasurableSet.of_discrete)]
    refine lintegral_mono fun ω => ?_
    by_cases hω : ω ∈ F
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hg, q, hq⟩ := hω
      refine one_le_val _ _ ⟨(W i).nm (ω q) x, ?_⟩
      rw [(hM ω hg).view]
      exact hq
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  have cover : (Set.univ : Set (Fin Q → (W i).Ω)) ⊆ F ∪ (Set.univ.pi fun _ => Hᶜ) ∪
      {ω | (∃ q ∈ List.finRange Q, ¬ gd i (ω q)) ∨
        ∃ q ∈ List.finRange Q, ∃ q' ∈ List.finRange Q, q ≠ q' ∧
        ∃ m ∈ (st i (ω q)).lw, m ∈ (st i (ω q')).acc} := by
    intro ω _
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    simp only [Set.mem_setOf_eq, not_or, List.mem_finRange, true_and, not_exists, not_and,
      not_not] at c3
    refine c1 ⟨⟨c3.1, fun q q' hne m hm hm' => c3.2 q q' hne m hm hm'⟩, ?_⟩
    simpa using c2
  have : (1 : ℝ≥0∞) < 1 := by
    calc (1 : ℝ≥0∞) = Pq Set.univ := (measure_univ).symm
      _ ≤ Pq F + Pq (Set.univ.pi fun _ => Hᶜ) + _ :=
        (measure_mono cover).trans ((measure_union_le _ _).trans
          (add_le_add_left (measure_union_le _ _) _))
      _ < 1 / 2 + 1 / 4 + 1 / 4 := by
        refine ENNReal.add_lt_add (ENNReal.add_lt_add_of_le_of_lt ?_ hF none') b
        exact measure_ne_top _ _
      _ = 1 := by
        rw [add_assoc, ← ENNReal.add_halves (1 / 2 : ℝ≥0∞)]
        have : (1 : ℝ≥0∞) / 2 / 2 = 1 / 4 := by
          simp only [div_eq_mul_inv, one_mul]
          rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
        rw [this]
        have e : (1 : ℝ≥0∞) / 4 + 1 / 4 = 1 / 2 := by
          rw [← this, ENNReal.add_halves]
        rw [e, ENNReal.add_halves]
  exact lt_irrefl _ this

end LeaderElection
