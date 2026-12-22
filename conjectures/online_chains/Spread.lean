import conjectures.online_chains.Lossless

/-! Lemma 2 (c): a good way to spread the colours when one side does not shrink. -/

namespace OnlineChains
open Finset Topology
open scoped Classical

variable {n : ℕ}

theorem DS.le_one {G : Rel n} {D : Mat n} (hD : DS G D) (a b : Fin n) : D a b ≤ 1 := by
  rw [← hD.row a]
  exact Finset.single_le_sum (f := D a) (fun b _ => hD.nonneg a b) (Finset.mem_univ b)

theorem DS.compact (G : Rel n) : IsCompact {D : Mat n | DS G D} := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Mat n)) (b := fun _ _ => 1)) ?_
    (fun D hD => ⟨hD.nonneg, hD.le_one⟩)
  have e : {D : Mat n | DS G D} = {D | (∀ a b, 0 ≤ D a b) ∧ (∀ a b, ¬ G a b → D a b = 0) ∧
      (∀ a, ∑ b, D a b = 1) ∧ ∀ b, ∑ a, D a b = 1} := by
    ext D
    exact ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
  rw [e]
  have ev : ∀ a b, Continuous fun D : Mat n => D a b := fun a b =>
    (continuous_apply b).comp (continuous_apply a)
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le continuous_const (ev a b)
  · exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq (ev a b) continuous_const
  · exact isClosed_iInter fun a =>
      isClosed_eq (continuous_finsetSum _ fun b _ => ev a b) continuous_const
  · exact isClosed_iInter fun b =>
      isClosed_eq (continuous_finsetSum _ fun a _ => ev a b) continuous_const

theorem DS.convex (G : Rel n) : Convex ℝ {D : Mat n | DS G D} :=
  fun _ hP _ hQ _ _ ha hb hab => DS.mix hP hQ ha hb hab

theorem spread {G₁ G₂ H : Rel n} {c : Mat n} {M : ℝ} (hH : IsCore H) (h2 : IsCore G₂)
    (heq : sz G₁ = sz H) (hc : ∀ l m t, G₁ l m → G₂ m t → H l t) (hV : Val H c M)
    (hcn : ∀ l t, 0 ≤ c l t) {ε : ℝ} (hε : 0 < ε) (hεM : ε < M) :
    ∃ D, DS G₂ D ∧ (∀ m t, G₂ m t → 0 < D m t) ∧
      Val G₂ (fun m t => D m t * ∑ l, c l t) (M - ε) := by
  have hM := hV.Mpos
  have hMε : 0 < M - ε := sub_pos.2 hεM
  have hδ : 0 < 1 / (M - ε) - 1 / M := sub_pos.2 (one_div_lt_one_div_of_lt hMε (by linarith))
  obtain ⟨U, hU, hU'⟩ := h2.exists_full
  obtain ⟨p, hp⟩ := hH.pm
  have Cpos : ∀ t, 0 < ∑ l, c l t := by
    intro t
    refine Finset.sum_pos' (fun l _ => hcn _ _) ⟨p.symm t, mem_univ _, hV.pos _ _ ?_⟩
    have := hp (p.symm t)
    simpa using this
  set C : Fin n → ℝ := fun t => ∑ l, c l t with hC
  have ev : ∀ a b, Continuous fun D : Mat n => D a b := fun a b =>
    (continuous_apply b).comp (continuous_apply a)
  have cX : Convex ℝ {D : Mat n | DS G₂ D ∧ ∀ m t, G₂ m t → 0 < D m t} := by
    intro P hP Q hQ a b ha hb hab
    refine ⟨DS.mix hP.1 hQ.1 ha hb hab, fun m t h => ?_⟩
    have h3 := hP.2 m t h
    have h4 := hQ.2 m t h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · have : b = 1 := by linarith
      subst this; linarith
    · have := mul_pos ha h3
      have := mul_nonneg hb h4.le
      linarith
  obtain ⟨D, hD, hDy⟩ := minimax_le (Y := {D : Mat n | DS G₂ D})
    (X := {D : Mat n | DS G₂ D ∧ ∀ m t, G₂ m t → 0 < D m t}) ⟨U, hU⟩ (DS.compact _) (DS.convex _) cX
    (fun D' D => ∑ m, ∑ t, D' m t / (D m t * C t))
    (fun D _ => (continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun t _ =>
      (ev m t).div_const _).continuousOn)
    (fun D _ => ⟨DS.convex _, fun P _ Q _ a b _ _ _ => le_of_eq (by
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, add_div, Finset.sum_add_distrib,
        Finset.mul_sum, mul_div_assoc])⟩)
    (fun D' hD' => by
      refine continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun t _ => ?_
      by_cases h : G₂ m t
      · exact ContinuousOn.div continuousOn_const ((ev m t).mul_const _).continuousOn
          fun D hD => (mul_pos (hD.2 m t h) (Cpos t)).ne'
      · simp only [DS.supp hD' m t h, zero_div]; exact continuousOn_const)
    (fun D' hD' => ⟨cX, fun P hP Q hQ a b ha hb hab => by
      have k : ∀ m t, D' m t / ((a • P + b • Q) m t * C t) ≤
          a * (D' m t / (P m t * C t)) + b * (D' m t / (Q m t * C t)) := by
        intro m t
        by_cases h : G₂ m t
        · have := inv_convex (mul_pos (hP.2 m t h) (Cpos t)) (mul_pos (hQ.2 m t h) (Cpos t)) ha hb
            hab (DS.nonneg hD' m t)
          simpa [add_mul, mul_assoc] using this
        · simp [DS.supp hD' m t h]
      have s1 := Finset.sum_le_sum fun l (_ : l ∈ univ) => Finset.sum_le_sum
        fun m (_ : m ∈ univ) => k l m
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s1
      simpa only [smul_eq_mul] using s1⟩) (1 / M)
    (by
      intro D' hD' δ hδ
      set z := δ * M with hz
      have hz0 : 0 < z := by positivity
      have hz1 : 0 < 1 + z := by linarith
      have d := smoothed hz0 zero_le_one hU hD'.nonneg hD'.supp hD'.row hD'.col
      refine ⟨_, ⟨d, fun m t h => div_pos (add_pos_of_nonneg_of_pos (hD'.nonneg m t)
        (mul_pos hz0 (hU' _ _ h))) hz1⟩, ?_⟩
      have key : ∀ m t, D' m t / ((D' m t + z * U m t) / (1 + z) * C t) ≤
          (1 + z) * (if G₂ m t then 1 / ∑ l, c l t else 0) := by
        intro m t
        split_ifs with h
        · have b1 : 0 < D' m t + z * U m t :=
            add_pos_of_nonneg_of_pos (hD'.nonneg m t) (mul_pos hz0 (hU' _ _ h))
          have b2 : 0 < C t := Cpos t
          have e : D' m t / ((D' m t + z * U m t) / (1 + z) * C t) =
              (1 + z) * (1 / C t) * (D' m t / (D' m t + z * U m t)) := by
            field_simp
          rw [e]
          refine mul_le_of_le_one_right (mul_nonneg hz1.le (one_div_pos.2 b2).le) ?_
          rw [div_le_one b1]
          exact le_add_of_nonneg_right (mul_nonneg hz0.le (hU.nonneg _ _))
        · rw [hD'.supp _ _ h]; simp
      refine (Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun t _ => key m t).trans ?_
      simp only [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (degree_bound hH h2 heq hc hV hcn) hz1.le).trans ?_
      rw [hz]
      refine le_of_eq ?_
      field_simp) hδ
  refine ⟨D, hD.1, hD.2, fun m t h => mul_pos (hD.2 m t h) (Cpos t), hMε, fun D' hD' => ?_⟩
  have := hDy D' hD'
  simpa using this

end OnlineChains
