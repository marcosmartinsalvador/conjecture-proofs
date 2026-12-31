import conjectures.robot_wall_lower_bound.Strong

/-! The theorem. -/

open RobotWall

/-- a larger ratio is easier -/
lemma WallLower.reachable_mono {n r r' : ℝ} (h : r ≤ r') (hr : Reachable n r) : Reachable n r' := by
  obtain ⟨R, hR⟩ := hr
  refine ⟨R, fun S => ⟨(hR S).1, fun w hw γ hγ => ((hR S).2 w hw γ hγ).trans ?_⟩⟩
  gcongr

/-- the same for the stronger robot -/
lemma WallLower.any_mono {n r r' : ℝ} (h : r ≤ r') (hr : ReachableByAny n r) : ReachableByAny n r' := by
  obtain ⟨Ω, i, P, i', W, hW, hR⟩ := hr
  refine ⟨Ω, i, P, i', W, hW, fun S w hw γ hγ => (hR S w hw γ hγ).trans ?_⟩
  gcongr

theorem result : Claim := by
  intro c hc C
  -- a slightly larger exponent takes care of the constant
  obtain ⟨c', h1, h2⟩ := exists_between hc
  obtain ⟨n₁, _, hn₁⟩ := WallLower.params c' h2
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, C ≤ x ^ (c' - c) :=
    (tendsto_rpow_atTop (sub_pos.2 h1)).eventually_ge_atTop C
  have h4 := Real.tendsto_log_atTop.eventually h3
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.1 h4
  refine ⟨max (max n₁ n₂) 3, fun n hn => ?_⟩
  have h5 : n₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have h6 : n₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have h7 : (3 : ℝ) ≤ n := (le_max_right _ _).trans hn
  have h8 : 0 < Real.log n := Real.log_pos (by linarith)
  obtain ⟨T, N, k, m, m', M, L, iT, iN, F, h9, h10, h11⟩ := hn₁ n h5
  have hC : C * Real.log n ^ c ≤ Real.log n ^ c' :=
    calc C * Real.log n ^ c ≤ Real.log n ^ (c' - c) * Real.log n ^ c :=
          mul_le_mul_of_nonneg_right (hn₂ n h6) (Real.rpow_nonneg h8.le _)
      _ = Real.log n ^ c' := by rw [← Real.rpow_add h8, sub_add_cancel]
  have h12 := Real.rpow_pos_of_pos h8 c'
  exact ⟨fun hr => WallLower.core F L n h9 h10 h12 h11 (WallLower.reachable_mono hC hr),
    fun hr => WallLower.strong F L n h9 h10 h12 h11 (WallLower.any_mono hC hr)⟩
