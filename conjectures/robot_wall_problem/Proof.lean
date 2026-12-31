import conjectures.robot_wall_problem.Choice
import conjectures.robot_wall_problem.Explicit

/-! The theorem. -/

namespace RobotWall

lemma Top.reachable (P : Top) {r : ℝ} (hr : 97 * (aa P.κ P.K P.L * bb P.κ P.L) ≤ r) :
    Reachable P.n r := by
  refine ⟨rob P.st, fun S => ⟨P.reach S, fun w hw γ hγ => ?_⟩⟩
  have h1 := P.n1
  have ha := aa_ge P.κ P.K P.L
  have hb := bb_ge P.κ P.L
  have hpos : 0 < 97 * (aa P.κ P.K P.L * bb P.κ P.L) := by positivity
  by_cases hfin : eVariationOn γ Set.univ = ⊤
  · rw [hfin, ENNReal.mul_top (by simpa using hpos.trans_le hr)]
    exact le_top
  · obtain ⟨hT, Q, V, hQ⟩ := exists_route (by linarith) hw γ hγ hfin
    refine (P.length_bound hQ hT).trans ?_
    rw [ENNReal.ofReal_mul hpos.le, ENNReal.ofReal_toReal hfin]
    gcongr

lemma Reachable.mono {n r r' : ℝ} (h : Reachable n r) (hr : r ≤ r') : Reachable n r' := by
  obtain ⟨R, hR⟩ := h
  exact ⟨R, fun S => ⟨(hR S).1, fun w hw γ hγ => ((hR S).2 w hw γ hγ).trans (by gcongr)⟩⟩

theorem power {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℝ, 1 ≤ n → Reachable n (C * n ^ c) := by
  obtain ⟨C, hC, h⟩ := exists_params (c := min c 1) (by positivity) (min_le_right _ _)
  refine ⟨C, hC, fun n hn => ?_⟩
  obtain ⟨P, rfl, hP⟩ := h n hn
  refine P.reachable (hP.trans ?_)
  have : P.n ^ min c 1 ≤ P.n ^ c := Real.rpow_le_rpow_of_exponent_le hn (min_le_left _ _)
  gcongr

theorem explicit : ∃ C : ℝ, ∀ n : ℝ, 3 ≤ n →
    Reachable n (Real.exp (C * √(Real.log n * Real.log (Real.log n)))) := by
  obtain ⟨C, hC, h⟩ := power one_pos
  -- the smallest value of the square root
  set t0 : ℝ := √(Real.log 3 * Real.log (Real.log 3)) with ht0
  have h3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hl3 : 0 < Real.log (Real.log 3) := Real.log_pos h3
  have ht0pos : 0 < t0 := Real.sqrt_pos.2 (by positivity)
  refine ⟨max 149 (Real.log (C * 16) / t0), fun n hn => ?_⟩
  have hln : Real.log 3 ≤ Real.log n := Real.log_le_log (by norm_num) hn
  have hlln : Real.log (Real.log 3) ≤ Real.log (Real.log n) := Real.log_le_log (by linarith) hln
  have ht : t0 ≤ √(Real.log n * Real.log (Real.log n)) := by
    exact Real.sqrt_le_sqrt (mul_le_mul hln hlln hl3.le (by linarith))
  rcases le_or_gt 16 n with h16 | h16
  · obtain ⟨P, rfl, hP⟩ := exists_params_explicit h16
    refine P.reachable (hP.trans ?_)
    gcongr
    exact le_max_left _ _
  · refine (h n (by linarith)).mono ?_
    rw [Real.rpow_one]
    calc C * n ≤ C * 16 := by gcongr
      _ = Real.exp (Real.log (C * 16)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := by
        rw [Real.exp_le_exp]
        calc Real.log (C * 16) = Real.log (C * 16) / t0 * t0 := by field_simp
          _ ≤ max 149 (Real.log (C * 16) / t0) * t0 := by gcongr; exact le_max_right _ _
          _ ≤ _ := by gcongr

end RobotWall

open RobotWall in
theorem result : Claim :=
  ⟨fun _ hc => let ⟨C, _, h⟩ := power hc; ⟨C, h⟩, explicit⟩
