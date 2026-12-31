import conjectures.robot_wall_problem.Loop

/-! Small facts that would fail if a definition of the statement were wrong. They are not used in the proof. -/

namespace RobotWall

/-- With nothing in the way the robot goes as far as it wants. -/
theorem travel_empty (S : Scene) (h : S.obstacles = ∅) (z : ℂ) {l : ℝ} (hl : 0 ≤ l) (d : Dir) :
    S.travel z ⟨d, none, l⟩ = l := by
  refine le_antisymm (travel_le_of (fun s hs => hs.2.1) hl) (le_travel ⟨hl, le_rfl, ?_, ?_⟩)
  · intro r _ _ O hO; simp [h] at hO
  · intro d hd; simp at hd

/-- The square `[1, 2] × [-1/2, 1/2]`. -/
noncomputable def box : Obstacle := ⟨1, 2, -1 / 2, 1 / 2, by norm_num, by norm_num⟩

/-- The scene with only this square. -/
noncomputable def boxScene : Scene where
  obstacles := {box}
  finite := Set.finite_singleton _
  disjoint := Set.pairwiseDisjoint_singleton _ _
  start_free := by
    rintro O hO h
    obtain rfl : O = box := hO
    have := h.1
    simp [box] at this
    linarith

/-- The square stops a run from the start after distance `1`. -/
theorem travel_box : boxScene.travel 0 (run 5) = 1 := by
  apply le_antisymm
  · refine travel_le_of ?_ zero_le_one
    rintro s ⟨h0, h5, hs, _⟩
    by_contra hc
    push Not at hc
    obtain ⟨q, h1, h2, h3⟩ : ∃ q : ℝ, 1 < q ∧ q ≤ 3 / 2 ∧ q ≤ s :=
      ⟨min s (3 / 2), lt_min hc (by norm_num), min_le_right _ _, min_le_left _ _⟩
    refine hs q (by linarith) h3 box rfl ?_
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [box, run, Dir.vec] <;> linarith
  · refine le_travel ⟨zero_le_one, by simp, ?_, ?_⟩
    · intro r h0 h1 O hO h
      obtain rfl : O = box := hO
      have := h.1
      simp [box, run, Dir.vec] at this
      linarith
    · intro d hd; simp [run] at hd

/-- With a hand on the square the robot stops at its corner. -/
theorem climb_box : boxScene.travel 1 (climb 5) = 1 / 2 := by
  have h : At boxScene box 1 := ⟨rfl, by simp [box], by simp [box]; norm_num, by simp [box]⟩
  rw [climb_travel h (by norm_num)]
  simp [box]; norm_num

lemma vec_re_le (d : Dir) : d.vec.re ≤ 1 := by cases d <;> simp [Dir.vec]

/-- Every robot that reaches the wall needs at least the distance `n`: the expected length is not too small. -/
theorem le_expectedLength (R : Robot) (S : Scene) (n : ℝ)
    (h : (⨆ k, R.probAtWall S n k) = 1) : ENNReal.ofReal n ≤ R.expectedLength S n := by
  have key : ∀ k, ∀ c ∈ (R.run S n k).support, c.pos.re ≤ c.length := by
    intro k
    induction k with
    | zero =>
      intro c hc
      rw [Robot.run, PMF.mem_support_pure_iff] at hc
      subst hc; simp
    | succ k ih =>
      intro c hc
      rw [Robot.run, PMF.mem_support_bind_iff] at hc
      obtain ⟨b, hb, hc⟩ := hc
      have hb := ih b hb
      unfold Robot.step at hc
      split_ifs at hc with hw
      · rw [PMF.mem_support_pure_iff] at hc
        subst hc; exact hb
      · rw [PMF.mem_support_map_iff] at hc
        obtain ⟨a, _, rfl⟩ := hc
        have h1 := travel_nonneg (S := S) b.pos a.1
        have h2 := vec_re_le a.1.dir
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero]
        nlinarith
  calc ENNReal.ofReal n = ENNReal.ofReal n * ⨆ k, R.probAtWall S n k := by rw [h, mul_one]
    _ = ⨆ k, ENNReal.ofReal n * R.probAtWall S n k := ENNReal.mul_iSup _ _
    _ ≤ R.expectedLength S n := by
        refine iSup_mono fun k => ?_
        unfold Robot.probAtWall
        rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun c => ?_
        by_cases hc : n ≤ c.pos.re
        · rw [Set.indicator_of_mem (by exact hc), mul_comm]
          by_cases hs : c ∈ (R.run S n k).support
          · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hc.trans (key k c hs))) _
          · rw [PMF.mem_support_iff, not_not] at hs
            simp [hs]
        · rw [Set.indicator_of_notMem (by exact hc), mul_zero]
          simp

end RobotWall
