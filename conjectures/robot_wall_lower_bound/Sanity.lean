import conjectures.robot_wall_lower_bound.Runs

/-! Small facts that would fail if a definition were wrong. The class `Walk` is not empty or odd: every robot of
the first kind whose choices are fixed by a table gives one; and nobody comes to the wall before time `n`. -/

namespace WallLower

open RobotWall Set
open scoped NNReal ENNReal

noncomputable section

/-- the boxes that are in one scene and not in the other -/
def dif (S S' : Scene) : Set ℂ := ⋃ O ∈ (S.obstacles \ S'.obstacles) ∪ (S'.obstacles \ S.obstacles), O.closed

lemma dif_closed (S S' : Scene) : IsClosed (dif S S') := by
  refine Set.Finite.isClosed_biUnion ((S.finite.subset diff_subset).union (S'.finite.subset diff_subset))
    fun O _ => ?_
  unfold Obstacle.closed
  simp only [Set.setOf_and]
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))

lemma interior_sub (O : Obstacle) : O.interior ⊆ O.closed := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

lemma dif_free (S S' : Scene) (p : ℂ) (hp : p ∉ dif S S') : p ∈ S.free ↔ p ∈ S'.free := by
  unfold dif at hp
  simp only [mem_iUnion, not_exists] at hp
  constructor
  · intro h O hO h1
    by_cases h2 : O ∈ S.obstacles
    · exact h O h2 h1
    · exact hp O (Or.inr ⟨hO, h2⟩) (interior_sub O h1)
  · intro h O hO h1
    by_cases h2 : O ∈ S'.obstacles
    · exact h O h2 h1
    · exact hp O (Or.inl ⟨hO, h2⟩) (interior_sub O h1)

/-- **Every table robot is a walk**: `k` commands, chosen from a table by the state of the memory. -/
def walkOf {M : Type} (n : ℝ) (tb : ℕ → M → Act M) (m₀ : M) (k : ℕ) : Walk where
  path S t := pth S n tb (ini m₀) k t
  start S := (run_inv (S := S) n tb m₀ k).2.2.1 _ (by simp)
  speed S := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    have h := (run_inv (S := S) n tb m₀ k).2.2.2.2
    rw [dist_eq_norm, NNReal.coe_one, one_mul, NNReal.dist_eq]
    rcases le_total (s : ℝ) t with h1 | h1
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)]; exact h _ _ h1
    · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.2 h1)]; exact h _ _ h1
  free S t := (run_inv (S := S) n tb m₀ k).2.2.2.1 _
  online S S' t h s hs := by
    rcases run_agree (S := S) (S' := S') n tb m₀ (dif_closed S S') (dif_free S S') k with
      ⟨_, h1⟩ | ⟨r, h0, _, _, h3, h4⟩
    · exact congrFun h1 _
    · refine h3 _ ?_
      by_contra h5
      push_neg at h5
      have hs' : (s : ℝ) ≤ t := hs
      unfold dif at h4
      simp only [mem_iUnion] at h4
      obtain ⟨O, hO, h6⟩ := h4
      have hr : (⟨r, h0⟩ : ℝ≥0) ≤ t := by
        change r ≤ t; linarith
      rcases hO with hO | hO
      · have : O ∈ S.touched (fun t : ℝ≥0 => pth S n tb (ini m₀) k t) t := ⟨hO.1, ⟨r, h0⟩, hr, h6⟩
        rw [h] at this
        exact hO.2 this.1
      · have : O ∈ S'.touched (fun t : ℝ≥0 => pth S n tb (ini m₀) k t) t := ⟨hO.1, ⟨r, h0⟩, hr, h6⟩
        rw [← h] at this
        exact hO.2 this.1

/-- nobody is at the wall before time `n` -/
theorem le_arrival (W : Walk) (S : Scene) (n : ℝ) : ENNReal.ofReal n ≤ arrival (W.path S) n := by
  refine le_iInf₂ fun t ht => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (ht.trans ?_)
  have h3 := (W.speed S).dist_le_mul t 0
  rw [W.start, dist_zero_right, NNReal.coe_one, one_mul, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
    NNReal.abs_eq] at h3
  exact (Complex.re_le_norm _).trans h3

end

end WallLower
