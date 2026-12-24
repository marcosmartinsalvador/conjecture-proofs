import conjectures.simple_symmetric_venn.Proof

/-! Small facts that would fail if a definition in the statement were wrong. -/

namespace SymmVenn

open Set Metric

lemma good_const {r : ℝ} (hr : 0 < r) : Good 1 fun _ => r := ⟨fun _ => hr, continuous_const, fun _ => rfl⟩

lemma sphere_eq {r : ℝ} (hr : 0 < r) : sphere (0 : ℂ) r = star 1 fun _ => r := by
  ext z
  obtain ⟨s, t, hs, rfl⟩ := exists_polar one_ne_zero z
  rw [mem_star one_ne_zero (good_const hr) hs, mem_sphere_zero_iff_norm, norm_smul_e hs]

/-- The inside of a circle is the open disc. -/
theorem inside_circle {r : ℝ} (hr : 0 < r) : inside (sphere 0 r) = ball 0 r := by
  rw [sphere_eq hr, inside_star one_pos (good_const hr)]
  ext z
  obtain ⟨s, t, hs, rfl⟩ := exists_polar one_ne_zero z
  rw [mem_inn one_ne_zero (good_const hr) hs, mem_ball_zero_iff, norm_smul_e hs]

/-- The outside of a circle is what lies beyond the closed disc. -/
theorem outside_circle {r : ℝ} (hr : 0 < r) : outside (sphere 0 r) = (closedBall 0 r)ᶜ := by
  rw [sphere_eq hr, outside_star one_pos (good_const hr)]
  ext z
  obtain ⟨s, t, hs, rfl⟩ := exists_polar one_ne_zero z
  rw [mem_out one_ne_zero (good_const hr) hs, mem_compl_iff, mem_closedBall_zero_iff, norm_smul_e hs, not_le]

/-- Two curves of a Venn diagram are different, so the turns in the claim really give `n` curves. -/
theorem curves_ne {n : ℕ} {C : Fin n → Set ℂ} (h : IsVennDiagram C) {i j : Fin n} (hij : i ≠ j) : C i ≠ C j := by
  intro e
  obtain ⟨z, hz⟩ := (h.connected {i}).nonempty
  have h1 := (hz i).1 rfl
  have h2 := (hz j).2 (fun h => hij h.symm)
  rw [← e] at h2
  exact h2.2 h1.2

end SymmVenn
