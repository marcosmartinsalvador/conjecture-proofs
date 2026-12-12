import conjectures.queue_by_stack.Step5
import conjectures.queue_by_stack.Step6
import conjectures.queue_by_stack.Step7

/-!
# Section 4, shared layer 8: `DHret` (norm retention) from `HilbertL2`

For the list `v` on `[0, N)` with continuous transform
`h`: `∫ |h|² = ‖v‖²` (isometry); on the window of cells `[-Λ, N + Λ)`,
`∫_window |h|² = ∑ |cell averages|² + ∑ cell variances` (`cell_pyth`), the variances total at
most `jumpSq / 2` (`cell_var_le` with `shift_sq`), and the mass outside the window tends to `0`
as `Λ → ∞`. The cell averages are `dH` (`dH_eq_integral`).
-/

namespace QueueByStack.Analysis

open Finset MeasureTheory

noncomputable section

namespace Step8

open Step3

/-- The squared jumps of the list, in the two notations. -/
theorem jumpSq_eq (N : ℕ) (v : ℤ → ℂ) :
    jumpSq N v = ∑ k : Fin (N + 1), ‖jump (fun j : Fin N => v (j.val : ℤ)) k‖ ^ 2 := by
  unfold jumpSq
  symm
  refine Finset.sum_bij (fun k _ => (k.val : ℤ)) ?_ ?_ ?_ ?_
  · intro k _
    simp only [Finset.mem_Icc]
    have := k.isLt
    omega
  · intro a _ b _ h
    exact Fin.ext (by exact_mod_cast h)
  · intro p hp
    simp only [Finset.mem_Icc] at hp
    refine ⟨⟨p.toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · intro k _
    congr 2
    unfold jump cut
    have hk := k.isLt
    congr 1
    · by_cases h : k.val < N
      · have h' : 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) < N := ⟨by positivity, by exact_mod_cast h⟩
        simp only [h, h', dite_true, and_self, ite_true]
      · have h' : ¬ (0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) < N) := by omega
        simp only [h, h', dite_false, ite_false]
    · by_cases h : 0 < k.val
      · have h' : 0 ≤ (k.val : ℤ) - 1 ∧ (k.val : ℤ) - 1 < N := ⟨by omega, by omega⟩
        simp only [h, h', dite_true, and_self, ite_true]
        push_cast [Nat.cast_sub (by omega : 1 ≤ k.val)]
        ring_nf
      · have h' : ¬ (0 ≤ (k.val : ℤ) - 1 ∧ (k.val : ℤ) - 1 < N) := by omega
        simp only [h, h', dite_false, ite_false]

/-- The window inequality, for each `Λ`. -/
theorem window_ge (h2 : HilbertL2) (N : ℕ) (v : ℤ → ℂ) (Λ : ℕ) :
    ∑ j ∈ Ico (0 : ℤ) N, ‖v j‖ ^ 2 - jumpSq N v / 2 -
        ((∫ t, ‖unitHilbert N (fun j : Fin N => v (j.val : ℤ)) t‖ ^ 2) -
          ∫ t in (-(Λ : ℝ))..((N : ℝ) + Λ),
            ‖unitHilbert N (fun j : Fin N => v (j.val : ℤ)) t‖ ^ 2) ≤
      ∑ i ∈ Ico (-(Λ : ℤ)) ((N : ℤ) + Λ), ‖dH (Ico 0 (N : ℤ)) v i‖ ^ 2 := by
  set u : Fin N → ℂ := fun j : Fin N => v (j.val : ℤ) with hu
  set h := unitHilbert N u with hh
  have hl2 := Step4.l2_unit h2 N u
  have hint := hl2.1
  have hcell : ∀ i : ℤ, ∫ t in (i : ℝ)..((i : ℝ) + 1), ‖h t‖ ^ 2 =
      ‖dH (Ico 0 (N : ℤ)) v i‖ ^ 2 +
        ∫ t in (i : ℝ)..((i : ℝ) + 1), ‖h t - ∫ s in (i : ℝ)..((i : ℝ) + 1), h s‖ ^ 2 := by
    intro i
    rw [Step4.dH_eq_integral]
    exact Step6.cell_pyth h i (Toolkit1.unitHilbert_intervalIntegrable N u _ _)
      (hint.intervalIntegrable)
  have hwin := Step4.sum_cells_window (fun t => ‖h t‖ ^ 2) hint N Λ
  simp_rw [hcell, Finset.sum_add_distrib] at hwin
  have hB : ∀ z : ℝ, |z| ≤ 1 → ∫ t, ‖h (t + z) - h t‖ ^ 2 ≤ jumpSq N v * |z| := by
    intro z hz
    rw [Step7.shift_sq h2 N u z hz, jumpSq_eq, mul_comm]
  have hvar := Step6.cell_var_le h (Toolkit1.unitHilbert_measurable N u) hint (jumpSq N v) hB
    (Ico (-(Λ : ℤ)) ((N : ℤ) + Λ))
  have hiso : ∫ t, ‖h t‖ ^ 2 = ∑ j ∈ Ico (0 : ℤ) N, ‖v j‖ ^ 2 := by
    rw [hl2.2]
    refine Finset.sum_bij (fun k _ => (k.val : ℤ)) ?_ ?_ ?_ ?_
    · intro k _
      simp only [Finset.mem_Ico]
      have := k.isLt
      omega
    · intro a _ b _ hab
      exact Fin.ext (by exact_mod_cast hab)
    · intro p hp
      simp only [Finset.mem_Ico] at hp
      refine ⟨⟨p.toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      simp only
      omega
    · intro k _
      rfl
  rw [hiso, ← hwin]
  linarith

theorem dHret_of (h2 : HilbertL2) : DHret := by
  intro N v O hO
  set u : Fin N → ℂ := fun j : Fin N => v (j.val : ℤ) with hu
  set F : ℝ → ℝ := fun t => ‖unitHilbert N u t‖ ^ 2 with hF
  have hint : Integrable F := (Step4.l2_unit h2 N u).1
  set c := ∑ j ∈ Ico (0 : ℤ) N, ‖v j‖ ^ 2 - jumpSq N v / 2 - O -
    ∑ i ∈ Ico (0 : ℤ) N, ‖dH (Ico 0 (N : ℤ)) v i‖ ^ 2 with hc
  have hbound : ∀ Λ : ℕ, c ≤ (∫ t, F t) - ∫ t in (-(Λ : ℝ))..((N : ℝ) + Λ), F t := by
    intro Λ
    have hw := window_ge h2 N v Λ
    have hsub : Ico (0 : ℤ) N ⊆ Ico (-(Λ : ℤ)) ((N : ℤ) + Λ) := by
      intro i hi
      simp only [Finset.mem_Ico] at hi ⊢
      omega
    have hsplit := Finset.sum_sdiff hsub (f := fun i => ‖dH (Ico 0 (N : ℤ)) v i‖ ^ 2)
    have hout := hO (Ico (-(Λ : ℤ)) ((N : ℤ) + Λ) \ Ico 0 (N : ℤ)) (by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_Ico] at hi
      omega)
    rw [hc]
    simp only [hF] at hw ⊢
    linarith
  have hlim : Filter.Tendsto (fun Λ : ℕ => (∫ t, F t) - ∫ t in (-(Λ : ℝ))..((N : ℝ) + Λ), F t)
      Filter.atTop (nhds ((∫ t, F t) - ∫ t, F t)) := by
    refine tendsto_const_nhds.sub (intervalIntegral_tendsto_integral hint ?_ ?_)
    · exact Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    · exact Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h0 : c ≤ (∫ t, F t) - ∫ t, F t :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hbound)
  rw [sub_self] at h0
  rw [hc] at h0
  linarith

end Step8

end

end QueueByStack.Analysis
