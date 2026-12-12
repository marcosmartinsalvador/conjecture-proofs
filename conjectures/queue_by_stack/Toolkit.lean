import conjectures.queue_by_stack.Toolkit3
import conjectures.queue_by_stack.Blueprint

/-!
# Toolkit: `J_W` is an `L²` contraction and bounded on `L⁴`

the Hilbert-transform part of the written proof, first paragraph, from `HilbertL2` and `HilbertL4`
(see `Toolkit1.lean` to `Toolkit3.lean`).
-/

namespace QueueByStack.Analysis

open Finset MeasureTheory

noncomputable section

namespace ToolkitMain

theorem unitHilbert_eq_step (N : ℕ) (v : Fin N → ℂ) :
    unitHilbert N v = stepHilbert (fun k : Fin (N + 1) => (k.val : ℝ)) v := rfl

theorem l2_facts (h2 : HilbertL2) (N : ℕ) (v : Fin N → ℂ) :
    Integrable (fun t => ‖unitHilbert N v t‖ ^ 2) ∧
      ∫ t, ‖unitHilbert N v t‖ ^ 2 = stepPow 2 (fun k : Fin (N + 1) => (k.val : ℝ)) v :=
  h2 N _ v (Toolkit2.unit_monotone N)

theorem hyp2 (h2 : HilbertL2) (N : ℕ) (v : Fin N → ℂ) :
    Integrable (fun t => ‖unitHilbert N v t‖ ^ 2) ∧
      (∀ i : ℕ, ‖∫ t in (i : ℝ)..((i : ℝ) + 1), unitHilbert N v t‖ ^ 2 ≤
        ∫ t in (i : ℝ)..((i : ℝ) + 1), ‖unitHilbert N v t‖ ^ 2) ∧
      ∫ t, ‖unitHilbert N v t‖ ^ 2 ≤ 1 * stepPow 2 (fun k : Fin (N + 1) => (k.val : ℝ)) v := by
  obtain ⟨hi, he⟩ := l2_facts h2 N v
  refine ⟨hi, fun i => ?_, by rw [he, one_mul]⟩
  exact Toolkit3.norm_integral_sq_le _ _ (Toolkit1.unitHilbert_intervalIntegrable N v _ _)
    hi.intervalIntegrable

theorem hyp4 (h2 : HilbertL2) (C : ℝ)
    (hC : ∀ (N : ℕ) (e : Fin (N + 1) → ℝ) (u : Fin N → ℂ), Monotone e →
      Integrable (fun x : ℝ => ‖stepHilbert e u x‖ ^ 4) ∧
        ∫ x : ℝ, ‖stepHilbert e u x‖ ^ 4 ≤ C * stepPow 4 e u)
    (N : ℕ) (v : Fin N → ℂ) :
    Integrable (fun t => ‖unitHilbert N v t‖ ^ 4) ∧
      (∀ i : ℕ, ‖∫ t in (i : ℝ)..((i : ℝ) + 1), unitHilbert N v t‖ ^ 4 ≤
        ∫ t in (i : ℝ)..((i : ℝ) + 1), ‖unitHilbert N v t‖ ^ 4) ∧
      ∫ t, ‖unitHilbert N v t‖ ^ 4 ≤ C * stepPow 4 (fun k : Fin (N + 1) => (k.val : ℝ)) v := by
  obtain ⟨hi4, hle⟩ := hC N _ v (Toolkit2.unit_monotone N)
  obtain ⟨hi2, _⟩ := l2_facts h2 N v
  refine ⟨hi4, fun i => ?_, hle⟩
  exact Toolkit3.norm_integral_four_le _ _ (Toolkit1.unitHilbert_intervalIntegrable N v _ _)
    hi2.intervalIntegrable hi4.intervalIntegrable

end ToolkitMain

open ToolkitMain in
theorem toolkit_of_hilbert : HilbertL2 → HilbertL4 → Toolkit := by
  intro h2 h4
  refine ⟨?_, ?_⟩
  · intro m Y ι _ W g hY
    unfold normSq
    have := Toolkit3.total_le 2 (by norm_num) 1 (hyp2 h2) Y W hY g
    rw [one_mul] at this
    exact div_le_div_of_nonneg_right this (by positivity)
  · obtain ⟨C, hC⟩ := h4
    refine ⟨C, fun m Y ι _ W g hY => ?_⟩
    unfold normFour
    have := Toolkit3.total_le 4 (by norm_num) C (hyp4 h2 C hC) Y W hY g
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right this (by positivity)

end

end QueueByStack.Analysis
