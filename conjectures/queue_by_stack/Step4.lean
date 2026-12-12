import conjectures.queue_by_stack.Toolkit
import conjectures.queue_by_stack.Step3

/-!
# Section 4, shared layer 4: unit cells at integer (possibly negative) positions

The continuous facts that `Step5.lean` (`DH2`, `DH4`) and
`Step8.lean` (`DHret`) need beyond the finished `Toolkit*.lean` files: the kernel identity at
every integer cell, and the passage from sums over cells to integrals over the line.
-/

namespace QueueByStack.Analysis

open Finset MeasureTheory

noncomputable section

namespace Step4

open Step3

private theorem pi_kappa_int (i : ℤ) (j : ℕ) :
    Phi ((i : ℝ) + 1 - j) - Phi ((i : ℝ) - j) - 1 - (Phi ((i : ℝ) + 1 - (j + 1 : ℕ)) -
      Phi ((i : ℝ) - (j + 1 : ℕ)) - 1) = Real.pi * kappa (i - (j : ℤ)) := by
  unfold kappa
  rw [mul_div_cancel₀ _ Real.pi_ne_zero]
  push_cast
  have e1 : (i : ℝ) + 1 - (j + 1) = (i : ℝ) - j := by ring
  have e2 : (i : ℝ) - (j + 1) = (i : ℝ) - j - 1 := by ring
  rw [e1, e2]
  ring_nf

/-- The kernel identity at every integer cell, also outside `[0, N)` and at negative cells.
Proof: word for word `integral_unitHilbert` of `Toolkit1.lean`, with `i : ℤ`. -/
theorem integral_unitHilbert_int (N : ℕ) (v : Fin N → ℂ) (i : ℤ) :
    ∫ t in (i : ℝ)..((i : ℝ) + 1), unitHilbert N v t =
      ∑ j : Fin N, ((kappa (i - (j.val : ℤ)) : ℝ) : ℂ) * v j := by
  simp_rw [Toolkit1.unitHilbert_eq]
  rw [intervalIntegral.integral_finsetSum fun k _ => Toolkit1.term_intervalIntegrable v k _ _]
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    Toolkit1.integral_log_abs_sub]
  have := Toolkit1.sum_jump_mul v
    (fun k : ℕ => ((Phi ((i : ℝ) + 1 - k) - Phi ((i : ℝ) - k) - 1 : ℝ) : ℂ))
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_sub, pi_kappa_int i j.val]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- `dH` of a list on `[0, N)` is the cell average of its continuous transform. -/
theorem dH_eq_integral (N : ℕ) (v : ℤ → ℂ) (i : ℤ) :
    dH (Ico 0 (N : ℤ)) v i =
      ∫ t in (i : ℝ)..((i : ℝ) + 1), unitHilbert N (fun j : Fin N => v (j.val : ℤ)) t := by
  rw [integral_unitHilbert_int]
  unfold dH
  symm
  refine Finset.sum_bij (fun (j : Fin N) _ => (j.val : ℤ)) ?_ ?_ ?_ ?_
  · intro j _
    simp only [mem_Ico]
    omega
  · intro a _ b _ h
    exact Fin.ext (by exact_mod_cast h)
  · intro b hb
    rw [mem_Ico] at hb
    exact ⟨⟨b.toNat, by omega⟩, mem_univ _, by simp only; omega⟩
  · intro j _
    rfl

/-- `HilbertL2` for unit cells: integrability and the isometry. -/
theorem l2_unit (h2 : HilbertL2) (N : ℕ) (v : Fin N → ℂ) :
    Integrable (fun t => ‖unitHilbert N v t‖ ^ 2) ∧
      ∫ t, ‖unitHilbert N v t‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  obtain ⟨hi, he⟩ := ToolkitMain.l2_facts h2 N v
  refine ⟨hi, ?_⟩
  rw [he]
  unfold stepPow
  simp_rw [Toolkit2.cellWidth_unit, one_mul]

/-- `HilbertL4` for unit cells, with a nonnegative constant. -/
theorem l4_unit (h4 : HilbertL4) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (v : Fin N → ℂ),
    Integrable (fun t => ‖unitHilbert N v t‖ ^ 4) ∧
      ∫ t, ‖unitHilbert N v t‖ ^ 4 ≤ C * ∑ j, ‖v j‖ ^ 4 := by
  obtain ⟨C, hC⟩ := h4
  refine ⟨max C 0, le_max_right _ _, fun N v => ?_⟩
  obtain ⟨hi, hle⟩ := hC N _ v (Toolkit2.unit_monotone N)
  refine ⟨hi, ?_⟩
  have e : stepPow 4 (fun k : Fin (N + 1) => (k.val : ℝ)) v = ∑ j, ‖v j‖ ^ 4 := by
    unfold stepPow
    simp_rw [Toolkit2.cellWidth_unit, one_mul]
  rw [e] at hle
  have h0 : 0 ≤ ∑ j, ‖v j‖ ^ 4 := sum_nonneg fun j _ => by positivity
  exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)

private theorem sum_cells_window' (F : ℝ → ℝ) (hF : Integrable F) (N Λ : ℕ) :
    ∑ i ∈ Ico (-(Λ : ℤ)) ((N : ℤ) + Λ), ∫ t in (i : ℝ)..((i : ℝ) + 1), F t =
      ∫ t in (-(Λ : ℝ))..((N : ℝ) + Λ), F t := by
  have e : ∑ i ∈ Ico (-(Λ : ℤ)) ((N : ℤ) + Λ), ∫ t in (i : ℝ)..((i : ℝ) + 1), F t =
      ∑ k ∈ range (N + 2 * Λ), ∫ t in ((k : ℝ) - Λ)..(((k + 1 : ℕ) : ℝ) - Λ), F t := by
    refine Finset.sum_nbij' (fun x : ℤ => (x + Λ).toNat) (fun k : ℕ => (k : ℤ) - Λ)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_Ico, mem_range] at *
      omega
    · intro k hk
      simp only [mem_Ico, mem_range] at *
      omega
    · intro x hx
      simp only [mem_Ico] at hx
      omega
    · intro k _
      omega
    · intro x hx
      simp only [mem_Ico] at hx
      have h1 : (((x + Λ).toNat : ℕ) : ℝ) = (x : ℝ) + Λ := by
        have : (((x + Λ).toNat : ℕ) : ℤ) = x + Λ := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      push_cast
      rw [h1]
      congr 1 <;> ring
  rw [e]
  have := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k : ℝ) - Λ) (n := N + 2 * Λ) (f := F) (μ := volume)
    (fun k _ => hF.intervalIntegrable)
  rw [this]
  push_cast
  congr 1 <;> ring

/-- Disjoint unit cells at distinct integers: the sum of the cell integrals of a nonnegative
integrable function is at most its integral over the line. -/
theorem sum_cells_int_le (F : ℝ → ℝ) (hF : Integrable F) (hF0 : ∀ t, 0 ≤ F t)
    (I : Finset ℤ) :
    ∑ i ∈ I, ∫ t in (i : ℝ)..((i : ℝ) + 1), F t ≤ ∫ t, F t := by
  set M : ℕ := I.sup Int.natAbs + 1
  have hsub : I ⊆ Ico (-(M : ℤ)) ((0 : ℕ) + (M : ℤ)) := by
    intro i hi
    have := Finset.le_sup (f := Int.natAbs) hi
    rw [mem_Ico]
    simp only [M]
    omega
  calc ∑ i ∈ I, ∫ t in (i : ℝ)..((i : ℝ) + 1), F t
      ≤ ∑ i ∈ Ico (-(M : ℤ)) ((0 : ℕ) + (M : ℤ)), ∫ t in (i : ℝ)..((i : ℝ) + 1), F t :=
        sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
          intervalIntegral.integral_nonneg (by linarith) fun t _ => hF0 t
    _ = ∫ t in (-(M : ℝ))..(((0 : ℕ) : ℝ) + M), F t := sum_cells_window' F hF 0 M
    _ ≤ ∫ t, F t := by
        rw [intervalIntegral.integral_of_le (by push_cast; linarith [(M.cast_nonneg : (0:ℝ) ≤ M)])]
        exact setIntegral_le_integral hF (Filter.Eventually.of_forall hF0)

/-- The cells `[-Λ, N + Λ)` tile the interval: the sum of the cell integrals equals the
interval integral. -/
theorem sum_cells_window (F : ℝ → ℝ) (hF : Integrable F) (N Λ : ℕ) :
    ∑ i ∈ Ico (-(Λ : ℤ)) ((N : ℤ) + Λ), ∫ t in (i : ℝ)..((i : ℝ) + 1), F t =
      ∫ t in (-(Λ : ℝ))..((N : ℝ) + Λ), F t :=
  sum_cells_window' F hF N Λ

end Step4

end

end QueueByStack.Analysis
