import conjectures.queue_by_stack.Step4

/-!
# Section 4, shared layer 5: `DH2` and `DH4` from the classical theorems

`DH2` and `DH4` are the discrete forms of the `L²` and `L⁴` bounds, for lists of unit cells.
-/

namespace QueueByStack.Analysis

open Finset MeasureTheory

noncomputable section

namespace Step5

open Step3

/-- Translation invariance of `dH`: shifting the sequence and the evaluation point together. -/
theorem dH_translate (S : Finset ℤ) (v : ℤ → ℂ) (A i : ℤ) :
    dH S v i = dH (S.map (Equiv.addRight (-A)).toEmbedding) (fun j => v (j + A)) (i - A) := by
  unfold dH
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight]
  congr 3 <;> ring_nf

/-- Any finite `S` is inside a window `[A, A + N)`; `dH S v = dH window (v · 1_S)`. -/
theorem dH_window (S : Finset ℤ) (v : ℤ → ℂ) (A : ℤ) (N : ℕ)
    (hS : ∀ j ∈ S, A ≤ j ∧ j < A + N) (i : ℤ) :
    dH S v i = dH (Ico A (A + N)) (fun j => if j ∈ S then v j else 0) i := by
  unfold dH
  have hsub : S ⊆ Ico A (A + N) := fun j hj => Finset.mem_Ico.mpr (hS j hj)
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun j hj => by simp only [hj, ite_true]
  · intro j _ hj
    simp only [hj, ite_false, mul_zero]

private theorem sum_Fin_Ico (N : ℕ) (f : ℤ → ℝ) :
    ∑ j : Fin N, f (j.val : ℤ) = ∑ j ∈ Ico (0 : ℤ) N, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => f (n : ℤ)) N]
  refine Finset.sum_nbij' (fun n : ℕ => (n : ℤ)) (fun j : ℤ => j.toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢
    omega
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢
    omega
  · intro j _
    simp
  · intro j hj
    simp only [Finset.mem_Ico] at hj ⊢
    omega
  · intro j _
    rfl

/-- One list on `[0, N)`, any power: cell Jensen plus the bound on the line. -/
private theorem dHp_list (p : ℕ) (N : ℕ) (v : ℤ → ℂ) (I : Finset ℤ)
    (hint : Integrable (fun t => ‖unitHilbert N (fun j : Fin N => v (j.val : ℤ)) t‖ ^ p))
    (hjen : ∀ i : ℤ, ‖∫ t in (i : ℝ)..((i : ℝ) + 1),
        unitHilbert N (fun j : Fin N => v (j.val : ℤ)) t‖ ^ p ≤
      ∫ t in (i : ℝ)..((i : ℝ) + 1), ‖unitHilbert N (fun j : Fin N => v (j.val : ℤ)) t‖ ^ p) :
    ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) v i‖ ^ p ≤
      ∫ t, ‖unitHilbert N (fun j : Fin N => v (j.val : ℤ)) t‖ ^ p := by
  calc ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) v i‖ ^ p
      ≤ ∑ i ∈ I, ∫ t in (i : ℝ)..((i : ℝ) + 1),
          ‖unitHilbert N (fun j : Fin N => v (j.val : ℤ)) t‖ ^ p := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Step4.dH_eq_integral]
        exact hjen i
    _ ≤ _ := Step4.sum_cells_int_le _ hint (fun t => by positivity) I

/-- Cell Jensen + `sum_cells_int_le` + isometry, for one list on `[0, N)`. -/
theorem dH2_list (h2 : HilbertL2) (N : ℕ) (v : ℤ → ℂ) (I : Finset ℤ) :
    ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) v i‖ ^ 2 ≤ ∑ j ∈ Ico (0 : ℤ) N, ‖v j‖ ^ 2 := by
  obtain ⟨hi, he⟩ := Step4.l2_unit h2 N (fun j : Fin N => v (j.val : ℤ))
  refine le_trans (dHp_list 2 N v I hi fun i => ?_) (le_of_eq ?_)
  · exact Toolkit3.norm_integral_sq_le _ _ (Toolkit1.unitHilbert_intervalIntegrable N _ _ _)
      hi.intervalIntegrable
  · rw [he]
    exact sum_Fin_Ico N (fun j => ‖v j‖ ^ 2)

/-- Reduction of any finite `S` to a list `[0, N)` by a window and a translation. -/
private theorem reduce (S : Finset ℤ) (v : ℤ → ℂ) :
    ∃ (N : ℕ) (A : ℤ) (u : ℤ → ℂ), (∀ i, dH S v i = dH (Ico 0 (N : ℤ)) u (i - A)) ∧
      ∀ p : ℕ, p ≠ 0 → ∑ j ∈ Ico (0 : ℤ) N, ‖u j‖ ^ p = ∑ j ∈ S, ‖v j‖ ^ p := by
  set M : ℤ := ∑ j ∈ S, |j| with hM
  have hb : ∀ j ∈ S, |j| ≤ M := fun j hj =>
    Finset.single_le_sum (f := fun j : ℤ => |j|) (fun _ _ => abs_nonneg _) hj
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set A : ℤ := -M
  set N : ℕ := (2 * M + 1).toNat
  have hN : ((N : ℕ) : ℤ) = 2 * M + 1 := by simp only [N]; omega
  have hS : ∀ j ∈ S, A ≤ j ∧ j < A + N := by
    intro j hj
    have := hb j hj
    rw [abs_le] at this
    constructor <;> omega
  set w : ℤ → ℂ := fun j => if j ∈ S then v j else 0
  refine ⟨N, A, fun j => w (j + A), fun i => ?_, fun p hp => ?_⟩
  · rw [dH_window S v A N hS i, dH_translate _ _ A i]
    congr 1
    ext x
    rw [Finset.mem_map_equiv]
    simp only [Equiv.addRight_symm, Equiv.coe_addRight, neg_neg, Finset.mem_Ico]
    omega
  · have e1 : ∑ j ∈ Ico (0 : ℤ) N, ‖w (j + A)‖ ^ p = ∑ j ∈ Ico A (A + N), ‖w j‖ ^ p := by
      refine Finset.sum_nbij' (fun j => j + A) (fun j => j - A) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Ico] at hj ⊢
        omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj ⊢
        omega
      · intro j _
        show j + A - A = j
        ring
      · intro j _
        show j - A + A = j
        ring
      · intro j _
        rfl
    rw [e1]
    have hsub : S ⊆ Ico A (A + N) := fun j hj => Finset.mem_Ico.mpr (hS j hj)
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun j hj => by simp only [w, hj, ite_true]
    · intro j _ hj
      simp only [w, hj, ite_false, norm_zero]
      exact zero_pow hp

/-- Transport a list bound to all finite sets. -/
private theorem transport (p : ℕ) (hp : p ≠ 0) (C : ℝ)
    (hlist : ∀ (N : ℕ) (u : ℤ → ℂ) (I : Finset ℤ),
      ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) u i‖ ^ p ≤ C * ∑ j ∈ Ico (0 : ℤ) N, ‖u j‖ ^ p)
    (S I : Finset ℤ) (v : ℤ → ℂ) :
    ∑ i ∈ I, ‖dH S v i‖ ^ p ≤ C * ∑ j ∈ S, ‖v j‖ ^ p := by
  obtain ⟨N, A, u, hd, hs⟩ := reduce S v
  rw [← hs p hp]
  have hinj : ∀ x ∈ I, ∀ y ∈ I, x - A = y - A → x = y := fun x _ y _ h => by omega
  calc ∑ i ∈ I, ‖dH S v i‖ ^ p = ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) u (i - A)‖ ^ p :=
        Finset.sum_congr rfl fun i _ => by rw [hd i]
    _ = ∑ i ∈ I.image (fun i => i - A), ‖dH (Ico 0 (N : ℤ)) u i‖ ^ p :=
        (Finset.sum_image (f := fun i => ‖dH (Ico 0 (N : ℤ)) u i‖ ^ p) hinj).symm
    _ ≤ _ := hlist N u _

theorem dH2_of (h2 : HilbertL2) : DH2 := by
  intro S I v
  have := transport 2 (by norm_num) 1
    (fun N u I => by rw [one_mul]; exact dH2_list h2 N u I) S I v
  rwa [one_mul] at this

theorem dH4_list (h2 : HilbertL2) (C : ℝ) (hC : 0 ≤ C)
    (hC4 : ∀ (N : ℕ) (v : Fin N → ℂ), Integrable (fun t => ‖unitHilbert N v t‖ ^ 4) ∧
      ∫ t, ‖unitHilbert N v t‖ ^ 4 ≤ C * ∑ j, ‖v j‖ ^ 4)
    (N : ℕ) (v : ℤ → ℂ) (I : Finset ℤ) :
    ∑ i ∈ I, ‖dH (Ico 0 (N : ℤ)) v i‖ ^ 4 ≤ C * ∑ j ∈ Ico (0 : ℤ) N, ‖v j‖ ^ 4 := by
  obtain ⟨hi2, _⟩ := Step4.l2_unit h2 N (fun j : Fin N => v (j.val : ℤ))
  obtain ⟨hi4, hle⟩ := hC4 N (fun j : Fin N => v (j.val : ℤ))
  refine le_trans (dHp_list 4 N v I hi4 fun i => ?_) (le_trans hle (le_of_eq ?_))
  · exact Toolkit3.norm_integral_four_le _ _ (Toolkit1.unitHilbert_intervalIntegrable N _ _ _)
      hi2.intervalIntegrable hi4.intervalIntegrable
  · rw [sum_Fin_Ico N (fun j => ‖v j‖ ^ 4)]

theorem dH4_of (h2 : HilbertL2) (h4 : HilbertL4) : ∃ C : ℝ, DH4 C := by
  obtain ⟨C, hC, hC4⟩ := Step4.l4_unit h4
  exact ⟨C, hC, transport 4 (by norm_num) C (fun N u I => dH4_list h2 C hC hC4 N u I)⟩

end Step5

end

end QueueByStack.Analysis
