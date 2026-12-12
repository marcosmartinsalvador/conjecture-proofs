import conjectures.queue_by_stack.Step1

/-!
# Section 4, shared layer 2: the cancellation estimate, in discrete form

The discrete form of the cancellation step (on each outside interval of cancellation,
subtract the kernel at one endpoint): a sum `∑ κ(i - pos y) v y` over a
set `O` of points, grouped into blocks of at most `b` consecutive positions on which `v` sums
to zero, all at distance at least `w` from `i`, is `O(b / w)`.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

namespace Step2

/-- The cancellation estimate. The blocks are the fibres of `blk` inside `O`; each lies on one
side of `i`, spans fewer than `b` positions, and carries zero sum. -/
theorem cancel {α β : Type} [DecidableEq β] (O : Finset α) (pos : α → ℤ) (blk : α → β)
    (v : α → ℂ) (i : ℤ) (b w : ℕ) (hw : 4 ≤ w) (hbw : 2 * b ≤ w)
    (hinj : Set.InjOn pos O)
    (hv : ∀ y ∈ O, ‖v y‖ ≤ 2)
    (hzero : ∀ y ∈ O, ∑ y' ∈ O.filter (fun y' => blk y' = blk y), v y' = 0)
    (hdiam : ∀ y ∈ O, ∀ y' ∈ O, blk y = blk y' → |pos y - pos y'| < b)
    (hside : ∀ y ∈ O, ∀ y' ∈ O, blk y = blk y' → (pos y < i ↔ pos y' < i))
    (hfar : ∀ y ∈ O, (w : ℤ) ≤ |pos y - i|) :
    ‖∑ y ∈ O, ((kappa (i - pos y) : ℝ) : ℂ) * v y‖ ≤ 16 * b / w := by
  have hpi := Real.pi_pos
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hw0 : (0 : ℝ) < w := by
    have : (4 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  -- the bound for one point
  set B : α → ℝ := fun y => 8 * b / Real.pi * (1 / ((pos y - i : ℤ) : ℝ) ^ 2) with hB
  have hblock : ∀ t ∈ O.image blk,
      ‖∑ y ∈ O.filter (fun y => blk y = t), ((kappa (i - pos y) : ℝ) : ℂ) * v y‖ ≤
        ∑ y ∈ O.filter (fun y => blk y = t), B y := by
    intro t ht
    obtain ⟨c, hcO, rfl⟩ := Finset.mem_image.mp ht
    have hz := hzero c hcO
    have heq : ∑ y ∈ O.filter (fun y => blk y = blk c), ((kappa (i - pos y) : ℝ) : ℂ) * v y =
        ∑ y ∈ O.filter (fun y => blk y = blk c),
          ((kappa (i - pos y) - kappa (i - pos c) : ℝ) : ℂ) * v y := by
      have : ∑ y ∈ O.filter (fun y => blk y = blk c),
          ((kappa (i - pos y) - kappa (i - pos c) : ℝ) : ℂ) * v y =
          ∑ y ∈ O.filter (fun y => blk y = blk c), ((kappa (i - pos y) : ℝ) : ℂ) * v y -
            ((kappa (i - pos c) : ℝ) : ℂ) *
              ∑ y ∈ O.filter (fun y => blk y = blk c), v y := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        push_cast
        ring
      rw [this, hz, mul_zero, sub_zero]
    rw [heq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
    obtain ⟨hyO, hyc⟩ := Finset.mem_filter.mp hy
    have hfy := hfar y hyO
    have hfc := hfar c hcO
    have hdk := Step1.kappa_var_far (i - pos y) (i - pos c) b w hw hbw
      (by rw [abs_sub_comm]; exact hfy)
      (by rw [show i - pos y - (i - pos c) = pos c - pos y by ring]
          exact hdiam c hcO y hyO hyc.symm)
      (by
        have hs := hside y hyO c hcO hyc
        have hy0 : pos y ≠ i := by
          intro h; rw [h, sub_self, abs_zero] at hfy; omega
        have hc0 : pos c ≠ i := by
          intro h; rw [h, sub_self, abs_zero] at hfc; omega
        rcases lt_or_gt_of_ne hy0 with h1 | h1
        · have h2 := hs.mp h1
          exact mul_pos (by omega) (by omega)
        · have h2 : ¬ pos c < i := fun h => absurd (hs.mpr h) (by omega)
          have h3 : i < pos c := by omega
          exact mul_pos_of_neg_of_neg (by omega) (by omega))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hvy := hv y hyO
    have hsq : ((i - pos y : ℤ) : ℝ) ^ 2 = ((pos y - i : ℤ) : ℝ) ^ 2 := by push_cast; ring
    rw [hsq] at hdk
    have hpos : (0 : ℝ) < ((pos y - i : ℤ) : ℝ) ^ 2 := by
      have : pos y - i ≠ 0 := by
        intro h; rw [h, abs_zero] at hfy; omega
      positivity
    calc |kappa (i - pos y) - kappa (i - pos c)| * ‖v y‖
        ≤ 4 * b / (Real.pi * ((pos y - i : ℤ) : ℝ) ^ 2) * 2 :=
          mul_le_mul hdk hvy (norm_nonneg _) (by positivity)
      _ = B y := by
          simp only [hB]
          field_simp
          ring
  have hmaps : ∀ y ∈ O, blk y ∈ O.image blk := fun y hy => Finset.mem_image_of_mem blk hy
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hsumB : ∑ y ∈ O, B y ≤ 8 * b / Real.pi * (4 / w) := by
    simp only [hB]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Finset.sum_image (f := fun j : ℤ => (1 : ℝ) / ((j - i : ℤ) : ℝ) ^ 2) (g := pos)
      (fun a ha b hb h => hinj ha hb h)]
    apply Step1.sum_inv_sq_le _ i w (by omega)
    intro j hj
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    exact hfar y hy
  calc ‖∑ t ∈ O.image blk, ∑ y ∈ O.filter (fun y => blk y = t),
        ((kappa (i - pos y) : ℝ) : ℂ) * v y‖
      ≤ ∑ t ∈ O.image blk, ‖∑ y ∈ O.filter (fun y => blk y = t),
          ((kappa (i - pos y) : ℝ) : ℂ) * v y‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ O.image blk, ∑ y ∈ O.filter (fun y => blk y = t), B y :=
        Finset.sum_le_sum hblock
    _ = ∑ y ∈ O, B y := Finset.sum_fiberwise_of_maps_to hmaps B
    _ ≤ 8 * b / Real.pi * (4 / w) := hsumB
    _ ≤ 16 * b / w := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hw0]
        have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
        have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Real.pi by linarith)
          (mul_nonneg hb0 hw0.le)
        nlinarith

end Step2

end

end QueueByStack.Analysis
