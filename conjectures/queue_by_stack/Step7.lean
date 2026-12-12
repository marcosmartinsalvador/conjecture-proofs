import conjectures.queue_by_stack.Step4

/-!
# Section 4, shared layer 7: the translation estimate for shifts `|z| ≤ 1`

For a unit-cell step function `g` and `0 ≤ z ≤ 1`,
`g(t + z) - g(t) = ∑_k (jump at k) · 1_{[k - z, k)}(t)`: a step function on the alternating
edges `k - z, k`, with the jump of `g` at `k` on `[k - z, k)` and `0` on `[k, k + 1 - z)`.
Its Hilbert transform is `h(· + z) - h` by the closed formula, so `HilbertL2` gives
`∫ |h(t + z) - h(t)|² dt = z ∑ |jumps|²` (translation invariance and the isometry give the same integral for `g`, where only the jumps
matter).
-/

namespace QueueByStack.Analysis

open Finset MeasureTheory

noncomputable section

namespace Step7

/-- Edges `0 - z, 0, 1 - z, 1, …, N - z, N`. -/
def shiftEdges (N : ℕ) (z : ℝ) (k : Fin (2 * N + 1 + 1)) : ℝ :=
  ((k.val / 2 : ℕ) : ℝ) - if k.val % 2 = 0 then z else 0

/-- The jump of `v` at `q` on the cell `[q - z, q)`, zero on `[q, q + 1 - z)`. -/
def shiftVals {N : ℕ} (v : Fin N → ℂ) (j : Fin (2 * N + 1)) : ℂ :=
  if j.val % 2 = 0 then jump v ⟨j.val / 2, by omega⟩ else 0

/-- Pairs of consecutive terms. -/
private theorem sum_range_pairs {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ range (2 * n), f i = ∑ q ∈ range n, (f (2 * q) + f (2 * q + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

/-- The jumps of `v`, as a function on `ℕ`. -/
private def jv {N : ℕ} (v : Fin N → ℂ) (q : ℕ) : ℂ :=
  if h : q < N + 1 then jump v ⟨q, h⟩ else 0

private theorem jump_shiftVals {N : ℕ} (v : Fin N → ℂ) (k : Fin (2 * N + 1 + 1)) :
    jump (shiftVals v) k = if k.val % 2 = 0 then jv v (k.val / 2) else -jv v (k.val / 2) := by
  obtain ⟨k, hk⟩ := k
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · have h2 : 2 * q % 2 = 0 := by omega
    have h3 : 2 * q / 2 = q := by omega
    have hq : q < N + 1 := by omega
    have hlt : 2 * q < 2 * N + 1 := by omega
    simp only [jump, shiftVals, h2, h3, ite_true, jv, hq, dite_true, hlt]
    by_cases hp : 0 < 2 * q
    · simp only [hp, dite_true]
      have h4 : (2 * q - 1) % 2 ≠ 0 := by omega
      simp [h4]
    · simp [hp]
  · have h2 : (2 * q + 1) % 2 = 1 := by omega
    have h3 : (2 * q + 1) / 2 = q := by omega
    have hq : q < N + 1 := by omega
    simp only [jump, shiftVals, h2, h3, jv, hq, dite_true]
    have hp : 0 < 2 * q + 1 := by omega
    simp only [hp, dite_true]
    have h5 : (2 * q + 1 - 1) % 2 = 0 := by omega
    have h6 : (2 * q + 1 - 1) / 2 = q := by omega
    simp only [h5, h6, ite_true, one_ne_zero, ite_false]
    split_ifs <;> simp

theorem shiftEdges_mono (N : ℕ) (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    Monotone (shiftEdges N z) := by
  intro a b hab
  have hab' : a.val ≤ b.val := hab
  unfold shiftEdges
  rcases Nat.lt_or_ge (a.val / 2) (b.val / 2) with hlt | hge
  · have h1 : ((a.val / 2 : ℕ) : ℝ) + 1 ≤ ((b.val / 2 : ℕ) : ℝ) := by exact_mod_cast hlt
    split_ifs <;> linarith
  · have heq : a.val / 2 = b.val / 2 := le_antisymm (Nat.div_le_div_right hab') hge
    rw [heq]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · linarith
    · omega
    · exact le_rfl

theorem stepHilbert_shift (N : ℕ) (v : Fin N → ℂ) (z t : ℝ) :
    stepHilbert (shiftEdges N z) (shiftVals v) t = unitHilbert N v (t + z) - unitHilbert N v t := by
  unfold stepHilbert
  simp_rw [jump_shiftVals]
  let G : ℕ → ℂ := fun i => (if i % 2 = 0 then jv v (i / 2) else -jv v (i / 2)) *
    ((Real.log |t - (((i / 2 : ℕ) : ℝ) - if i % 2 = 0 then z else 0)| : ℝ) : ℂ)
  have hG : ∀ k : Fin (2 * N + 1 + 1), (if k.val % 2 = 0 then jv v (k.val / 2) else
      -jv v (k.val / 2)) * ((Real.log |t - shiftEdges N z k| : ℝ) : ℂ) = G k.val := fun k => rfl
  simp_rw [hG]
  rw [Fin.sum_univ_eq_sum_range G, show 2 * N + 1 + 1 = 2 * (N + 1) by ring, sum_range_pairs]
  rw [Toolkit1.unitHilbert_eq, Toolkit1.unitHilbert_eq, ← Finset.sum_sub_distrib,
    ← Fin.sum_univ_eq_sum_range (fun q => G (2 * q) + G (2 * q + 1)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : jv v k.val = jump v k := by simp [jv, k.isLt]
  have h2 : 2 * k.val % 2 = 0 := by omega
  have h3 : 2 * k.val / 2 = k.val := by omega
  have h4 : (2 * k.val + 1) % 2 = 1 := by omega
  have h5 : (2 * k.val + 1) / 2 = k.val := by omega
  simp only [G, h2, h3, h4, h5, ite_true, one_ne_zero, ite_false, sub_zero, hk]
  have h6 : t - ((k.val : ℝ) - z) = t + z - k.val := by ring
  rw [h6]
  ring

theorem stepPow_shift (N : ℕ) (v : Fin N → ℂ) (z : ℝ) :
    stepPow 2 (shiftEdges N z) (shiftVals v) = z * ∑ k : Fin (N + 1), ‖jump v k‖ ^ 2 := by
  unfold stepPow
  let H : ℕ → ℝ := fun i => if i % 2 = 0 then z * ‖jv v (i / 2)‖ ^ 2 else 0
  have hH : ∀ j : Fin (2 * N + 1),
      cellWidth (shiftEdges N z) j * ‖shiftVals v j‖ ^ 2 = H j.val := by
    intro j
    obtain ⟨j, hj⟩ := j
    simp only [cellWidth, shiftEdges, shiftVals, H, Fin.val_succ, Fin.val_castSucc]
    rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
    · have h2 : 2 * q % 2 = 0 := by omega
      have h3 : 2 * q / 2 = q := by omega
      have h4 : (2 * q + 1) % 2 = 1 := by omega
      have h5 : (2 * q + 1) / 2 = q := by omega
      have hq : q < N + 1 := by omega
      simp only [h2, h3, h4, h5, ite_true, one_ne_zero, ite_false, jv, hq, dite_true]
      ring
    · have h4 : (2 * q + 1) % 2 = 1 := by omega
      simp [h4]
  simp_rw [hH]
  rw [Fin.sum_univ_eq_sum_range H, sum_range_succ, sum_range_pairs]
  have hlast : H (2 * N) = z * ‖jv v N‖ ^ 2 := by
    simp only [H]; rw [show 2 * N % 2 = 0 by omega, show 2 * N / 2 = N by omega]; simp
  rw [hlast]
  have hodd : ∀ q, H (2 * q + 1) = 0 := fun q => by
    simp only [H]; rw [show (2 * q + 1) % 2 = 1 by omega]; simp
  have heven : ∀ q, H (2 * q) = z * ‖jv v q‖ ^ 2 := fun q => by
    simp only [H]; rw [show 2 * q % 2 = 0 by omega, show 2 * q / 2 = q by omega]; simp
  simp_rw [hodd, heven, add_zero]
  rw [← sum_range_succ (fun q => z * ‖jv v q‖ ^ 2), ← Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun q => ‖jv v q‖ ^ 2)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [jv, k.isLt]

theorem shift_sq_nonneg (h2 : HilbertL2) (N : ℕ) (v : Fin N → ℂ) (z : ℝ) (h0 : 0 ≤ z)
    (h1 : z ≤ 1) :
    Integrable (fun t => ‖unitHilbert N v (t + z) - unitHilbert N v t‖ ^ 2) ∧
      ∫ t, ‖unitHilbert N v (t + z) - unitHilbert N v t‖ ^ 2 =
        z * ∑ k : Fin (N + 1), ‖jump v k‖ ^ 2 := by
  have h := h2 (2 * N + 1) (shiftEdges N z) (shiftVals v) (shiftEdges_mono N z h0 h1)
  have hf : (fun x : ℝ => ‖stepHilbert (shiftEdges N z) (shiftVals v) x‖ ^ 2) =
      fun t => ‖unitHilbert N v (t + z) - unitHilbert N v t‖ ^ 2 := by
    funext t; rw [stepHilbert_shift]
  rw [hf, stepPow_shift] at h
  exact h

/-- Both signs of `z` (for `z < 0` substitute `t ↦ t - z`). -/
theorem shift_sq (h2 : HilbertL2) (N : ℕ) (v : Fin N → ℂ) (z : ℝ) (hz : |z| ≤ 1) :
    ∫ t, ‖unitHilbert N v (t + z) - unitHilbert N v t‖ ^ 2 =
      |z| * ∑ k : Fin (N + 1), ‖jump v k‖ ^ 2 := by
  rcases le_or_gt 0 z with hz0 | hz0
  · rw [abs_of_nonneg hz0]
    exact (shift_sq_nonneg h2 N v z hz0 (le_trans (le_abs_self z) hz)).2
  · rw [abs_of_neg hz0]
    have hz1 : -z ≤ 1 := by rw [← abs_of_neg hz0]; exact hz
    rw [← (shift_sq_nonneg h2 N v (-z) (by linarith) hz1).2]
    rw [← integral_add_right_eq_self
      (fun t => ‖unitHilbert N v (t + z) - unitHilbert N v t‖ ^ 2) (-z)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [neg_add_cancel_right]
    rw [norm_sub_rev]

end Step7

end

end QueueByStack.Analysis
