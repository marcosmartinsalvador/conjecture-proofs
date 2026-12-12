import conjectures.queue_by_stack.JAlgebra

/-!
# Section 4, shared layer 1: estimates for the kernel `kappa`

Pure real analysis about
`kappa k = (Φ(k+1) - 2Φ(k) + Φ(k-1)) / π` and one sum of inverse squares. No Hilbert
transform, no hypotheses.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

namespace Step1

private theorem Phi_eq (t : ℝ) : Phi t = t * Real.log t := by
  unfold Phi; rw [Real.log_abs]

/-- `π κ(x)` on the reals. -/
private def G (x : ℝ) : ℝ := Phi (x + 1) - 2 * Phi x + Phi (x - 1)

/-- Its derivative for `x > 1`. -/
private def G' (x : ℝ) : ℝ := Real.log (x + 1) + Real.log (x - 1) - 2 * Real.log x

private theorem hasDerivAt_Phi' {t : ℝ} (ht : t ≠ 0) : HasDerivAt Phi (Real.log t + 1) t := by
  have : Phi = fun x => x * Real.log x := funext Phi_eq
  rw [this]
  exact Real.hasDerivAt_mul_log ht

private theorem hasDerivAt_G {x : ℝ} (hx : 1 < x) : HasDerivAt G (G' x) x := by
  have h1 : HasDerivAt (fun y => Phi (y + 1)) (Real.log (x + 1) + 1) x :=
    HasDerivAt.comp_add_const x 1 (hasDerivAt_Phi' (by linarith))
  have h2 := hasDerivAt_Phi' (show x ≠ 0 by linarith)
  have h3 : HasDerivAt (fun y => Phi (y - 1)) (Real.log (x - 1) + 1) x :=
    HasDerivAt.comp_sub_const x 1 (hasDerivAt_Phi' (by linarith))
  have h := (h1.sub (h2.const_mul 2)).add h3
  unfold G G'
  convert h using 1
  ring

private theorem kappa_eq (k : ℤ) : kappa k = G (k : ℝ) / Real.pi := rfl

/-- For `k ≥ 2` the kernel decreases, by at most `1/(π(k²-1))` per unit step.
(`π κ(x) = G(x)` with `G'(x) = log(1 - 1/x²) ∈ [-1/(x²-1), 0]` for real `x > 1`.) -/
theorem kappa_step (k : ℤ) (hk : 2 ≤ k) :
    0 ≤ kappa k - kappa (k + 1) ∧
      kappa k - kappa (k + 1) ≤ 1 / (Real.pi * ((k : ℝ) ^ 2 - 1)) := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : kappa (k + 1) = G ((k : ℝ) + 1) / Real.pi := by
    unfold kappa G; push_cast; ring_nf
  obtain ⟨ξ, ⟨hξ1, hξ2⟩, hξ⟩ := exists_hasDerivAt_eq_slope G G'
    (show (k : ℝ) < k + 1 by linarith)
    (fun y hy => (hasDerivAt_G (by linarith [hy.1])).continuousAt.continuousWithinAt)
    (fun y hy => hasDerivAt_G (by linarith [hy.1]))
  rw [add_sub_cancel_left, div_one] at hξ
  have hpi := Real.pi_pos
  have hdiff : kappa k - kappa (k + 1) = -G' ξ / Real.pi := by
    rw [kappa_eq, hk1, hξ]; ring
  have hξ0 : 0 < ξ ^ 2 - 1 := by nlinarith
  have hlog : Real.log (ξ + 1) + Real.log (ξ - 1) = Real.log (ξ ^ 2 - 1) := by
    rw [← Real.log_mul (by linarith) (by linarith)]; ring_nf
  have h2log : 2 * Real.log ξ = Real.log (ξ ^ 2) := by
    rw [Real.log_pow]; push_cast; ring
  have hG'le : G' ξ ≤ 0 := by
    unfold G'
    rw [hlog, h2log]
    have := Real.log_le_log hξ0 (by linarith : ξ ^ 2 - 1 ≤ ξ ^ 2)
    linarith
  have hG'ge : -(1 / (ξ ^ 2 - 1)) ≤ G' ξ := by
    unfold G'
    rw [hlog, h2log]
    have hξp : (0 : ℝ) < ξ ^ 2 := by nlinarith
    have h := Real.log_le_sub_one_of_pos (div_pos hξp hξ0)
    rw [Real.log_div hξp.ne' hξ0.ne'] at h
    have : ξ ^ 2 / (ξ ^ 2 - 1) - 1 = 1 / (ξ ^ 2 - 1) := by field_simp; ring
    linarith
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by nlinarith
  have hmono : 1 / (ξ ^ 2 - 1) ≤ 1 / ((k : ℝ) ^ 2 - 1) := by
    apply one_div_le_one_div_of_le hk2
    nlinarith
  rw [hdiff]
  constructor
  · exact div_nonneg (by linarith) hpi.le
  · calc -G' ξ / Real.pi ≤ (1 / ((k : ℝ) ^ 2 - 1)) / Real.pi :=
          (div_le_div_iff_of_pos_right hpi).mpr (by linarith)
      _ = 1 / (Real.pi * ((k : ℝ) ^ 2 - 1)) := by rw [div_div, mul_comm]

private theorem kappa_var_aux (k : ℤ) (hk : 2 ≤ k) (n : ℕ) :
    0 ≤ kappa k - kappa (k + n) ∧
      kappa k - kappa (k + n) ≤ ((k + n - k : ℤ) : ℝ) / (Real.pi * ((k : ℝ) - 1) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := kappa_step (k + n) (by omega)
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hnR : (k : ℝ) ≤ ((k + n : ℤ) : ℝ) := by
      have : k ≤ k + n := by omega
      exact_mod_cast this
    have hpi := Real.pi_pos
    have hstep : 1 / (Real.pi * (((k + n : ℤ) : ℝ) ^ 2 - 1)) ≤
        1 / (Real.pi * ((k : ℝ) - 1) ^ 2) := by
      apply one_div_le_one_div_of_le (mul_pos hpi (by nlinarith))
      apply mul_le_mul_of_nonneg_left _ hpi.le
      nlinarith
    have he : k + ((n + 1 : ℕ) : ℤ) = k + n + 1 := by push_cast; ring
    rw [he]
    refine ⟨by linarith [ih.1], ?_⟩
    have : ((k + n + 1 - k : ℤ) : ℝ) / (Real.pi * ((k : ℝ) - 1) ^ 2) =
        ((k + n - k : ℤ) : ℝ) / (Real.pi * ((k : ℝ) - 1) ^ 2) +
          1 / (Real.pi * ((k : ℝ) - 1) ^ 2) := by
      push_cast; ring
    rw [this]
    linarith [ih.2]

/-- Variation of the kernel between two positions `2 ≤ k ≤ l`. -/
theorem kappa_var (k l : ℤ) (hk : 2 ≤ k) (hkl : k ≤ l) :
    |kappa k - kappa l| ≤ ((l - k : ℤ) : ℝ) / (Real.pi * ((k : ℝ) - 1) ^ 2) := by
  obtain ⟨h1, h2⟩ := kappa_var_aux k hk (l - k).toNat
  have hl : k + ((l - k).toNat : ℤ) = l := by omega
  rw [hl] at h1 h2
  rw [abs_of_nonneg h1]
  exact h2

private theorem kappa_var_far_pos (k l : ℤ) (b w : ℕ) (hw : 4 ≤ w) (hbw : 2 * b ≤ w)
    (hk : (w : ℤ) ≤ k) (hkl : |k - l| < b) :
    |kappa k - kappa l| ≤ 4 * b / (Real.pi * (k : ℝ) ^ 2) := by
  have hkl' := abs_lt.mp hkl
  have hpi := Real.pi_pos
  have hbw' : 2 * (b : ℤ) ≤ w := by exact_mod_cast hbw
  have hw' : (4 : ℤ) ≤ w := by exact_mod_cast hw
  have key : ∀ p q : ℤ, k - b < p → p ≤ q → q - p < b →
      |kappa p - kappa q| ≤ 4 * b / (Real.pi * (k : ℝ) ^ 2) := by
    intro p q hp hpq hqp
    have hp2 : 2 ≤ p := by omega
    refine (kappa_var p q hp2 hpq).trans ?_
    have hqpR : ((q - p : ℤ) : ℝ) ≤ b := by
      have : q - p ≤ (b : ℤ) := by omega
      exact_mod_cast this
    have hpR : (k : ℝ) ≤ 2 * ((p : ℝ) - 1) := by
      have : k ≤ 2 * (p - 1) := by omega
      exact_mod_cast this
    have hk0 : (0 : ℝ) < k := by
      have : (0 : ℤ) < k := by omega
      exact_mod_cast this
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ (mul_pos hpi (by positivity)) (mul_pos hpi (by positivity))]
    have h1 : (k : ℝ) ^ 2 ≤ 4 * ((p : ℝ) - 1) ^ 2 := by nlinarith
    calc ((q - p : ℤ) : ℝ) * (Real.pi * (k : ℝ) ^ 2)
        ≤ (b : ℝ) * (Real.pi * (4 * ((p : ℝ) - 1) ^ 2)) :=
          mul_le_mul hqpR (mul_le_mul_of_nonneg_left h1 hpi.le) (by positivity)
            (by positivity)
      _ = 4 * b * (Real.pi * ((p : ℝ) - 1) ^ 2) := by ring
  rcases le_total k l with h | h
  · exact key k l (by omega) h (by omega)
  · rw [abs_sub_comm]
    exact key l k (by omega) h (by omega)

/-- The form used for cancellation: `k, l` on the same side of `0`, `|k| ≥ w ≥ 4`,
`|k - l| < b`, `2b ≤ w`. Then `|κ(k) - κ(l)| ≤ 4b/(π k²)`. -/
theorem kappa_var_far (k l : ℤ) (b w : ℕ) (hw : 4 ≤ w) (hbw : 2 * b ≤ w)
    (hk : (w : ℤ) ≤ |k|) (hkl : |k - l| < b) (hs : 0 < k * l) :
    |kappa k - kappa l| ≤ 4 * b / (Real.pi * (k : ℝ) ^ 2) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hs
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · rw [abs_of_neg hneg] at hk
    have h := kappa_var_far_pos (-k) (-l) b w hw hbw hk
      (by rw [show -k - -l = -(k - l) by ring, abs_neg]; exact hkl)
    rw [kappa_neg, kappa_neg, show -kappa k - -kappa l = -(kappa k - kappa l) by ring,
      abs_neg] at h
    push_cast at h
    rwa [neg_sq] at h
  · rw [abs_of_pos hpos] at hk
    exact kappa_var_far_pos k l b w hw hbw hk hkl

private theorem tele (x : ℝ) (hx : 1 ≤ x) :
    1 / x ^ 2 ≤ 2 / (2 * x - 1) - 2 / (2 * (x + 1) - 1) := by
  rw [div_sub_div _ _ (by linarith) (by linarith),
    div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith

private theorem sum_pos_side (w : ℤ) (hw : 1 ≤ w) (n : ℕ) : ∀ D : Finset ℤ,
    (∀ d ∈ D, w ≤ d ∧ d < w + n) →
    ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 / (2 * (w : ℝ) - 1) - 2 / (2 * ((w : ℝ) + n) - 1) := by
  induction n with
  | zero =>
    intro D hD
    have : D = ∅ := by
      ext d
      simp only [Finset.notMem_empty, iff_false]
      intro hd
      have := hD d hd
      push_cast at this
      omega
    subst this
    simp
  | succ n ih =>
    intro D hD
    have hE := ih (D.erase (w + n)) (by
      intro d hd
      obtain ⟨hne, hdD⟩ := Finset.mem_erase.mp hd
      have := hD d hdD
      push_cast at this
      omega)
    have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hx : (1 : ℝ) ≤ (w : ℝ) + n := by
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have ht := tele ((w : ℝ) + n) hx
    have hsplit : ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2 ≤
        ∑ d ∈ D.erase (w + n), (1 : ℝ) / (d : ℝ) ^ 2 + 1 / ((w : ℝ) + n) ^ 2 := by
      by_cases hm : w + n ∈ D
      · rw [← Finset.sum_erase_add D _ hm]
        push_cast
        exact le_refl _
      · rw [Finset.erase_eq_of_notMem hm]
        have : 0 ≤ 1 / ((w : ℝ) + n) ^ 2 := by positivity
        linarith
    push_cast
    have : 2 * ((w : ℝ) + (n + 1)) - 1 = 2 * ((w : ℝ) + n + 1) - 1 := by ring
    rw [this]
    linarith

private theorem sum_one_side (w : ℤ) (hw : 1 ≤ w) (D : Finset ℤ) (hD : ∀ d ∈ D, w ≤ d) :
    ∑ d ∈ D, (1 : ℝ) / (d : ℝ) ^ 2 ≤ 2 / (w : ℝ) := by
  obtain ⟨M, hM⟩ := D.bddAbove
  have hle := Int.self_le_toNat (M + 1 - w)
  have h := sum_pos_side w hw (M + 1 - w).toNat D (fun d hd => ⟨hD d hd, by
    have := hM (Finset.mem_coe.mpr hd)
    omega⟩)
  have hwR : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have h2 : 0 ≤ 2 / (2 * ((w : ℝ) + ((M + 1 - w).toNat : ℕ)) - 1) := by
    apply div_nonneg (by norm_num)
    have : (0 : ℝ) ≤ ((M + 1 - w).toNat : ℕ) := Nat.cast_nonneg _
    linarith
  have h3 : 2 / (2 * (w : ℝ) - 1) ≤ 2 / (w : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  linarith

/-- `∑ 1/(j-i)²` over distinct integers `j` at distance at least `w ≥ 1` from `i` is at most
`4 / w` (at most `2/w` on each side). -/
theorem sum_inv_sq_le (T : Finset ℤ) (i : ℤ) (w : ℕ) (hw : 1 ≤ w)
    (hT : ∀ j ∈ T, (w : ℤ) ≤ |j - i|) :
    ∑ j ∈ T, (1 : ℝ) / ((j - i : ℤ) : ℝ) ^ 2 ≤ 4 / w := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun j => i < j)]
  have hw' : (1 : ℤ) ≤ w := by exact_mod_cast hw
  have h1 : ∑ j ∈ T.filter (fun j => i < j), (1 : ℝ) / ((j - i : ℤ) : ℝ) ^ 2 ≤
      2 / ((w : ℤ) : ℝ) := by
    rw [← Finset.sum_image (f := fun d : ℤ => (1 : ℝ) / (d : ℝ) ^ 2) (g := fun j => j - i)
      (by intro a _ b _ h; simpa using h)]
    apply sum_one_side _ hw'
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hjT, hij⟩ := Finset.mem_filter.mp hj
    have := hT j hjT
    rw [abs_of_pos (by omega)] at this
    exact this
  have h2 : ∑ j ∈ T.filter (fun j => ¬ i < j), (1 : ℝ) / ((j - i : ℤ) : ℝ) ^ 2 ≤
      2 / ((w : ℤ) : ℝ) := by
    have hc : ∀ j ∈ T.filter (fun j => ¬ i < j), (1 : ℝ) / ((j - i : ℤ) : ℝ) ^ 2 =
        (fun d : ℤ => (1 : ℝ) / (d : ℝ) ^ 2) (i - j) := by
      intro j _
      simp only
      push_cast
      ring
    rw [Finset.sum_congr rfl hc, ← Finset.sum_image (f := fun d : ℤ => (1 : ℝ) / (d : ℝ) ^ 2)
      (g := fun j => i - j) (by intro a _ b _ h; simpa using h)]
    apply sum_one_side _ hw'
    intro d hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hjT, hij⟩ := Finset.mem_filter.mp hj
    have := hT j hjT
    rw [abs_sub_comm, abs_of_nonneg (by omega)] at this
    exact this
  have : (2 : ℝ) / ((w : ℤ) : ℝ) + 2 / ((w : ℤ) : ℝ) = 4 / w := by push_cast; ring
  linarith

end Step1

end

end QueueByStack.Analysis
