import conjectures.queue_by_stack.Toolkit2

/-!
# Toolkit, part 3: averaging on unit cells does not increase `L^p` norms (`p = 2, 4`)

For a list with `N` points and `H` the Hilbert transform of its unit step function,
`∑_{x in the list} ‖J g x‖^p ≤ ∑_{i < N} ‖∫_i^{i+1} H‖^p ≤ ∑_{i<N} ∫_i^{i+1} ‖H‖^p ≤ ∫ ‖H‖^p`.
Summed over the lists this bounds `∑ ‖J g‖^p` by `K ∑ ‖g‖^p` whenever `∫ ‖H‖^p ≤ K ∫ |step|^p`.
-/

namespace QueueByStack.Analysis

open Finset MeasureTheory

noncomputable section

variable {m : ℕ}

namespace Toolkit3

/-- Cauchy–Schwarz on an interval of length one. -/
theorem sq_integral_le (f : ℝ → ℝ) (a : ℝ) (h1 : IntervalIntegrable f volume a (a + 1))
    (h2 : IntervalIntegrable (fun t => f t ^ 2) volume a (a + 1)) :
    (∫ t in a..(a + 1), f t) ^ 2 ≤ ∫ t in a..(a + 1), f t ^ 2 := by
  set c := ∫ t in a..(a + 1), f t
  have hnn : 0 ≤ ∫ t in a..(a + 1), (f t - c) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => sq_nonneg _)
  have hexp : (fun t => (f t - c) ^ 2) = fun t => (f t ^ 2 - 2 * c * f t) + c ^ 2 := by
    funext t; ring
  rw [hexp, intervalIntegral.integral_add (h2.sub (h1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub h2 (h1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnn
  simp only [add_sub_cancel_left, one_smul] at hnn
  nlinarith

theorem norm_integral_sq_le (H : ℝ → ℂ) (a : ℝ) (hH : IntervalIntegrable H volume a (a + 1))
    (h2 : IntervalIntegrable (fun t => ‖H t‖ ^ 2) volume a (a + 1)) :
    ‖∫ t in a..(a + 1), H t‖ ^ 2 ≤ ∫ t in a..(a + 1), ‖H t‖ ^ 2 := by
  have h := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := H)
    (by linarith : a ≤ a + 1)
  calc ‖∫ t in a..(a + 1), H t‖ ^ 2 ≤ (∫ t in a..(a + 1), ‖H t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ ≤ ∫ t in a..(a + 1), ‖H t‖ ^ 2 := sq_integral_le (fun t => ‖H t‖) a hH.norm h2

theorem norm_integral_four_le (H : ℝ → ℂ) (a : ℝ) (hH : IntervalIntegrable H volume a (a + 1))
    (h2 : IntervalIntegrable (fun t => ‖H t‖ ^ 2) volume a (a + 1))
    (h4 : IntervalIntegrable (fun t => ‖H t‖ ^ 4) volume a (a + 1)) :
    ‖∫ t in a..(a + 1), H t‖ ^ 4 ≤ ∫ t in a..(a + 1), ‖H t‖ ^ 4 := by
  have e : ∀ r : ℝ, r ^ 4 = (r ^ 2) ^ 2 := fun r => by ring
  have h4' : IntervalIntegrable (fun t => (‖H t‖ ^ 2) ^ 2) volume a (a + 1) := by
    simpa only [e] using h4
  rw [e]
  calc (‖∫ t in a..(a + 1), H t‖ ^ 2) ^ 2 ≤ (∫ t in a..(a + 1), ‖H t‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (norm_integral_sq_le H a hH h2) 2
    _ ≤ ∫ t in a..(a + 1), (‖H t‖ ^ 2) ^ 2 := sq_integral_le (fun t => ‖H t‖ ^ 2) a h2 h4'
    _ = ∫ t in a..(a + 1), ‖H t‖ ^ 4 := by simp only [← e]

/-- The cells `[i, i+1)` for `i < N` cover a part of the line. -/
theorem sum_cells_le (H : ℝ → ℂ) (p N : ℕ) (hint : Integrable (fun t => ‖H t‖ ^ p))
    (hjen : ∀ i : ℕ, ‖∫ t in (i : ℝ)..((i : ℝ) + 1), H t‖ ^ p ≤
      ∫ t in (i : ℝ)..((i : ℝ) + 1), ‖H t‖ ^ p) :
    ∑ i ∈ range N, ‖∫ t in (i : ℝ)..((i : ℝ) + 1), H t‖ ^ p ≤ ∫ t, ‖H t‖ ^ p := by
  calc ∑ i ∈ range N, ‖∫ t in (i : ℝ)..((i : ℝ) + 1), H t‖ ^ p
      ≤ ∑ i ∈ range N, ∫ t in (i : ℝ)..((i : ℝ) + 1), ‖H t‖ ^ p :=
        Finset.sum_le_sum fun i _ => hjen i
    _ = ∫ t in (0 : ℝ)..(N : ℝ), ‖H t‖ ^ p := by
        have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ))
          (n := N) (f := fun t => ‖H t‖ ^ p) (μ := volume)
          (fun k _ => hint.intervalIntegrable)
        simpa only [Nat.cast_succ, Nat.cast_zero] using this
    _ ≤ ∫ t, ‖H t‖ ^ p := by
        rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N)]
        exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun t => by positivity)

variable {ι : Type} [DecidableEq ι]

/-- One list: `∑_{x in the list} ‖J g x‖^p ≤ ∫ ‖H‖^p`. -/
theorem fibre_sum_le (Y : Pt m → ℕ) (W : Pt m → ι) (hY : Function.Injective Y) (g : Pt m → ℂ)
    (x0 : Pt m) (p : ℕ)
    (hint : Integrable (fun t => ‖unitHilbert (fibreCard W x0)
      (listVals Y W g (W x0) (fibreCard W x0)) t‖ ^ p))
    (hjen : ∀ i : ℕ, ‖∫ t in (i : ℝ)..((i : ℝ) + 1),
        unitHilbert (fibreCard W x0) (listVals Y W g (W x0) (fibreCard W x0)) t‖ ^ p ≤
      ∫ t in (i : ℝ)..((i : ℝ) + 1),
        ‖unitHilbert (fibreCard W x0) (listVals Y W g (W x0) (fibreCard W x0)) t‖ ^ p) :
    ∑ y ∈ univ.filter (fun y => W y = W x0), ‖J Y W g y‖ ^ p ≤
      ∫ t, ‖unitHilbert (fibreCard W x0) (listVals Y W g (W x0) (fibreCard W x0)) t‖ ^ p := by
  set H := unitHilbert (fibreCard W x0) (listVals Y W g (W x0) (fibreCard W x0)) with hHdef
  set S := univ.filter (fun y => W y = W x0) with hS
  have hJ : ∀ y ∈ S, J Y W g y = ∫ t in (lrank Y W y : ℝ)..((lrank Y W y : ℝ) + 1), H t := by
    intro y hy
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [jUnitAverage m Y ι W g y hY, Toolkit2.fibreCard_congr W hy, hy]
  rw [Finset.sum_congr rfl fun y hy => by rw [hJ y hy]]
  have hinj : ∀ x ∈ S, ∀ y ∈ S, lrank Y W x = lrank Y W y → x = y := by
    intro x hx y hy hr
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact Toolkit2.lrank_inj Y W hY (hx.trans hy.symm) hr
  rw [← Finset.sum_image (f := fun i : ℕ => ‖∫ t in (i : ℝ)..((i : ℝ) + 1), H t‖ ^ p) hinj]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
    (sum_cells_le H p (fibreCard W x0) hint hjen)
  intro i hi
  simp only [Finset.mem_image, hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨y, hy, rfl⟩ := hi
  exact Finset.mem_range.mpr (Toolkit2.lrank_lt_fibreCard Y W hy)

/-- All lists together. -/
theorem total_le (p : ℕ) (hp : p ≠ 0) (K : ℝ)
    (hH : ∀ (N : ℕ) (v : Fin N → ℂ), Integrable (fun t => ‖unitHilbert N v t‖ ^ p) ∧
      (∀ i : ℕ, ‖∫ t in (i : ℝ)..((i : ℝ) + 1), unitHilbert N v t‖ ^ p ≤
        ∫ t in (i : ℝ)..((i : ℝ) + 1), ‖unitHilbert N v t‖ ^ p) ∧
      ∫ t, ‖unitHilbert N v t‖ ^ p ≤ K * stepPow p (fun k : Fin (N + 1) => (k.val : ℝ)) v)
    (Y : Pt m → ℕ) (W : Pt m → ι) (hY : Function.Injective Y) (g : Pt m → ℂ) :
    ∑ x, ‖J Y W g x‖ ^ p ≤ K * ∑ x, ‖g x‖ ^ p := by
  have hmap : ∀ x ∈ (univ : Finset (Pt m)), W x ∈ univ.image W :=
    fun x _ => Finset.mem_image_of_mem W (Finset.mem_univ x)
  rw [← Finset.sum_fiberwise_of_maps_to hmap, ← Finset.sum_fiberwise_of_maps_to hmap,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  obtain ⟨x0, _, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨h1, h2, h3⟩ := hH (fibreCard W x0) (listVals Y W g (W x0) (fibreCard W x0))
  refine le_trans (fibre_sum_le Y W hY g x0 p h1 h2) (le_trans h3 (le_of_eq ?_))
  rw [Toolkit2.stepPow_listVals Y W hY g x0 hp, Finset.sum_filter]

end Toolkit3

end

end QueueByStack.Analysis
