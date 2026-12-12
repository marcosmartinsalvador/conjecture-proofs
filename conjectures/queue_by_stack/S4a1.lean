import conjectures.queue_by_stack.Step2
import conjectures.queue_by_stack.Step10
import conjectures.queue_by_stack.Step11

/-!
# Section 4, R6a/R6b part 1: localising to the pieces (general labellings)

Localising to the pieces, for general
labellings: `W` (the lists: `A` or `(A, D)`), `W'` (the pieces: `P` or `(P, D)`), `Q` (the
cancellation intervals: `U` or `(U, D)`), and an input `g` bounded by `2` with zero sum on
every class of `Q`. Interior points: the cancellation estimate. Boundary strips: Cauchy–Schwarz
against the `L⁴` bound of `J`.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

variable {m : ℕ}

namespace S4a1

open Step3 Step9 Step10 Step11

variable {ι κ ν : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

/-- Interior points: at distance `≥ w` from the other pieces of the list, the difference is
at most `16 b / w`. -/
theorem loc_pointwise (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι)
    (W' : Pt m → κ) (Q : Pt m → ν) (hWW' : Nested Y W W') (hWQ : Nested Y W Q)
    (hQW' : ∀ x y, Q x = Q y → W' x = W' y)
    (b w : ℕ) (hw : 4 ≤ w) (hbw : 2 * b ≤ w) (hb : ∀ x, fibreCard Q x ≤ b)
    (g : Pt m → ℂ) (hg : ∀ x, ‖g x‖ ≤ 2)
    (hzero : ∀ x, ∑ y, (if Q y = Q x then g y else 0) = 0)
    (x : Pt m)
    (hx : ∀ y, W y = W x → W' y ≠ W' x → (w : ℤ) ≤ |(lrank Y W y : ℤ) - lrank Y W x|) :
    ‖J Y W g x - J Y W' g x‖ ≤ 16 * b / w := by
  rw [J_sub_eq Y hY W W' hWW' g x]
  set O := univ.filter (fun y => W y = W x ∧ W' y ≠ W' x) with hOdef
  have memO : ∀ y, y ∈ O ↔ W y = W x ∧ W' y ≠ W' x := by
    intro y; rw [hOdef, mem_filter]; simp
  refine Step2.cancel O (fun y => (lrank Y W y : ℤ)) Q g (lrank Y W x) b w hw hbw ?_
    (fun y _ => hg y) ?_ ?_ ?_ ?_
  · intro y hy y' hy' hr
    have hy := (memO y).1 hy
    have hy' := (memO y').1 hy'
    exact lrank_inj Y hY W (hy.1.trans hy'.1.symm) (by simpa using hr)
  · intro y hy
    have hy := (memO y).1 hy
    have hf : O.filter (fun y' => Q y' = Q y) = univ.filter (fun y' => Q y' = Q y) := by
      ext y'
      simp only [mem_filter, mem_univ, true_and, memO]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨⟨(hWQ.refines _ _ h).trans hy.1, ?_⟩, h⟩
        rw [hQW' _ _ h]; exact hy.2
    rw [hf, sum_filter]
    exact hzero y
  · intro y hy y' _ hq
    exact (lrank_sub_lt Y hY W Q hWQ hq).trans_le (by exact_mod_cast hb y)
  · intro y hy y' hy' hq
    have hy := (memO y).1 hy
    have hy' := (memO y').1 hy'
    have side : ∀ u u', W u = W x ∧ W' u ≠ W' x → W u' = W x ∧ W' u' ≠ W' x → Q u = Q u' →
        (lrank Y W u : ℤ) < lrank Y W x → ¬ ((lrank Y W x : ℤ) ≤ lrank Y W u') := by
      intro u u' hu hu' hq' h1 h2
      have hne : lrank Y W x ≠ lrank Y W u' := by
        intro he
        exact hu'.2 (congrArg W' (lrank_inj Y hY W (hu'.1.symm) he)).symm
      have hb := between Y hY W Q hWQ hu.1 hq' (by exact_mod_cast h1) (by omega)
      exact hu.2 (hQW' _ _ hb).symm
    constructor
    · intro h1; by_contra h2; exact side y y' hy hy' hq h1 (not_lt.mp h2)
    · intro h1; by_contra h2; exact side y' y hy' hy hq.symm h1 (not_lt.mp h2)
  · intro y hy
    have hy := (memO y).1 hy
    exact hx y hy.1 hy.2

/-- The localisation estimate. -/
theorem loc_bound (Y : Pt m → ℕ) (hY : Function.Injective Y) (W : Pt m → ι)
    (W' : Pt m → κ) (Q : Pt m → ν) (hWW' : Nested Y W W') (hWQ : Nested Y W Q)
    (hQW' : ∀ x y, Q x = Q y → W' x = W' y)
    (b w : ℕ) (hw : 4 ≤ w) (hbw : 2 * b ≤ w) (hb : ∀ x, fibreCard Q x ≤ b)
    (g : Pt m → ℂ) (hg : ∀ x, ‖g x‖ ≤ 2)
    (hzero : ∀ x, ∑ y, (if Q y = Q x then g y else 0) = 0)
    (C4 : ℝ) (hC4 : 0 ≤ C4)
    (hW4 : normFour (J Y W g) ≤ C4 * normFour g) (hW'4 : normFour (J Y W' g) ≤ C4 * normFour g) :
    normSq (fun x => J Y W g x - J Y W' g x) ≤
      (16 * b / w : ℝ) ^ 2 +
        16 * Real.sqrt C4 * Real.sqrt (2 * w * (univ.image W').card / 2 ^ m) := by
  set S := univ.filter (fun x => ∃ y, W y = W x ∧ W' y ≠ W' x ∧
    |(lrank Y W y : ℤ) - lrank Y W x| < w) with hS
  have hScard : S.card ≤ 2 * w * (univ.image W').card := strip_card Y hY W W' hWW' w
  have hn : (0 : ℝ) < 2 ^ m := by positivity
  have hc0 : (0 : ℝ) ≤ 16 * b / w := by positivity
  -- the part off the strips
  have hoff : normSq (fun x => if x ∈ S then (0 : ℂ) else J Y W g x - J Y W' g x) ≤
      (16 * b / w : ℝ) ^ 2 := by
    apply Step11.normSq_le_of_bound
    intro x
    by_cases h : x ∈ S
    · rw [if_pos h, norm_zero]; exact hc0
    · rw [if_neg h]
      refine loc_pointwise Y hY W W' Q hWW' hWQ hQW' b w hw hbw hb g hg hzero x ?_
      intro y hyW hyW'
      by_contra hc
      exact h (mem_filter.2 ⟨mem_univ _, y, hyW, hyW', not_le.mp hc⟩)
  -- the strips
  have hgF : normFour g ≤ 16 := by
    have := Step11.normFour_le_of_bound g 2 hg
    norm_num at this
    exact this
  have hsq : ∀ φ : Pt m → ℂ, normFour φ ≤ C4 * normFour g →
      Real.sqrt (normFour φ) ≤ 4 * Real.sqrt C4 := by
    intro φ hφ
    calc Real.sqrt (normFour φ) ≤ Real.sqrt (16 * C4) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 4 * Real.sqrt C4 := by
        rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hpt : ∑ x ∈ S, ‖J Y W g x - J Y W' g x‖ ^ 2 ≤
      2 * ∑ x ∈ S, ‖J Y W g x‖ ^ 2 + 2 * ∑ x ∈ S, ‖J Y W' g x‖ ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    have := norm_sub_le (J Y W g x) (J Y W' g x)
    have h0 := norm_nonneg (J Y W g x - J Y W' g x)
    nlinarith [sq_nonneg (‖J Y W g x‖ - ‖J Y W' g x‖)]
  have s0 := Real.sqrt_nonneg ((S.card : ℝ) / 2 ^ m)
  have e1 := (Step11.strip_sum_le (J Y W g) S).trans (mul_le_mul_of_nonneg_left (hsq _ hW4) s0)
  have e2 := (Step11.strip_sum_le (J Y W' g) S).trans (mul_le_mul_of_nonneg_left (hsq _ hW'4) s0)
  have hon : (∑ x ∈ S, ‖J Y W g x - J Y W' g x‖ ^ 2) / 2 ^ m ≤
      16 * Real.sqrt C4 * Real.sqrt (S.card / 2 ^ m) := by
    calc (∑ x ∈ S, ‖J Y W g x - J Y W' g x‖ ^ 2) / 2 ^ m ≤
          2 * ((∑ x ∈ S, ‖J Y W g x‖ ^ 2) / 2 ^ m) +
            2 * ((∑ x ∈ S, ‖J Y W' g x‖ ^ 2) / 2 ^ m) := by
          rw [mul_div_assoc', mul_div_assoc', ← add_div]
          exact div_le_div_of_nonneg_right hpt hn.le
      _ ≤ 2 * (Real.sqrt (S.card / 2 ^ m) * (4 * Real.sqrt C4)) +
            2 * (Real.sqrt (S.card / 2 ^ m) * (4 * Real.sqrt C4)) := by linarith
      _ = _ := by ring
  have hr : Real.sqrt (S.card / 2 ^ m) ≤
      Real.sqrt (2 * w * (univ.image W').card / 2 ^ m) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hn.le
    exact_mod_cast hScard
  -- assemble
  have hsplit : normSq (fun x => J Y W g x - J Y W' g x) =
      (∑ x ∈ S, ‖J Y W g x - J Y W' g x‖ ^ 2) / 2 ^ m +
        normSq (fun x => if x ∈ S then (0 : ℂ) else J Y W g x - J Y W' g x) := by
    unfold normSq
    rw [← add_div]
    congr 1
    have : ∑ x ∈ S, ‖J Y W g x - J Y W' g x‖ ^ 2 =
        ∑ x, if x ∈ S then ‖J Y W g x - J Y W' g x‖ ^ 2 else 0 := by
      rw [sum_ite_mem, univ_inter]
    rw [this, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x ∈ S <;> simp [h]
  have hq := Real.sqrt_nonneg C4
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 16 * Real.sqrt C4)]

end S4a1

end

end QueueByStack.Analysis
