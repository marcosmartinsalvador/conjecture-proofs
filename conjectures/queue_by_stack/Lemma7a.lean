import conjectures.queue_by_stack.Blueprint

/-!
# Lemma 7, part a: algebra of jumps and edges, the interpolated pairing and its derivative

A step towards `lemma7_of_calderon` (see `Lemma7.lean`).
-/

namespace QueueByStack.Analysis

namespace Lemma7a

open Finset

noncomputable section

variable {N : ℕ}

/-- The jumps of a step function sum to zero (telescoping). -/
theorem sum_jump (u : Fin N → ℂ) : ∑ k, jump u k = 0 := by
  unfold jump
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp

/-- The width of the `j`-th cell of `edgesOf p` is `p j`. -/
theorem edgesOf_succ_sub (p : Fin N → ℝ) (j : Fin N) :
    edgesOf p j.succ - edgesOf p j.castSucc = p j := by
  unfold edgesOf
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    have : b.val ≠ j.val := Fin.val_ne_of_ne hb
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | (exfalso; omega) | ring
  · simp

theorem edgesOf_mono (p : Fin N → ℝ) (hp : ∀ j, 0 ≤ p j) : Monotone (edgesOf p) := by
  rw [Fin.monotone_iff_le_succ]
  intro j
  have := edgesOf_succ_sub p j
  have := hp j
  linarith

theorem Phi_eq (x : ℝ) : Phi x = x * Real.log x := by
  simp [Phi, Real.log_abs]

theorem continuous_Phi : Continuous Phi := by
  have : Phi = fun x => x * Real.log x := funext Phi_eq
  rw [this]
  exact Real.continuous_mul_log

theorem hasDerivAt_Phi {x : ℝ} (hx : x ≠ 0) : HasDerivAt Phi (Real.log |x| + 1) x := by
  have : Phi = fun x => x * Real.log x := funext Phi_eq
  rw [this, Real.log_abs]
  exact Real.hasDerivAt_mul_log hx

/-- The interpolated edges `e_t = E + t (E' - E)`. -/
def eT (p p' : Fin N → ℝ) (t : ℝ) (k : Fin (N + 1)) : ℝ :=
  edgesOf p k + t * (edgesOf p' k - edgesOf p k)

/-- Edge velocities `B = E' - E`. -/
def vel (p p' : Fin N → ℝ) (k : Fin (N + 1)) : ℝ := edgesOf p' k - edgesOf p k

/-- The interpolated pairing `G t`. -/
def GT (p p' : Fin N → ℝ) (u v : Fin N → ℂ) (t : ℝ) : ℂ :=
  -((1 / Real.pi : ℝ) : ℂ) * ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
    ((Phi (eT p p' t k - eT p p' t l) : ℝ) : ℂ)

/-- Its derivative, in the form of `CalderonJump`. -/
def GD (p p' : Fin N → ℝ) (u v : Fin N → ℂ) (t : ℝ) : ℂ :=
  -((1 / Real.pi : ℝ) : ℂ) * ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
    (((vel p p' k - vel p p' l) * Real.log |eT p p' t k - eT p p' t l| : ℝ) : ℂ)

theorem GT_zero (p p' : Fin N → ℝ) (u v : Fin N → ℂ) : GT p p' u v 0 = pairing p u v := by
  simp [GT, pairing, eT]

theorem GT_one (p p' : Fin N → ℝ) (u v : Fin N → ℂ) : GT p p' u v 1 = pairing p' u v := by
  simp [GT, pairing, eT]

theorem continuous_GT (p p' : Fin N → ℝ) (u v : Fin N → ℂ) : Continuous (GT p p' u v) := by
  unfold GT eT
  have hc : ∀ k l : Fin (N + 1), Continuous fun t : ℝ =>
      ((Phi (edgesOf p k + t * (edgesOf p' k - edgesOf p k) -
        (edgesOf p l + t * (edgesOf p' l - edgesOf p l))) : ℝ) : ℂ) := fun k l =>
    Complex.continuous_ofReal.comp (continuous_Phi.comp (by fun_prop))
  fun_prop (disch := exact hc _ _)

theorem eT_sub (p p' : Fin N → ℝ) (s : ℝ) (k l : Fin (N + 1)) :
    eT p p' s k - eT p p' s l =
      (edgesOf p k - edgesOf p l) + s * (vel p p' k - vel p p' l) := by
  unfold eT vel; ring

/-- Derivative of one term. At a point where the two interpolated edges meet, both
original pairs of edges coincide, so the term is constant. -/
theorem hasDerivAt_term (p p' : Fin N → ℝ) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, 0 ≤ p' j)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (k l : Fin (N + 1)) :
    HasDerivAt (fun s => Phi (eT p p' s k - eT p p' s l))
      ((vel p p' k - vel p p' l) * (Real.log |eT p p' t k - eT p p' t l| + 1)) t := by
  set a := edgesOf p k - edgesOf p l with ha
  set b := vel p p' k - vel p p' l with hb
  have hfun : (fun s => Phi (eT p p' s k - eT p p' s l)) = fun s => Phi (a + s * b) := by
    funext s; rw [eT_sub]
  rw [hfun, eT_sub, ← ha, ← hb]
  by_cases h : a + t * b = 0
  · -- the two edges stay together
    have hmono := edgesOf_mono p hp
    have hmono' := edgesOf_mono p' hp'
    have key : a = 0 ∧ b = 0 := by
      have hb' : b = (edgesOf p' k - edgesOf p' l) - a := by rw [hb, ha]; unfold vel; ring
      rcases le_total k l with hkl | hkl
      · have h1 : a ≤ 0 := by rw [ha]; linarith [hmono hkl]
        have h2 : edgesOf p' k - edgesOf p' l ≤ 0 := by linarith [hmono' hkl]
        have e1 : (1 - t) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h1
        have e2 : t * (edgesOf p' k - edgesOf p' l) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht0.le h2
        have hsum : (1 - t) * a + t * (edgesOf p' k - edgesOf p' l) = 0 := by
          rw [← h, hb']; ring
        have z1 : (1 - t) * a = 0 := by linarith
        have z2 : t * (edgesOf p' k - edgesOf p' l) = 0 := by linarith
        have a0 : a = 0 := (mul_eq_zero.mp z1).resolve_left (by linarith)
        have c0 : edgesOf p' k - edgesOf p' l = 0 := (mul_eq_zero.mp z2).resolve_left ht0.ne'
        exact ⟨a0, by rw [hb', a0, c0]; ring⟩
      · have h1 : 0 ≤ a := by rw [ha]; linarith [hmono hkl]
        have h2 : 0 ≤ edgesOf p' k - edgesOf p' l := by linarith [hmono' hkl]
        have e1 : 0 ≤ (1 - t) * a := mul_nonneg (by linarith) h1
        have e2 : 0 ≤ t * (edgesOf p' k - edgesOf p' l) := mul_nonneg ht0.le h2
        have hsum : (1 - t) * a + t * (edgesOf p' k - edgesOf p' l) = 0 := by
          rw [← h, hb']; ring
        have z1 : (1 - t) * a = 0 := by linarith
        have z2 : t * (edgesOf p' k - edgesOf p' l) = 0 := by linarith
        have a0 : a = 0 := (mul_eq_zero.mp z1).resolve_left (by linarith)
        have c0 : edgesOf p' k - edgesOf p' l = 0 := (mul_eq_zero.mp z2).resolve_left ht0.ne'
        exact ⟨a0, by rw [hb', a0, c0]; ring⟩
    have hc : (fun s : ℝ => Phi (a + s * b)) = fun _ => Phi 0 := by
      funext s; rw [key.1, key.2]; simp
    rw [hc, key.2, zero_mul]
    exact hasDerivAt_const t (Phi 0)
  · clear_value a b
    have haff : HasDerivAt (fun s => a + s * b) b t := by
      simpa using ((hasDerivAt_id t).mul_const b).const_add a
    have hP : HasDerivAt Phi (Real.log |a + t * b| + 1) ((fun s => a + s * b) t) :=
      hasDerivAt_Phi h
    have := HasDerivAt.comp (h₂ := Phi) (h := fun s => a + s * b) t hP haff
    rw [mul_comm]
    exact this

/-- The `+ 1` terms cancel. -/
theorem sum_vel_cancel (u v : Fin N → ℂ) (B : Fin (N + 1) → ℝ) :
    ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l * (((B k - B l : ℝ)) : ℂ) = 0 := by
  have h1 := sum_jump u
  have h2 : ∑ k, (starRingEnd ℂ) (jump v k) = 0 := by
    rw [← map_sum, sum_jump v, map_zero]
  push_cast
  simp only [mul_sub, Finset.sum_sub_distrib]
  have e1 : ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l * (B k : ℂ) =
      ∑ k, (starRingEnd ℂ) (jump v k) * (B k : ℂ) * ∑ l, jump u l := by
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
  have e2 : ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l * (B l : ℂ) =
      (∑ k, (starRingEnd ℂ) (jump v k)) * ∑ l, jump u l * (B l : ℂ) := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
  rw [e1, e2, h1, h2]; simp

theorem hasDerivAt_GT (p p' : Fin N → ℝ) (u v : Fin N → ℂ) (hp : ∀ j, 0 ≤ p j)
    (hp' : ∀ j, 0 ≤ p' j) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (GT p p' u v) (GD p p' u v t) t := by
  have hsum : HasDerivAt (fun s => ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
      ((Phi (eT p p' s k - eT p p' s l) : ℝ) : ℂ))
      (∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
        (((vel p p' k - vel p p' l) * (Real.log |eT p p' t k - eT p p' t l| + 1) : ℝ) : ℂ)) t := by
    apply HasDerivAt.fun_sum; intro k _
    apply HasDerivAt.fun_sum; intro l _
    exact ((hasDerivAt_term p p' hp hp' ht0 ht1 k l).ofReal_comp).const_mul _
  have hval : (∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
        (((vel p p' k - vel p p' l) * (Real.log |eT p p' t k - eT p p' t l| + 1) : ℝ) : ℂ)) =
      ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
        (((vel p p' k - vel p p' l) * Real.log |eT p p' t k - eT p p' t l| : ℝ) : ℂ) := by
    have hc := sum_vel_cancel u v (vel p p')
    rw [← add_zero (∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
        (((vel p p' k - vel p p' l) * Real.log |eT p p' t k - eT p p' t l| : ℝ) : ℂ)), ← hc,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _
    push_cast; ring
  rw [hval] at hsum
  exact hsum.const_mul _

end

end Lemma7a

end QueueByStack.Analysis
