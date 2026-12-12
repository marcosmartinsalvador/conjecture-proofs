import conjectures.queue_by_stack.R9c

/-!
# Estimate (9) from the stability lemma (7)

`Lemma7 → R9` (the sublist estimates of the written proof, first paragraph). For each point `x0`, the list of `P`
through `x0` is cut into the cells of `F` (`R9c.cl`); the list of `(P, D)` through `x0`
inherits these cells (some empty). Steps (a), (b) (`R9b.list_pairing`) turn both list sums
into pairings; `Lemma7` bounds their difference by the square root of the `ℓ¹` distance of
the relative cell sizes; that distance is at most the summand of `dep` at `x0`
(`R9c.coarsen`); Cauchy–Schwarz over the points finishes.
-/

namespace QueueByStack.Analysis

open Finset

namespace R9

variable {m : ℕ}

theorem sum_w (A : Finset (Pt m)) {β : Type} (D : Pt m → β) [DecidableEq β] (d : β)
    (s t : ℝ) :
    ∑ x ∈ A, (1 / s - if D x = d then 1 / t else 0) =
      (A.card : ℝ) / s - ((A.filter fun x => D x = d).card : ℝ) / t := by
  rw [sum_sub_distrib, sum_const, ← sum_filter, sum_const]
  simp only [nsmul_eq_mul]; ring

/-- Cauchy–Schwarz (Jensen for the square root) over the points. -/
theorem avg_sqrt (d : Pt m → ℝ) (hd : ∀ x, 0 ≤ d x) :
    (∑ x, Real.sqrt (d x)) / 2 ^ m ≤ Real.sqrt ((∑ x, d x) / 2 ^ m) := by
  have hn : (0 : ℝ) < 2 ^ m := by positivity
  have hcard : ((univ : Finset (Pt m)).card : ℝ) = 2 ^ m := by simp
  apply Real.le_sqrt_of_sq_le
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Pt m)))
    (f := fun x => Real.sqrt (d x))
  simp only [Real.sq_sqrt (hd _), hcard] at h1
  rw [div_pow, div_le_div_iff₀ (by positivity) hn]
  calc (∑ x, Real.sqrt (d x)) ^ 2 * 2 ^ m ≤ 2 ^ m * (∑ x, d x) * 2 ^ m := by
        exact mul_le_mul_of_nonneg_right h1 hn.le
    _ = (∑ x, d x) * (2 ^ m) ^ 2 := by ring

end R9

open R9b R9c in
theorem r9_of_lemma7 : Lemma7 → R9 := by
  rintro ⟨C, hC⟩
  refine ⟨max C 0, ?_⟩
  intro m Y α β γ _ _ _ P D F u v hY _ hInt hu hv hu1 hv1
  set PD : Pt m → α × β := fun y => (P y, D y) with hPD
  have hS : ∀ x0, IntervalOn Y F (fib P x0) := by
    intro x0 x hx y hy z hz hxz h1 h2
    refine hInt x y z hxz ?_ h1 h2
    rw [(mem_fib P x0 y).1 hy, (mem_fib P x0 x).1 hx]
  have hTS : ∀ x0, fib PD x0 ⊆ fib P x0 := by
    intro x0 y hy
    rw [mem_fib] at hy ⊢
    exact (Prod.mk.injEq _ _ _ _ ▸ hy).1
  have hx0S : ∀ x0, x0 ∈ fib P x0 := fun x0 => (mem_fib P x0 x0).2 rfl
  have hx0T : ∀ x0, x0 ∈ fib PD x0 := fun x0 => (mem_fib PD x0 x0).2 rfl
  -- the two pairings at `x0`
  set GP : Pt m → ℂ := fun x0 => pairing (wts Y F (fib P x0) (fib P x0))
    (cellVal Y F (fib P x0) u) (cellVal Y F (fib P x0) v) with hGP
  set GPD : Pt m → ℂ := fun x0 => pairing (wts Y F (fib P x0) (fib PD x0))
    (cellVal Y F (fib P x0) u) (cellVal Y F (fib P x0) v) with hGPD
  have eP : ∑ x, (starRingEnd ℂ) (v x) * J Y P u x = ∑ x0, GP x0 := by
    refine sum_by_fibres P _ GP fun x0 => ?_
    have e : ∀ x ∈ fib P x0, (starRingEnd ℂ) (v x) * J Y P u x =
        ∑ y ∈ fib P x0, (starRingEnd ℂ) (v x) *
          ((kappa ((rk Y (fib P x0) x : ℤ) - (rk Y (fib P x0) y : ℤ)) : ℝ) : ℂ) * u y := by
      intro x hx
      rw [vJ_eq, fib_eq P ((mem_fib P x0 x).1 hx)]
    rw [sum_congr rfl e]
    exact list_pairing Y hY (fib P x0) ⟨x0, hx0S x0⟩ (cl Y F (fib P x0)) (cl_mono Y F (hS x0))
      _ _ u v (cellVal_spec Y hY F (hS x0) u hu) (cellVal_spec Y hY F (hS x0) v hv)
  have ePD : ∑ x, (starRingEnd ℂ) (v x) * J Y PD u x = ∑ x0, GPD x0 := by
    refine sum_by_fibres PD _ GPD fun x0 => ?_
    have e : ∀ x ∈ fib PD x0, (starRingEnd ℂ) (v x) * J Y PD u x =
        ∑ y ∈ fib PD x0, (starRingEnd ℂ) (v x) *
          ((kappa ((rk Y (fib PD x0) x : ℤ) - (rk Y (fib PD x0) y : ℤ)) : ℝ) : ℂ) * u y := by
      intro x hx
      rw [vJ_eq, fib_eq PD ((mem_fib PD x0 x).1 hx)]
    rw [sum_congr rfl e]
    have hmono : CellMono Y (fib PD x0) (cl Y F (fib P x0)) := fun x hx y hy h =>
      cl_mono Y F (hS x0) x (hTS x0 hx) y (hTS x0 hy) h
    exact list_pairing Y hY (fib PD x0) ⟨x0, hx0T x0⟩ (cl Y F (fib P x0)) hmono _ _ u v
      (fun x hx => cellVal_spec Y hY F (hS x0) u hu x (hTS x0 hx))
      (fun x hx => cellVal_spec Y hY F (hS x0) v hv x (hTS x0 hx))
  -- the summand of `dep` at `x0`
  set dx : Pt m → ℝ := fun x => ∑ φ ∈ univ.image F,
    |((univ.filter fun y => F y = φ ∧ P y = P x ∧ D y = D x).card : ℝ) /
          ((univ.filter fun y => P y = P x ∧ D y = D x).card : ℝ) -
        ((univ.filter fun y => F y = φ ∧ P y = P x).card : ℝ) /
          ((univ.filter fun y => P y = P x).card : ℝ)| with hdx
  have hdep : dep P D F = (∑ x, dx x) / 2 ^ m := rfl
  have hdx0 : ∀ x, 0 ≤ dx x := fun x => sum_nonneg fun _ _ => abs_nonneg _
  -- the `ℓ¹` distance of the cell sizes is at most `dx x0`
  have hl1 : ∀ x0, ∑ j, |wts Y F (fib P x0) (fib P x0) j - wts Y F (fib P x0) (fib PD x0) j|
      ≤ dx x0 := by
    intro x0
    set S := fib P x0
    set T := fib PD x0
    have hTc : T.card = (univ.filter fun y => P y = P x0 ∧ D y = D x0).card := by
      congr 1
    have hj : ∀ j, (S.filter fun y => cl Y F S y = j).filter (fun y => D y = D x0) =
        T.filter fun y => cl Y F S y = j := by
      intro j; ext y
      have hS' : y ∈ S ↔ P y = P x0 := mem_fib P x0 y
      have hT' : y ∈ T ↔ P y = P x0 ∧ D y = D x0 := by
        rw [mem_fib PD x0 y]; simp [PD]
      simp only [mem_filter, hS', hT']; tauto
    have hφ1 : ∀ φ, (S.filter fun y => F y = φ).filter (fun y => D y = D x0) =
        univ.filter fun y => F y = φ ∧ P y = P x0 ∧ D y = D x0 := by
      intro φ; ext y
      simp only [S, fib, mem_filter, mem_univ, true_and]; tauto
    have hφ2 : ∀ φ, S.filter (fun y => F y = φ) = univ.filter fun y => F y = φ ∧ P y = P x0 := by
      intro φ; ext y
      simp only [S, fib, mem_filter, mem_univ, true_and]; tauto
    have h := coarsen S (cl Y F S) F
      (fun x => 1 / (S.card : ℝ) - if D x = D x0 then 1 / (T.card : ℝ) else 0)
      (fun x hx y hy h => cl_eq_of_F Y F (hS x0) hx hy h)
    simp only [R9.sum_w, hj] at h
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · rfl
    · refine sum_congr rfl fun φ _ => ?_
      rw [hφ1, hφ2, abs_sub_comm, hTc]
      rfl
  -- the pointwise bound from `Lemma7`
  have hpt : ∀ x0, ‖GPD x0 - GP x0‖ ≤ max C 0 * Real.sqrt (dx x0) := by
    intro x0
    have h := hC _ (wts Y F (fib P x0) (fib P x0)) (wts Y F (fib P x0) (fib PD x0))
      (cellVal Y F (fib P x0) u) (cellVal Y F (fib P x0) v)
      (wts_nonneg Y F _ _) (wts_nonneg Y F _ _)
      (wts_sum Y F _ _ ⟨x0, hx0S x0⟩) (wts_sum Y F _ _ ⟨x0, hx0T x0⟩)
      (cellVal_norm Y F _ u hu1) (cellVal_norm Y F _ v hv1)
    rw [norm_sub_rev]
    calc _ ≤ C * Real.sqrt (∑ j, |wts Y F (fib P x0) (fib P x0) j -
          wts Y F (fib P x0) (fib PD x0) j|) := h
      _ ≤ max C 0 * Real.sqrt (∑ j, |wts Y F (fib P x0) (fib P x0) j -
          wts Y F (fib P x0) (fib PD x0) j|) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max C 0 * Real.sqrt (dx x0) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hl1 x0)) (le_max_right _ _)
  -- assemble
  have hinner : inner v (fun x => J Y PD u x - J Y P u x) =
      (∑ x0, (GPD x0 - GP x0)) / (2 ^ m : ℂ) := by
    unfold inner mean
    simp only [mul_sub, sum_sub_distrib]
    rw [eP, ePD]
  change ‖inner v (fun x => J Y PD u x - J Y P u x)‖ ≤ _
  rw [hinner, norm_div, hdep]
  have hn : ‖(2 ^ m : ℂ)‖ = 2 ^ m := by simp
  rw [hn]
  calc ‖∑ x0, (GPD x0 - GP x0)‖ / 2 ^ m ≤ (∑ x0, max C 0 * Real.sqrt (dx x0)) / 2 ^ m := by
        gcongr
        exact (norm_sum_le _ _).trans (sum_le_sum fun x0 _ => hpt x0)
    _ = max C 0 * ((∑ x0, Real.sqrt (dx x0)) / 2 ^ m) := by rw [← mul_sum]; ring
    _ ≤ max C 0 * Real.sqrt ((∑ x, dx x) / 2 ^ m) :=
        mul_le_mul_of_nonneg_left (R9.avg_sqrt dx hdx0) (le_max_right _ _)

end QueueByStack.Analysis
