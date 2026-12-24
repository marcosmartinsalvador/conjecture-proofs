import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Nine curves joining three points to three points

If nine continuous curves in the plane join each of `a 0, a 1, a 2` to each of `b 0, b 1, b 2`,
then two curves with no common index meet. (The topological form of "K_{3,3} is not planar".)

Proof. Suppose not. For two such curves `x s`, `y t` the difference `x s - y t` never
vanishes, so it has a continuous logarithm on the square, and going round the square the
logarithm changes by `0`. Written with the changes along the four sides, this is one equation
between integers for each of the 18 pairs; the sum of the 18 equations says that `9` is even.
-/

namespace TorusGridCrossing

open Set Complex

/-- A continuous nowhere zero function on the real plane has a continuous logarithm. -/
lemma exists_log₂ (g : ℝ × ℝ → ℂ) (hg : Continuous g) (h0 : ∀ p, g p ≠ 0) :
    ∃ f : ℝ × ℝ → ℂ, Continuous f ∧ ∀ p, exp (f p) = g p := by
  have hU : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
    have : ContractibleSpace (univ : Set (ℝ × ℝ)) := convex_univ.contractibleSpace univ_nonempty
    exact (inferInstance : SimplyConnectedSpace (univ : Set (ℝ × ℝ)))
  obtain ⟨f, hf, hfg⟩ := exists_continuousOn_eqOn_exp_comp hU isOpen_univ hg.continuousOn
    (by rintro ⟨p, -, hp⟩; exact h0 p hp)
  exact ⟨f, continuousOn_univ.1 hf, fun p => hfg (mem_univ p)⟩

/-- Two continuous logarithms of the same function on the line change by the same amount. -/
lemma log_change_unique (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s, exp (f s) = exp (g s)) (s t : ℝ) : f s - f t = g s - g t := by
  have key : f = fun s => g s + (f t - g t) := by
    refine isCoveringMap_exp.eq_of_comp_eq hf (by fun_prop) ?_ t (by ring)
    funext s
    apply Subtype.ext
    simp only [Function.comp_apply, exp_add, exp_sub, h, div_self (exp_ne_zero _), mul_one]
  have := congrFun key s
  rw [this]; ring

/-- The change of a continuous logarithm of `x`, from its end values. -/
lemma log_change_int (f : ℝ → ℂ) (u v : ℂ) (hu : exp u = exp (f 0)) (hv : exp v = exp (f 1)) :
    ∃ n : ℤ, f 1 - f 0 = v - u + n * (2 * Real.pi * I) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hu
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 hv
  exact ⟨n - k, by rw [hn, hk]; push_cast; ring⟩

theorem nine_curves (a b : Fin 3 → ℂ) (γ : Fin 3 → Fin 3 → ℝ → ℂ)
    (hc : ∀ i j, Continuous (γ i j)) (h0 : ∀ i j, γ i j 0 = a i) (h1 : ∀ i j, γ i j 1 = b j)
    (hd : ∀ i k j l, i ≠ k → j ≠ l → ∀ s t, γ i j s ≠ γ k l t) : False := by
  have other : ∀ i : Fin 3, ∃ k, i ≠ k := by decide
  have haa : ∀ i k, i ≠ k → a i ≠ a k := fun i k h => by
    have := hd i k 0 1 h (by decide) 0 0; rwa [h0, h0] at this
  have hbb : ∀ j l, j ≠ l → b j ≠ b l := fun j l h => by
    have := hd 0 1 j l (by decide) h 1 1; rwa [h1, h1] at this
  have hab : ∀ i l, a i ≠ b l := fun i l => by
    obtain ⟨k, hk⟩ := other i; obtain ⟨j, hj⟩ := other l
    have := hd i k j l hk hj.symm 0 1; rwa [h0, h1] at this
  -- chosen logarithms of the differences of the six points
  set A : Fin 3 → Fin 3 → ℂ := fun i k =>
    if i < k then log (a i - a k) else log (a k - a i) + Real.pi * I with hA
  set B : Fin 3 → Fin 3 → ℂ := fun i k =>
    if i < k then log (b i - b k) else log (b k - b i) + Real.pi * I with hB
  set M : Fin 3 → Fin 3 → ℂ := fun i l => log (a i - b l) with hM
  have hAe : ∀ i k, i ≠ k → exp (A i k) = a i - a k := fun i k h => by
    simp only [hA]; split_ifs with h'
    · exact exp_log (sub_ne_zero.2 (haa i k h))
    · rw [exp_add, exp_pi_mul_I, exp_log (sub_ne_zero.2 (haa k i h.symm))]; ring
  have hBe : ∀ i k, i ≠ k → exp (B i k) = b i - b k := fun i k h => by
    simp only [hB]; split_ifs with h'
    · exact exp_log (sub_ne_zero.2 (hbb i k h))
    · rw [exp_add, exp_pi_mul_I, exp_log (sub_ne_zero.2 (hbb k i h.symm))]; ring
  have hMe : ∀ i l, exp (M i l) = a i - b l := fun i l => exp_log (sub_ne_zero.2 (hab i l))
  have hMe' : ∀ i l, exp (M i l + Real.pi * I) = b l - a i := fun i l => by
    rw [exp_add, exp_pi_mul_I, hMe]; ring
  -- change of the logarithm of `γ i j - a k` and of `γ i j - b l`
  have n1 : ∀ k i j, ∃ n : ℤ, i ≠ k → ∀ f : ℝ → ℂ, Continuous f →
      ((∀ s, exp (f s) = γ i j s - a k) ∨ (∀ s, exp (f s) = a k - γ i j s)) →
      f 1 - f 0 = M k j + Real.pi * I - A i k + n * (2 * Real.pi * I) := by
    intro k i j
    by_cases hik : i = k
    · exact ⟨0, fun h => absurd hik h⟩
    obtain ⟨l, hl⟩ := other j
    obtain ⟨p, hpc, hp⟩ := exists_log₂ (fun p => γ i j p.1 - a k)
      (by have := hc i j; fun_prop)
      (fun p => sub_ne_zero.2 (by have := hd i k j l hik hl p.1 0; rwa [h0] at this))
    set p' : ℝ → ℂ := fun s => p (s, 0) with hp'
    have hpc' : Continuous p' := by fun_prop
    have hpe : ∀ s, exp (p' s) = γ i j s - a k := fun s => hp (s, 0)
    obtain ⟨n, hn⟩ := log_change_int p' (A i k) (M k j + Real.pi * I)
      (by rw [hAe i k hik, hpe, h0]) (by rw [hMe', hpe, h1])
    refine ⟨n, fun _ f hf hfe => ?_⟩
    rw [← hn]
    rcases hfe with hfe | hfe
    · exact log_change_unique f p' hf hpc' (fun s => by rw [hfe, hpe]) 1 0
    · have := log_change_unique (fun s => f s + Real.pi * I) p' (by fun_prop) hpc'
        (fun s => by rw [exp_add, exp_pi_mul_I, hfe, hpe]; ring) 1 0
      rw [← this]; ring
  have n2 : ∀ l i j, ∃ n : ℤ, j ≠ l → ∀ f : ℝ → ℂ, Continuous f →
      ((∀ s, exp (f s) = γ i j s - b l) ∨ (∀ s, exp (f s) = b l - γ i j s)) →
      f 1 - f 0 = B j l - M i l + n * (2 * Real.pi * I) := by
    intro l i j
    by_cases hjl : j = l
    · exact ⟨0, fun h => absurd hjl h⟩
    obtain ⟨k, hk⟩ := other i
    obtain ⟨p, hpc, hp⟩ := exists_log₂ (fun p => γ i j p.1 - b l)
      (by have := hc i j; fun_prop)
      (fun p => sub_ne_zero.2 (by have := hd i k j l hk hjl p.1 1; rwa [h1] at this))
    set p' : ℝ → ℂ := fun s => p (s, 0) with hp'
    have hpc' : Continuous p' := by fun_prop
    have hpe : ∀ s, exp (p' s) = γ i j s - b l := fun s => hp (s, 0)
    obtain ⟨n, hn⟩ := log_change_int p' (M i l) (B j l)
      (by rw [hMe, hpe, h0]) (by rw [hBe j l hjl, hpe, h1])
    refine ⟨n, fun _ f hf hfe => ?_⟩
    rw [← hn]
    rcases hfe with hfe | hfe
    · exact log_change_unique f p' hf hpc' (fun s => by rw [hfe, hpe]) 1 0
    · have := log_change_unique (fun s => f s + Real.pi * I) p' (by fun_prop) hpc'
        (fun s => by rw [exp_add, exp_pi_mul_I, hfe, hpe]; ring) 1 0
      rw [← this]; ring
  choose N1 hN1 using n1
  choose N2 hN2 using n2
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  -- one square for each pair of curves
  have sq : ∀ i k j l, i < k → j ≠ l →
      (if j < l then 1 else 0 : ℤ) = N1 i k l + N2 l i j - N1 k i j - N2 j k l := by
    intro i k j l hik hjl
    obtain ⟨L, hLc, hL⟩ := exists_log₂ (fun p => γ i j p.1 - γ k l p.2)
      (by have := hc i j; have := hc k l; fun_prop)
      (fun p => sub_ne_zero.2 (hd i k j l hik.ne hjl p.1 p.2))
    have e1 := hN1 k i j hik.ne (fun s => L (s, 0)) (by fun_prop)
      (Or.inl fun s => by rw [hL]; simp only [h0])
    have e2 := hN2 l i j hjl (fun s => L (s, 1)) (by fun_prop)
      (Or.inl fun s => by rw [hL]; simp only [h1])
    have e3 := hN1 i k l hik.ne' (fun t => L (0, t)) (by fun_prop)
      (Or.inr fun s => by rw [hL]; simp only [h0])
    have e4 := hN2 j k l hjl.symm (fun t => L (1, t)) (by fun_prop)
      (Or.inr fun s => by rw [hL]; simp only [h1])
    have eA : A k i - A i k = Real.pi * I := by
      simp only [hA, ite_eq_left hik, ite_eq_right hik.asymm]; ring
    have eB : B l j - B j l = (2 * (if j < l then 1 else 0 : ℤ) - 1 : ℂ) * (Real.pi * I) := by
      rcases lt_or_gt_of_ne hjl with h | h
      · simp only [hB, ite_eq_left h, ite_eq_right h.asymm]; push_cast; ring
      · simp only [hB, ite_eq_left h, ite_eq_right h.asymm]; push_cast; ring
    have : ((if j < l then 1 else 0 : ℤ) : ℂ) * (2 * Real.pi * I) =
        ((N1 i k l + N2 l i j - N1 k i j - N2 j k l : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast at eB ⊢
      linear_combination e2 + e3 - e1 - e4 - eA - eB
    exact_mod_cast mul_right_cancel₀ h2pi this
  have q := fun i k hik j l hjl => sq i k j l hik hjl
  have s1 := q 0 1 (by decide) 0 1 (by decide)
  have s2 := q 0 1 (by decide) 0 2 (by decide)
  have s3 := q 0 1 (by decide) 1 2 (by decide)
  have s4 := q 0 1 (by decide) 1 0 (by decide)
  have s5 := q 0 1 (by decide) 2 0 (by decide)
  have s6 := q 0 1 (by decide) 2 1 (by decide)
  have t1 := q 0 2 (by decide) 0 1 (by decide)
  have t2 := q 0 2 (by decide) 0 2 (by decide)
  have t3 := q 0 2 (by decide) 1 2 (by decide)
  have t4 := q 0 2 (by decide) 1 0 (by decide)
  have t5 := q 0 2 (by decide) 2 0 (by decide)
  have t6 := q 0 2 (by decide) 2 1 (by decide)
  have u1 := q 1 2 (by decide) 0 1 (by decide)
  have u2 := q 1 2 (by decide) 0 2 (by decide)
  have u3 := q 1 2 (by decide) 1 2 (by decide)
  have u4 := q 1 2 (by decide) 1 0 (by decide)
  have u5 := q 1 2 (by decide) 2 0 (by decide)
  have u6 := q 1 2 (by decide) 2 1 (by decide)
  simp only [show (0 : Fin 3) < 1 by decide, show (0 : Fin 3) < 2 by decide,
    show (1 : Fin 3) < 2 by decide, show ¬ (1 : Fin 3) < 0 by decide,
    show ¬ (2 : Fin 3) < 0 by decide, show ¬ (2 : Fin 3) < 1 by decide, ite_true, ite_false]
    at s1 s2 s3 s4 s5 s6 t1 t2 t3 t4 t5 t6 u1 u2 u3 u4 u5 u6
  omega

end TorusGridCrossing
