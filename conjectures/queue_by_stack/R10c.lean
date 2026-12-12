import conjectures.queue_by_stack.R10b
import conjectures.queue_by_stack.Blueprint

/-!
Helper for estimate (10) of the sublist estimates of the written proof: the facts about the labellings `P, V, F`
(`F` refines `P` and `V`; the cells of `F` are intervals of the lists of `P`), and the
pointwise inequality for one scale `a`, frequency `r` and residue `s`.
-/

namespace QueueByStack.Analysis

open Finset

variable {m : ℕ}

namespace R10c

theorem yb_refine (Y : Pt m → ℕ) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) {x y : Pt m}
    (h : Yb Y j₂ x = Yb Y j₂ y) : Yb Y j₁ x = Yb Y j₁ y := by
  unfold Yb at *
  have hle : m - j₂ ≤ m - j₁ := Nat.sub_le_sub_left hj m
  have e : (2 : ℕ) ^ (m - j₁) = 2 ^ (m - j₂) * 2 ^ ((m - j₁) - (m - j₂)) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

theorem labF_refines_labP (Y : Pt m → ℕ) (a : ℕ) :
    ∀ x y, labF Y a x = labF Y a y → labP Y a x = labP Y a y := by
  intro x y h
  unfold labF labP labAY at *
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, yb_refine Y (by unfold Tp; omega) h.2⟩

theorem labF_refines_labV (Y : Pt m → ℕ) (a : ℕ) :
    ∀ x y, labF Y a x = labF Y a y → labV Y a x = labV Y a y := by
  intro x y h
  unfold labF labV labAY at *
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, yb_refine Y (by unfold Tp; omega) h.2⟩

theorem labF_interval (Y : Pt m → ℕ) (a : ℕ) :
    ∀ x y z, labF Y a x = labF Y a z → labP Y a y = labP Y a x → Y x ≤ Y y → Y y ≤ Y z →
      labF Y a y = labF Y a x := by
  intro x y z hxz hyx h1 h2
  unfold labF labP labAY Yb at *
  simp only [Prod.mk.injEq] at hxz hyx ⊢
  refine ⟨hyx.1, le_antisymm ?_ (Nat.div_le_div_right h1)⟩
  rw [hxz.2]; exact Nat.div_le_div_right h2

/-- The clipped part of a function. -/
noncomputable def clip (M : ℝ) (g : Pt m → ℂ) (x : Pt m) : ℂ := if ‖g x‖ ≤ M then g x else 0

/-- The tail of a function. -/
noncomputable def tail (M : ℝ) (g : Pt m → ℂ) (x : Pt m) : ℂ := if ‖g x‖ ≤ M then 0 else g x

theorem clip_add_tail (M : ℝ) (g : Pt m → ℂ) (x : Pt m) : g x = clip M g x + tail M g x := by
  unfold clip tail; split_ifs <;> simp

theorem normSq_tail_le (M : ℝ) (hM : 0 < M) (g : Pt m → ℂ) :
    normSq (tail M g) ≤ normFour g / M ^ 2 := by
  unfold normSq normFour
  rw [div_div, mul_comm (2 ^ m : ℝ), ← div_div]
  refine div_le_div_of_nonneg_right ?_ R10a.two_pow_pos.le
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold tail
  split_ifs with h
  · have : (0 : ℝ) ≤ ‖g x‖ ^ 4 / M ^ 2 := by positivity
    simpa using this
  · push Not at h
    rw [le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ ‖g x‖ := norm_nonneg _
    have : M ^ 2 ≤ ‖g x‖ ^ 2 := pow_le_pow_left₀ hM.le h.le 2
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg ‖g x‖)]

theorem sqrt_normSq_le_one (g : Pt m → ℂ) (h : normSq g ≤ 1) : Real.sqrt (normSq g) ≤ 1 :=
  Real.sqrt_le_one.mpr h

/-- The pointwise form of the computation of the sublist estimates of the written proof before (10). -/
theorem pointwise (hJ : JContraction) {K : ℕ} (Y : Pt m → ℕ) (hY : Function.Injective Y)
    (a r : ℕ) (s : Pt m) (Cs : Pt m → Fin K) (C₄ C₉ M : ℝ) (hM : 1 ≤ M)
    (h4 : normFour (J Y (labA a) (chi r)) ≤ C₄)
    (h9 : ∀ u v : Pt m → ℂ, (∀ x y, labF Y a x = labF Y a y → u x = u y) →
      (∀ x y, labF Y a x = labF Y a y → v x = v y) → (∀ x, ‖u x‖ ≤ 1) → (∀ x, ‖v x‖ ≤ 1) →
      ‖inner v fun x => J Y (labPD Y a s Cs) u x - J Y (labP Y a) u x‖ ≤
        C₉ * Real.sqrt (dep (labP Y a) (labD a s Cs) (labF Y a))) :
    normSq (fun x => J Y (labAD a s Cs) (chi r) x - J Y (labA a) (chi r) x) ≤
      (1 - normSq (J Y (labA a) (chi r))) + 2 * (
        Real.sqrt (normSq fun x => J Y (labAD a s Cs) (chi r) x - J Y (labPD Y a s Cs) (chi r) x)
        + Real.sqrt (normSq fun x => J Y (labA a) (chi r) x - J Y (labP Y a) (chi r) x)
        + 2 * Real.sqrt (normSq fun x => chi r x - condExp (labV Y a) (chi r) x)
        + 2 * Real.sqrt (normSq fun x =>
            J Y (labA a) (chi r) x - condExp (labF Y a) (J Y (labA a) (chi r)) x)
        + 2 * (Real.sqrt C₄ / M)
        + M * (C₉ * Real.sqrt (dep (labP Y a) (labD a s Cs) (labF Y a)))) := by
  set f : Pt m → ℂ := chi r with hf
  set z := J Y (labA a) f with hz
  set w := J Y (labAD a s Cs) f with hw
  set F := labF Y a with hF
  set f' := condExp F f with hf'
  set z' := condExp F z with hz'
  set dd : (Pt m → ℂ) → Pt m → ℂ :=
    fun u x => J Y (labPD Y a s Cs) u x - J Y (labP Y a) u x with hdd
  have hM0 : 0 < M := by linarith
  have hnf : normSq f = 1 := R10a.normSq_chi r
  have hfb : ∀ x, ‖f x‖ ≤ 1 := fun x => (norm_chi r x).le
  have hnz : normSq z ≤ 1 := hnf ▸ hJ m Y _ _ f hY
  have hsz : Real.sqrt (normSq z) ≤ 1 := Real.sqrt_le_one.mpr hnz
  have hnw : normSq w ≤ 1 := hnf ▸ hJ m Y _ _ f hY
  have hf'b : ∀ x, ‖f' x‖ ≤ 1 := R10b.norm_condExp_le_one F f hfb
  have hsf' : Real.sqrt (normSq f') ≤ 1 :=
    Real.sqrt_le_one.mpr (R10a.normSq_le_one_of_bound f' hf'b)
  have hddb : ∀ g u : Pt m → ℂ, ‖inner g (dd u)‖ ≤
      2 * Real.sqrt (normSq g) * Real.sqrt (normSq u) := fun g u =>
    R10a.norm_inner_Jdiff_le Y _ _ g u (hJ m Y _ _ u hY) (hJ m Y _ _ u hY)
  set X1 := normSq fun x => w x - J Y (labPD Y a s Cs) f x with hX1
  set X2 := normSq fun x => z x - J Y (labP Y a) f x with hX2
  set X3 := normSq fun x => f x - condExp (labV Y a) f x with hX3
  set X4 := normSq fun x => z x - z' x with hX4
  set dp := dep (labP Y a) (labD a s Cs) F with hdp
  -- the decomposition of `⟨z, w⟩`
  have e1 : inner z w = inner z z + inner z (fun x => w x - J Y (labPD Y a s Cs) f x) +
      inner z (dd f) + inner z (fun x => J Y (labP Y a) f x - z x) := by
    simp only [hdd, R10a.inner_sub_right]; ring
  have e2 : inner z (dd f) = inner z (dd fun x => f x - f' x) + inner z (dd f') := by
    rw [← R10a.inner_add_right]
    congr 1; funext x
    simp only [hdd, J_sub]; ring
  have e3 : inner z (dd f') = inner (fun x => z x - z' x) (dd f') +
      inner (clip M z') (dd f') + inner (tail M z') (dd f') := by
    rw [R10a.inner_sub_left, add_assoc, ← R10a.inner_add_left]
    have : (fun x => clip M z' x + tail M z' x) = z' := by
      funext x; exact (clip_add_tail M z' x).symm
    rw [this]; ring
  -- the bounds
  have b1 : ‖inner z (fun x => w x - J Y (labPD Y a s Cs) f x)‖ ≤ Real.sqrt X1 := by
    refine (R10a.norm_inner_le _ _).trans ?_
    have := Real.sqrt_nonneg X1
    nlinarith
  have b2 : ‖inner z (fun x => J Y (labP Y a) f x - z x)‖ ≤ Real.sqrt X2 := by
    refine (R10a.norm_inner_le _ _).trans ?_
    rw [R10a.normSq_sub_comm]
    have := Real.sqrt_nonneg X2
    nlinarith
  have b3 : ‖inner z (dd fun x => f x - f' x)‖ ≤ 2 * Real.sqrt X3 := by
    refine (hddb _ _).trans ?_
    have hle : Real.sqrt (normSq fun x => f x - f' x) ≤ Real.sqrt X3 :=
      Real.sqrt_le_sqrt (R10b.normSq_sub_condExp_refine F (labV Y a)
        (labF_refines_labV Y a) f)
    have h0 := Real.sqrt_nonneg (normSq fun x => f x - f' x)
    have h1 := Real.sqrt_nonneg (normSq z)
    nlinarith [mul_le_mul_of_nonneg_left hsz h0]
  have b4 : ‖inner (fun x => z x - z' x) (dd f')‖ ≤ 2 * Real.sqrt X4 := by
    refine (hddb _ _).trans ?_
    have h0 := Real.sqrt_nonneg X4
    have h1 := Real.sqrt_nonneg (normSq f')
    nlinarith [mul_le_mul_of_nonneg_left hsf' h0]
  have hC4 : normFour z' ≤ C₄ := (R10b.normFour_condExp_le F z).trans h4
  have hC40 : 0 ≤ C₄ := (R10a.normFour_nonneg z).trans h4
  have b5 : ‖inner (tail M z') (dd f')‖ ≤ 2 * (Real.sqrt C₄ / M) := by
    refine (hddb _ _).trans ?_
    have ht : normSq (tail M z') ≤ C₄ / M ^ 2 :=
      (normSq_tail_le M hM0 z').trans (div_le_div_of_nonneg_right hC4 (by positivity))
    have hst : Real.sqrt (normSq (tail M z')) ≤ Real.sqrt C₄ / M := by
      refine (Real.sqrt_le_sqrt ht).trans (le_of_eq ?_)
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hM0.le]
    have h0 := Real.sqrt_nonneg (normSq (tail M z'))
    have h1 := Real.sqrt_nonneg (normSq f')
    nlinarith [mul_le_mul_of_nonneg_left hsf' h0]
  have b6 : ‖inner (clip M z') (dd f')‖ ≤ M * (C₉ * Real.sqrt dp) := by
    set v : Pt m → ℂ := fun x => ((1 / M : ℝ) : ℂ) * clip M z' x with hv
    have hcv : clip M z' = fun x => (M : ℂ) * v x := by
      have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
      funext x; simp only [hv]; push_cast; field_simp
    have hz'F : ∀ x y, F x = F y → z' x = z' y := fun x y h => R10b.condExp_congr F z h
    have hvF : ∀ x y, F x = F y → v x = v y := by
      intro x y h; simp only [hv, clip, hz'F x y h]
    have hvb : ∀ x, ‖v x‖ ≤ 1 := by
      intro x
      simp only [hv, clip, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (one_div_pos.2 hM0)]
      split_ifs with h
      · rw [one_div, inv_mul_le_iff₀ hM0, mul_one]; exact h
      · simp
    have hf'F : ∀ x y, F x = F y → f' x = f' y := fun x y h => R10b.condExp_congr F f h
    have := h9 f' v hf'F hvF hf'b hvb
    rw [hcv, R10a.inner_real_smul_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hM0]
    exact mul_le_mul_of_nonneg_left this hM0.le
  -- assemble
  have hre : ∀ c : ℂ, -‖c‖ ≤ c.re := fun c => by
    have := Complex.abs_re_le_norm c; rw [abs_le] at this; exact this.1
  have hsum : (inner z w).re ≥ normSq z - (Real.sqrt X1 + Real.sqrt X2 + 2 * Real.sqrt X3 +
      2 * Real.sqrt X4 + 2 * (Real.sqrt C₄ / M) + M * (C₉ * Real.sqrt dp)) := by
    rw [e1, e2, e3]
    simp only [Complex.add_re, R10a.re_inner_self]
    linarith [hre (inner z (fun x => w x - J Y (labPD Y a s Cs) f x)),
      hre (inner z (fun x => J Y (labP Y a) f x - z x)),
      hre (inner z (dd fun x => f x - f' x)), hre (inner (fun x => z x - z' x) (dd f')),
      hre (inner (clip M z') (dd f')), hre (inner (tail M z') (dd f'))]
  rw [R10a.normSq_sub w z]
  linarith

end R10c

end QueueByStack.Analysis
