import conjectures.queue_by_stack.Endgame

/-!
Helper for estimate (10) of the sublist estimates of the written proof: elementary facts about `inner`, `normSq`
and `normFour` (linearity, Cauchy–Schwarz, the norms of the character `chi r`).
-/

namespace QueueByStack.Analysis

open Finset

variable {m : ℕ}

namespace R10a

theorem two_pow_pos : (0 : ℝ) < 2 ^ m := by positivity

theorem card_pt : ((Finset.univ : Finset (Pt m)).card : ℝ) = 2 ^ m := by
  rw [Finset.card_univ, ZMod.card]; push_cast; ring

theorem mean_eq (g : Pt m → ℂ) : mean g = (∑ x, g x) / ((2 ^ m : ℝ) : ℂ) := by
  unfold mean; push_cast; rfl

theorem re_mean (g : Pt m → ℂ) : (mean g).re = (∑ x, (g x).re) / 2 ^ m := by
  rw [mean_eq, Complex.div_ofReal_re, Complex.re_sum]

theorem norm_mean_le (g : Pt m → ℂ) : ‖mean g‖ ≤ (∑ x, ‖g x‖) / 2 ^ m := by
  rw [mean_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos two_pow_pos]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) two_pow_pos.le

theorem inner_add_right (g h k : Pt m → ℂ) :
    inner g (fun x => h x + k x) = inner g h + inner g k := by
  unfold inner mean
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun x _ => by ring

theorem inner_sub_right (g h k : Pt m → ℂ) :
    inner g (fun x => h x - k x) = inner g h - inner g k := by
  unfold inner mean
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun x _ => by ring

theorem inner_add_left (g h k : Pt m → ℂ) :
    inner (fun x => g x + h x) k = inner g k + inner h k := by
  unfold inner mean
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun x _ => by simp only [map_add]; ring

theorem inner_sub_left (g h k : Pt m → ℂ) :
    inner (fun x => g x - h x) k = inner g k - inner h k := by
  unfold inner mean
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun x _ => by simp only [map_sub]; ring

theorem inner_real_smul_left (c : ℝ) (g h : Pt m → ℂ) :
    inner (fun x => (c : ℂ) * g x) h = (c : ℂ) * inner g h := by
  unfold inner mean
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun x _ => by simp only [map_mul, Complex.conj_ofReal]; ring

theorem normSq_nonneg (g : Pt m → ℂ) : 0 ≤ normSq g := by
  unfold normSq; positivity

theorem normFour_nonneg (g : Pt m → ℂ) : 0 ≤ normFour g := by
  unfold normFour; positivity

theorem re_inner_self (g : Pt m → ℂ) : (inner g g).re = normSq g := by
  unfold inner normSq
  rw [re_mean]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.sq_norm, mul_comm, Complex.mul_conj, Complex.ofReal_re]

theorem normSq_sub (g h : Pt m → ℂ) :
    normSq (fun x => g x - h x) = normSq g + normSq h - 2 * (inner h g).re := by
  unfold normSq inner
  rw [re_mean, ← add_div, mul_div_assoc', ← sub_div, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, mul_comm (g x)]

theorem normSq_sub_comm (g h : Pt m → ℂ) :
    normSq (fun x => g x - h x) = normSq (fun x => h x - g x) := by
  unfold normSq
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [norm_sub_rev]

/-- Cauchy–Schwarz. -/
theorem norm_inner_le (g h : Pt m → ℂ) :
    ‖inner g h‖ ≤ Real.sqrt (normSq g) * Real.sqrt (normSq h) := by
  refine (norm_mean_le _).trans ?_
  have h1 : ∑ x, ‖(starRingEnd ℂ) (g x) * h x‖ = ∑ x, ‖g x‖ * ‖h x‖ := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_conj]
  rw [h1]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖g x‖) (fun x => ‖h x‖)
  have hN := two_pow_pos (m := m)
  unfold normSq
  rw [Real.sqrt_div' _ hN.le, Real.sqrt_div' _ hN.le, div_mul_div_comm,
    Real.mul_self_sqrt hN.le]
  exact div_le_div_of_nonneg_right h2 hN.le

theorem normSq_le_one_of_bound (g : Pt m → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) : normSq g ≤ 1 := by
  unfold normSq
  rw [div_le_one two_pow_pos]
  calc ∑ x, ‖g x‖ ^ 2 ≤ ∑ _x : Pt m, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => by
          have := hg x; have := norm_nonneg (g x); nlinarith
    _ = 2 ^ m := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_pt]

theorem normSq_chi (r : ℕ) : normSq (chi (m := m) r) = 1 := by
  unfold normSq
  simp only [norm_chi, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_pt, div_self two_pow_pos.ne']

theorem normFour_chi (r : ℕ) : normFour (chi (m := m) r) = 1 := by
  unfold normFour
  simp only [norm_chi, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_pt, div_self two_pow_pos.ne']

/-- `|⟨g, J_W₁ u - J_W₂ u⟩| ≤ 2 ‖g‖ ‖u‖` for two contractions. -/
theorem norm_inner_Jdiff_le {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (Y : Pt m → ℕ)
    (W₁ : Pt m → ι) (W₂ : Pt m → κ) (g u : Pt m → ℂ)
    (h₁ : normSq (J Y W₁ u) ≤ normSq u) (h₂ : normSq (J Y W₂ u) ≤ normSq u) :
    ‖inner g (fun x => J Y W₁ u x - J Y W₂ u x)‖ ≤
      2 * Real.sqrt (normSq g) * Real.sqrt (normSq u) := by
  rw [inner_sub_right]
  refine (norm_sub_le _ _).trans ?_
  have hs1 : Real.sqrt (normSq (J Y W₁ u)) ≤ Real.sqrt (normSq u) := Real.sqrt_le_sqrt h₁
  have hs2 : Real.sqrt (normSq (J Y W₂ u)) ≤ Real.sqrt (normSq u) := Real.sqrt_le_sqrt h₂
  have hg := Real.sqrt_nonneg (normSq g)
  have e1 := norm_inner_le g (J Y W₁ u)
  have e2 := norm_inner_le g (J Y W₂ u)
  nlinarith [mul_le_mul_of_nonneg_left hs1 hg, mul_le_mul_of_nonneg_left hs2 hg]

/-- `2 √x ≤ δ + x / δ`. -/
theorem two_sqrt_le (x δ : ℝ) (hx : 0 ≤ x) (hδ : 0 < δ) :
    2 * Real.sqrt x ≤ δ + x / δ := by
  have hs := Real.sq_sqrt hx
  have h0 := Real.sqrt_nonneg x
  have : δ + x / δ = (δ ^ 2 + x) / δ := by field_simp
  rw [this, le_div_iff₀ hδ]
  nlinarith [sq_nonneg (Real.sqrt x - δ)]

end R10a

end QueueByStack.Analysis
