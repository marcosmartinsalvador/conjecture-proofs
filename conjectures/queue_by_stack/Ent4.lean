import conjectures.queue_by_stack.Ent3

/-!
# Entropy toolkit, part 4: conditional expectation on `Pt m`

Facts about `condExp` (the fibre mean) and `normSq` (the mean square):
contraction, monotonicity of `‖E_W g‖` under refinement, best approximation, and the bound of
`E_{U,D} g - E_U g` by `tvAt` for a function `g` of `F`.
-/

namespace QueueByStack.Analysis

open Finset Ent1 Ent2 Ent3

noncomputable section

namespace Ent4

variable {m : ℕ}

variable {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

private theorem two_pow_pos' : (0 : ℝ) < 2 ^ m := by positivity

private theorem condExp_eq' (W : Pt m → α) (g : Pt m → ℂ) (x : Pt m) :
    condExp W g x = (∑ y ∈ univ.filter (fun y => W y = W x), g y) / (fibreCard W x : ℂ) := by
  unfold condExp; rw [Finset.sum_filter]

/-- Summing fibre averages over all points gives the total sum. -/
private theorem sum_fibre' {K : Type} [Field K] [CharZero K] (W : Pt m → α) (h : Pt m → K) :
    ∑ x, (∑ y, if W y = W x then h y else 0) / (fibreCard W x : K) = ∑ y, h y := by
  have e1 : ∀ x, (∑ y, if W y = W x then h y else 0) / (fibreCard W x : K) =
      ∑ y, if W y = W x then h y / (fibreCard W y : K) else 0 := by
    intro x
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rw [fibreCard_eq_of_eq W hy]
    · simp
  simp_rw [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (univ.filter fun x => W y = W x).card = fibreCard W y := by
    unfold fibreCard; congr 1; ext x; simp [eq_comm]
  rw [hc]
  have hp : (fibreCard W y : K) ≠ 0 := by exact_mod_cast (fibreCard_pos W y).ne'
  field_simp

private theorem sum_condExp' (W : Pt m → α) (g : Pt m → ℂ) :
    ∑ x, condExp W g x = ∑ x, g x :=
  sum_fibre' W g

private theorem mul_condExp' (W : Pt m → α) (k g : Pt m → ℂ)
    (hk : ∀ x y, W x = W y → k x = k y) (x : Pt m) :
    k x * condExp W g x = condExp W (fun y => k y * g y) x := by
  unfold condExp
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · simp only [hk y x hy]
  · simp

theorem normSq_nonneg (g : Pt m → ℂ) : 0 ≤ normSq g := by
  unfold normSq; positivity

/-- A pointwise bound gives a bound on the mean square. -/
theorem normSq_le_of_le (g : Pt m → ℂ) (b : Pt m → ℝ) (h : ∀ x, ‖g x‖ ^ 2 ≤ b x) :
    normSq g ≤ (∑ x, b x) / 2 ^ m := by
  unfold normSq
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) two_pow_pos'.le

theorem normSq_add4_le (g₁ g₂ g₃ g₄ : Pt m → ℂ) :
    normSq (fun x => g₁ x + g₂ x + g₃ x + g₄ x) ≤
      4 * (normSq g₁ + normSq g₂ + normSq g₃ + normSq g₄) := by
  have hpt : ∀ x, ‖g₁ x + g₂ x + g₃ x + g₄ x‖ ^ 2 ≤
      4 * (‖g₁ x‖ ^ 2 + ‖g₂ x‖ ^ 2 + ‖g₃ x‖ ^ 2 + ‖g₄ x‖ ^ 2) := by
    intro x
    have h1 : ‖g₁ x + g₂ x + g₃ x + g₄ x‖ ≤ ‖g₁ x‖ + ‖g₂ x‖ + ‖g₃ x‖ + ‖g₄ x‖ := by
      refine (norm_add_le _ _).trans ?_
      gcongr
      refine (norm_add_le _ _).trans ?_
      gcongr
      exact norm_add_le _ _
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖g₁ x‖ - ‖g₂ x‖), sq_nonneg (‖g₁ x‖ - ‖g₃ x‖),
      sq_nonneg (‖g₁ x‖ - ‖g₄ x‖), sq_nonneg (‖g₂ x‖ - ‖g₃ x‖),
      sq_nonneg (‖g₂ x‖ - ‖g₄ x‖), sq_nonneg (‖g₃ x‖ - ‖g₄ x‖)]
  refine (normSq_le_of_le _ _ hpt).trans (le_of_eq ?_)
  unfold normSq
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

theorem condExp_eq_of_eq (W : Pt m → α) (g : Pt m → ℂ) {x y : Pt m} (h : W x = W y) :
    condExp W g x = condExp W g y := by
  unfold condExp; rw [h, fibreCard_eq_of_eq W h]

theorem condExp_sub (W : Pt m → α) (g h : Pt m → ℂ) (x : Pt m) :
    condExp W (fun y => g y - h y) x = condExp W g x - condExp W h x := by
  unfold condExp
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem norm_condExp_le (W : Pt m → α) (g : Pt m → ℂ) (b : ℝ) (h : ∀ x, ‖g x‖ ≤ b) (x : Pt m) :
    ‖condExp W g x‖ ≤ b := by
  rw [condExp_eq', norm_div, Complex.norm_natCast]
  have hN : (0 : ℝ) < fibreCard W x := by exact_mod_cast fibreCard_pos W x
  rw [div_le_iff₀ hN]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ y ∈ univ.filter (fun y => W y = W x), ‖g y‖
      ≤ ∑ y ∈ univ.filter (fun y => W y = W x), b := Finset.sum_le_sum fun y _ => h y
    _ = b * fibreCard W x := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

/-- Contraction (Cauchy–Schwarz on each fibre). -/
private theorem contraction (W : Pt m → α) (g : Pt m → ℂ) :
    normSq (condExp W g) ≤ normSq g := by
  unfold normSq
  refine div_le_div_of_nonneg_right ?_ two_pow_pos'.le
  have hpt : ∀ x, ‖condExp W g x‖ ^ 2 ≤
      (∑ y, if W y = W x then ‖g y‖ ^ 2 else 0) / (fibreCard W x : ℝ) := by
    intro x
    set s := univ.filter (fun y => W y = W x) with hs
    have hN : (0 : ℝ) < fibreCard W x := by exact_mod_cast fibreCard_pos W x
    have hsc : (s.card : ℝ) = fibreCard W x := rfl
    rw [← Finset.sum_filter, ← hs, condExp_eq', ← hs, norm_div, Complex.norm_natCast, div_pow,
      div_le_div_iff₀ (by positivity) hN]
    have hn : ‖∑ y ∈ s, g y‖ ≤ ∑ y ∈ s, ‖g y‖ := norm_sum_le _ _
    have h4 : (∑ y ∈ s, ‖g y‖) ^ 2 ≤ (s.card : ℝ) * ∑ y ∈ s, ‖g y‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h5 : ‖∑ y ∈ s, g y‖ ^ 2 ≤ (∑ y ∈ s, ‖g y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [hsc] at h4
    calc ‖∑ y ∈ s, g y‖ ^ 2 * (fibreCard W x : ℝ)
        ≤ (fibreCard W x : ℝ) * (∑ y ∈ s, ‖g y‖ ^ 2) * (fibreCard W x : ℝ) :=
          mul_le_mul_of_nonneg_right (h5.trans h4) hN.le
      _ = (∑ y ∈ s, ‖g y‖ ^ 2) * (fibreCard W x : ℝ) ^ 2 := by ring
  calc ∑ x, ‖condExp W g x‖ ^ 2
      ≤ ∑ x, (∑ y, if W y = W x then ‖g y‖ ^ 2 else 0) / (fibreCard W x : ℝ) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ y, ‖g y‖ ^ 2 := sum_fibre' W fun y => ‖g y‖ ^ 2

/-- Tower property: `E_W (E_{W'} g) = E_W g` when `W'` refines `W`. -/
private theorem condExp_tower (W : Pt m → α) (W' : Pt m → β) (g : Pt m → ℂ)
    (h : ∀ x y, W' x = W' y → W x = W y) (x : Pt m) :
    condExp W (condExp W' g) x = condExp W g x := by
  show (∑ y, if W y = W x then condExp W' g y else 0) / (fibreCard W x : ℂ) =
    (∑ y, if W y = W x then g y else 0) / (fibreCard W x : ℂ)
  congr 1
  set k : Pt m → ℂ := fun y => if W y = W x then 1 else 0 with hk
  have hk' : ∀ y y', W' y = W' y' → k y = k y' := by
    intro y y' hy; simp only [hk, h y y' hy]
  have e1 : ∀ y, (if W y = W x then condExp W' g y else 0) = k y * condExp W' g y := by
    intro y; simp only [hk]; split_ifs <;> simp
  have e2 : ∀ y, (if W y = W x then g y else 0) = k y * g y := by
    intro y; simp only [hk]; split_ifs <;> simp
  simp_rw [e1, e2, mul_condExp' W' k g hk']
  exact sum_condExp' W' _

/-- `‖E_W g‖ ≤ ‖E_{W'} g‖` when `W'` refines `W`. -/
theorem normSq_condExp_le_of_refine (W : Pt m → α) (W' : Pt m → β) (g : Pt m → ℂ)
    (h : ∀ x y, W' x = W' y → W x = W y) : normSq (condExp W g) ≤ normSq (condExp W' g) := by
  have : condExp W g = condExp W (condExp W' g) := funext fun x => (condExp_tower W W' g h x).symm
  rw [this]
  exact contraction W _

/-- Contraction: `‖E_W g‖ ≤ ‖g‖`. -/
theorem normSq_condExp_le (W : Pt m → α) (g : Pt m → ℂ) : normSq (condExp W g) ≤ normSq g :=
  contraction W g

/-- Conditional expectation is the best approximation by functions of `V`. -/
theorem normSq_sub_condExp_le (V : Pt m → α) (g h : Pt m → ℂ)
    (hh : ∀ x y, V x = V y → h x = h y) :
    normSq (fun x => g x - condExp V g x) ≤ normSq (fun x => g x - h x) := by
  set e : Pt m → ℂ := fun x => g x - condExp V g x with he
  set q : Pt m → ℂ := fun x => condExp V g x - h x with hq
  have hqV : ∀ x y, V x = V y → (starRingEnd ℂ) (q x) = (starRingEnd ℂ) (q y) := by
    intro x y hxy
    simp only [hq, condExp_eq_of_eq V g hxy, hh x y hxy]
  have hcross : ∑ x, (starRingEnd ℂ) (q x) * e x = 0 := by
    have h1 : ∑ x, (starRingEnd ℂ) (q x) * e x =
        ∑ x, (starRingEnd ℂ) (q x) * g x - ∑ x, (starRingEnd ℂ) (q x) * condExp V g x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [he]; ring
    rw [h1]
    simp_rw [mul_condExp' V (fun x => (starRingEnd ℂ) (q x)) g hqV]
    rw [sum_condExp']; ring
  unfold normSq
  refine div_le_div_of_nonneg_right ?_ two_pow_pos'.le
  have hpt : ∀ x, ‖g x - h x‖ ^ 2 =
      ‖e x‖ ^ 2 + ‖q x‖ ^ 2 + 2 * ((starRingEnd ℂ) (q x) * e x).re := by
    intro x
    have : g x - h x = e x + q x := by simp only [he, hq]; ring
    rw [this, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add,
      mul_comm (e x)]
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    hcross, Complex.zero_re, mul_zero, add_zero]
  have : 0 ≤ ∑ x, ‖q x‖ ^ 2 := by positivity
  linarith

/-- The fibre mean of a function `G ∘ F` of `F`, grouped by the value of `F`. -/
private theorem condExp_eq_sum_cprob {δ : Type} [DecidableEq δ] (Z : Pt m → δ) (F : Pt m → γ)
    (g : Pt m → ℂ) (G : γ → ℂ) (hG : ∀ y, g y = G (F y)) (x : Pt m) :
    condExp Z g x = ∑ φ ∈ univ.image F, ((cprob F Z φ x : ℝ) : ℂ) * G φ := by
  rw [condExp_eq', ← Finset.sum_fiberwise_of_maps_to (g := F) (t := univ.image F)
    (fun y _ => mem_image_of_mem F (mem_univ y)), Finset.sum_div]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hc : ∀ y ∈ (univ.filter fun y => Z y = Z x).filter (fun y => F y = φ), g y = G φ := by
    intro y hy; rw [hG, (mem_filter.1 hy).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, filter_filter]
  unfold cprob
  have hf : (univ.filter fun y => Z y = Z x ∧ F y = φ) =
      univ.filter fun y => F y = φ ∧ Z y = Z x := by
    ext y; simp [and_comm]
  rw [hf]
  push_cast
  ring

/-- For a function `g` of `F` bounded by `1`, the change of the fibre mean from `U` to
`(U, D)` is bounded by the total variation between the laws of `F`. -/
theorem norm_condExp_pr_sub_le (U : Pt m → α) (D : Pt m → β) (F : Pt m → γ) (g : Pt m → ℂ)
    (hg : ∀ x y, F x = F y → g x = g y) (hg1 : ∀ x, ‖g x‖ ≤ 1) (x : Pt m) :
    ‖condExp (pr U D) g x - condExp U g x‖ ≤ tvAt F (pr U D) U x := by
  classical
  let G : γ → ℂ := fun φ => if h : ∃ y, F y = φ then g (Classical.choose h) else 0
  have hG : ∀ y, g y = G (F y) := by
    intro y
    have h : ∃ z, F z = F y := ⟨y, rfl⟩
    simp only [G, h, ↓reduceDIte]
    exact hg _ _ (Classical.choose_spec h).symm
  have hG1 : ∀ φ, ‖G φ‖ ≤ 1 := by
    intro φ
    simp only [G]
    split_ifs
    · exact hg1 _
    · simp
  rw [condExp_eq_sum_cprob (pr U D) F g G hG, condExp_eq_sum_cprob U F g G hG,
    ← Finset.sum_sub_distrib]
  unfold tvAt
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun φ _ => ?_)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  calc |cprob F (pr U D) φ x - cprob F U φ x| * ‖G φ‖
      ≤ |cprob F (pr U D) φ x - cprob F U φ x| * 1 :=
        mul_le_mul_of_nonneg_left (hG1 φ) (abs_nonneg _)
    _ = _ := mul_one _

/-- Averaged form of `norm_condExp_pr_sub_le` with Pinsker. -/
theorem normSq_condExp_pr_sub_le (U : Pt m → α) (D : Pt m → β) (F : Pt m → γ) (g : Pt m → ℂ)
    (hg : ∀ x y, F x = F y → g x = g y) (hg1 : ∀ x, ‖g x‖ ≤ 1) :
    normSq (fun x => condExp (pr U D) g x - condExp U g x) ≤
      4 * Real.log 2 * (condEnt F U - condEnt F (pr U D)) := by
  refine (normSq_le_of_le _ (fun x => tvAt F (pr U D) U x ^ 2) fun x =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_condExp_pr_sub_le U D F g hg hg1 x) 2).trans ?_
  refine sum_tvAt_sq_le F (pr U D) U fun x y h => ?_
  simp only [pr, Prod.mk.injEq] at h
  exact h.1

end Ent4

end

end QueueByStack.Analysis
