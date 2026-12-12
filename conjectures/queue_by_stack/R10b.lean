import conjectures.queue_by_stack.R10a

/-!
Helper for estimate (10) of the sublist estimates of the written proof: facts about the conditional expectation
`condExp W` (it is a function of `W`, preserves sums, is the best `L²` approximation by
functions of `W`, contracts `normFour`, and preserves the bound `1`).
-/

namespace QueueByStack.Analysis

open Finset

variable {m : ℕ}

namespace R10b

variable {ι : Type} [DecidableEq ι]

theorem fibreCard_pos (W : Pt m → ι) (x : Pt m) : 0 < fibreCard W x := by
  unfold fibreCard
  exact Finset.card_pos.2 ⟨x, by simp⟩

theorem fibreCard_congr (W : Pt m → ι) {x y : Pt m} (h : W x = W y) :
    fibreCard W x = fibreCard W y := by
  unfold fibreCard; rw [h]

theorem condExp_congr (W : Pt m → ι) (g : Pt m → ℂ) {x y : Pt m} (h : W x = W y) :
    condExp W g x = condExp W g y := by
  unfold condExp; rw [h, fibreCard_congr W h]

theorem condExp_eq (W : Pt m → ι) (g : Pt m → ℂ) (x : Pt m) :
    condExp W g x = (∑ y ∈ univ.filter (fun y => W y = W x), g y) / (fibreCard W x : ℂ) := by
  unfold condExp; rw [Finset.sum_filter]

/-- Summing fibre averages over all points gives the total sum. -/
theorem sum_fibre {K : Type} [Field K] [CharZero K] (W : Pt m → ι) (h : Pt m → K) :
    ∑ x, (∑ y, if W y = W x then h y else 0) / (fibreCard W x : K) = ∑ y, h y := by
  have e1 : ∀ x, (∑ y, if W y = W x then h y else 0) / (fibreCard W x : K) =
      ∑ y, if W y = W x then h y / (fibreCard W y : K) else 0 := by
    intro x
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rw [fibreCard_congr W hy]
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

theorem sum_condExp (W : Pt m → ι) (g : Pt m → ℂ) : ∑ x, condExp W g x = ∑ x, g x :=
  sum_fibre W g

theorem mul_condExp (W : Pt m → ι) (k g : Pt m → ℂ) (hk : ∀ x y, W x = W y → k x = k y)
    (x : Pt m) : k x * condExp W g x = condExp W (fun y => k y * g y) x := by
  unfold condExp
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · simp only [hk y x hy]
  · simp

/-- `condExp W g` is the best approximation of `g` by functions of `W`. -/
theorem normSq_sub_condExp_le (W : Pt m → ι) (g h : Pt m → ℂ)
    (hh : ∀ x y, W x = W y → h x = h y) :
    normSq (fun x => g x - condExp W g x) ≤ normSq (fun x => g x - h x) := by
  set e : Pt m → ℂ := fun x => g x - condExp W g x with he
  set q : Pt m → ℂ := fun x => condExp W g x - h x with hq
  have hqW : ∀ x y, W x = W y → (starRingEnd ℂ) (q x) = (starRingEnd ℂ) (q y) := by
    intro x y hxy
    simp only [hq, condExp_congr W g hxy, hh x y hxy]
  have hcross : ∑ x, (starRingEnd ℂ) (q x) * e x = 0 := by
    have h1 : ∑ x, (starRingEnd ℂ) (q x) * e x =
        ∑ x, (starRingEnd ℂ) (q x) * g x - ∑ x, (starRingEnd ℂ) (q x) * condExp W g x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [he]; ring
    rw [h1]
    simp_rw [mul_condExp W (fun x => (starRingEnd ℂ) (q x)) g hqW]
    rw [sum_condExp]; ring
  unfold normSq
  refine div_le_div_of_nonneg_right ?_ R10a.two_pow_pos.le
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

/-- If `F` refines `V`, conditioning on `F` approximates at least as well. -/
theorem normSq_sub_condExp_refine {κ : Type} [DecidableEq κ] (F : Pt m → ι) (V : Pt m → κ)
    (hFV : ∀ x y, F x = F y → V x = V y) (g : Pt m → ℂ) :
    normSq (fun x => g x - condExp F g x) ≤ normSq (fun x => g x - condExp V g x) :=
  normSq_sub_condExp_le F g _ fun x y hxy => condExp_congr V g (hFV x y hxy)

theorem norm_condExp_le_one (W : Pt m → ι) (g : Pt m → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) (x : Pt m) :
    ‖condExp W g x‖ ≤ 1 := by
  rw [condExp_eq, norm_div, Complex.norm_natCast]
  have hN : (0 : ℝ) < fibreCard W x := by exact_mod_cast fibreCard_pos W x
  rw [div_le_one hN]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ y ∈ univ.filter (fun y => W y = W x), ‖g y‖
      ≤ ∑ y ∈ univ.filter (fun y => W y = W x), (1 : ℝ) := Finset.sum_le_sum fun y _ => hg y
    _ = fibreCard W x := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl

theorem pow_four_sum_le (s : Finset (Pt m)) (a : Pt m → ℝ) :
    (∑ y ∈ s, a y) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ y ∈ s, a y ^ 4 := by
  have h1 : (∑ y ∈ s, a y) ^ 2 ≤ (s.card : ℝ) * ∑ y ∈ s, a y ^ 2 := sq_sum_le_card_mul_sum_sq
  have h2 : (∑ y ∈ s, a y ^ 2) ^ 2 ≤ (s.card : ℝ) * ∑ y ∈ s, (a y ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ y ∈ s, (a y ^ 2) ^ 2 = ∑ y ∈ s, a y ^ 4 :=
    Finset.sum_congr rfl fun y _ => by ring
  rw [h3] at h2
  have hc : (0 : ℝ) ≤ s.card := by positivity
  have hs0 : 0 ≤ (∑ y ∈ s, a y) ^ 2 := sq_nonneg _
  have hq0 : 0 ≤ ∑ y ∈ s, a y ^ 2 := Finset.sum_nonneg fun y _ => sq_nonneg _
  calc (∑ y ∈ s, a y) ^ 4 = ((∑ y ∈ s, a y) ^ 2) ^ 2 := by ring
    _ ≤ ((s.card : ℝ) * ∑ y ∈ s, a y ^ 2) ^ 2 := pow_le_pow_left₀ hs0 h1 2
    _ = (s.card : ℝ) ^ 2 * (∑ y ∈ s, a y ^ 2) ^ 2 := by ring
    _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ) * ∑ y ∈ s, a y ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (s.card : ℝ) ^ 3 * ∑ y ∈ s, a y ^ 4 := by ring

/-- Jensen: `condExp W` contracts `normFour`. -/
theorem normFour_condExp_le (W : Pt m → ι) (g : Pt m → ℂ) :
    normFour (condExp W g) ≤ normFour g := by
  unfold normFour
  refine div_le_div_of_nonneg_right ?_ R10a.two_pow_pos.le
  have hpt : ∀ x, ‖condExp W g x‖ ^ 4 ≤
      (∑ y, if W y = W x then ‖g y‖ ^ 4 else 0) / (fibreCard W x : ℝ) := by
    intro x
    set s := univ.filter (fun y => W y = W x) with hs
    have hN : (0 : ℝ) < fibreCard W x := by exact_mod_cast fibreCard_pos W x
    have hsc : (s.card : ℝ) = fibreCard W x := rfl
    rw [← Finset.sum_filter, ← hs, condExp_eq, ← hs, norm_div, Complex.norm_natCast, div_pow,
      div_le_div_iff₀ (by positivity) hN]
    have hn : ‖∑ y ∈ s, g y‖ ≤ ∑ y ∈ s, ‖g y‖ := norm_sum_le _ _
    have h4 := pow_four_sum_le s (fun y => ‖g y‖)
    have h5 : ‖∑ y ∈ s, g y‖ ^ 4 ≤ (∑ y ∈ s, ‖g y‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 4
    rw [hsc] at h4
    calc ‖∑ y ∈ s, g y‖ ^ 4 * (fibreCard W x : ℝ)
        ≤ (fibreCard W x : ℝ) ^ 3 * (∑ y ∈ s, ‖g y‖ ^ 4) * (fibreCard W x : ℝ) :=
          mul_le_mul_of_nonneg_right (h5.trans h4) hN.le
      _ = (∑ y ∈ s, ‖g y‖ ^ 4) * (fibreCard W x : ℝ) ^ 4 := by ring
  calc ∑ x, ‖condExp W g x‖ ^ 4
      ≤ ∑ x, (∑ y, if W y = W x then ‖g y‖ ^ 4 else 0) / (fibreCard W x : ℝ) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = ∑ y, ‖g y‖ ^ 4 := sum_fibre W fun y => ‖g y‖ ^ 4

end R10b

end QueueByStack.Analysis
