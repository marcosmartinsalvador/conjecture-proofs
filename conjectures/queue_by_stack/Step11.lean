import conjectures.queue_by_stack.Blueprint
import conjectures.queue_by_stack.JAlgebra

/-!
# Section 4, shared layer 11: algebra of `normSq`, `condExp` and the averages

Elementary facts on the points, used by the rung files.
Some of them also appear in `R10a.lean` and `S3Avg.lean`; they are restated here so that
the files of section 4 depend on few others.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

variable {m : ℕ}

namespace Step11

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- `JBoundedL4` with a named nonnegative constant. -/
def JL4 (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (m : ℕ) (Y : Pt m → ℕ) (ι : Type) [DecidableEq ι] (W : Pt m → ι) (g : Pt m → ℂ),
    Function.Injective Y → normFour (J Y W g) ≤ C * normFour g

private theorem two_pow_pos' : (0 : ℝ) < 2 ^ m := by positivity

private theorem card_pt' : ((Finset.univ : Finset (Pt m)).card : ℝ) = 2 ^ m := by
  rw [Finset.card_univ, ZMod.card]; push_cast; ring

private theorem normFour_nonneg' (g : Pt m → ℂ) : 0 ≤ normFour g := by
  unfold normFour; positivity

theorem exists_JL4 (h : JBoundedL4) : ∃ C, JL4 C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨max C 0, le_max_right _ _, fun m Y ι _ W g hY => ?_⟩
  refine (hC m Y ι W g hY).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (normFour_nonneg' g)

/-! ### `normSq` -/

theorem normSq_nonneg (g : Pt m → ℂ) : 0 ≤ normSq g := by
  unfold normSq; positivity

theorem normSq_add_le (g h : Pt m → ℂ) :
    normSq (fun x => g x + h x) ≤ 2 * normSq g + 2 * normSq h := by
  unfold normSq
  rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) two_pow_pos'.le
  have h1 := norm_add_le (g x) (h x)
  have h2 := norm_nonneg (g x + h x)
  nlinarith [sq_nonneg (‖g x‖ - ‖h x‖)]

theorem normSq_sub_le (g h : Pt m → ℂ) :
    normSq (fun x => g x - h x) ≤ 2 * normSq g + 2 * normSq h := by
  unfold normSq
  rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) two_pow_pos'.le
  have h1 := norm_sub_le (g x) (h x)
  have h2 := norm_nonneg (g x - h x)
  nlinarith [sq_nonneg (‖g x‖ - ‖h x‖)]

theorem normSq_mono (g h : Pt m → ℂ) (hgh : ∀ x, ‖g x‖ ≤ ‖h x‖) : normSq g ≤ normSq h := by
  unfold normSq
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hgh x) 2) two_pow_pos'.le

theorem normSq_le_of_bound (g : Pt m → ℂ) (B : ℝ) (hg : ∀ x, ‖g x‖ ≤ B) :
    normSq g ≤ B ^ 2 := by
  unfold normSq
  rw [div_le_iff₀ two_pow_pos']
  calc ∑ x, ‖g x‖ ^ 2 ≤ ∑ _x : Pt m, B ^ 2 :=
        Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hg x) 2
    _ = B ^ 2 * 2 ^ m := by rw [Finset.sum_const, nsmul_eq_mul, card_pt', mul_comm]

theorem normFour_le_of_bound (g : Pt m → ℂ) (B : ℝ) (hg : ∀ x, ‖g x‖ ≤ B) :
    normFour g ≤ B ^ 4 := by
  unfold normFour
  rw [div_le_iff₀ two_pow_pos']
  calc ∑ x, ‖g x‖ ^ 4 ≤ ∑ _x : Pt m, B ^ 4 :=
        Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hg x) 4
    _ = B ^ 4 * 2 ^ m := by rw [Finset.sum_const, nsmul_eq_mul, card_pt', mul_comm]

private theorem mean_eq' (g : Pt m → ℂ) : mean g = (∑ x, g x) / ((2 ^ m : ℝ) : ℂ) := by
  unfold mean; push_cast; rfl

private theorem re_mean' (g : Pt m → ℂ) : (mean g).re = (∑ x, (g x).re) / 2 ^ m := by
  rw [mean_eq', Complex.div_ofReal_re, Complex.re_sum]

private theorem norm_mean_le' (g : Pt m → ℂ) : ‖mean g‖ ≤ (∑ x, ‖g x‖) / 2 ^ m := by
  rw [mean_eq', norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos two_pow_pos']
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) two_pow_pos'.le

private theorem normSq_sub' (g h : Pt m → ℂ) :
    normSq (fun x => g x - h x) = normSq g + normSq h - 2 * (inner h g).re := by
  unfold normSq inner
  rw [re_mean', ← add_div, mul_div_assoc', ← sub_div, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, mul_comm (g x)]

private theorem norm_inner_le' (g h : Pt m → ℂ) :
    ‖inner g h‖ ≤ Real.sqrt (normSq g) * Real.sqrt (normSq h) := by
  refine (norm_mean_le' _).trans ?_
  have h1 : ∑ x, ‖(starRingEnd ℂ) (g x) * h x‖ = ∑ x, ‖g x‖ * ‖h x‖ := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_conj]
  rw [h1]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖g x‖) (fun x => ‖h x‖)
  have hN := two_pow_pos' (m := m)
  unfold normSq
  rw [Real.sqrt_div' _ hN.le, Real.sqrt_div' _ hN.le, div_mul_div_comm,
    Real.mul_self_sqrt hN.le]
  exact div_le_div_of_nonneg_right h2 hN.le

/-- `‖a‖² ≥ ‖b‖² - 2 ‖b‖ ‖b - a‖`. -/
theorem normSq_ge_sub (a b : Pt m → ℂ) :
    normSq b - 2 * Real.sqrt (normSq b) * Real.sqrt (normSq fun x => b x - a x) ≤ normSq a := by
  have e := normSq_sub' b a
  have ci := norm_inner_le' a b
  have hre : (inner a b).re ≤ ‖inner a b‖ := Complex.re_le_norm _
  set A := Real.sqrt (normSq a) with hA
  set B := Real.sqrt (normSq b) with hB
  set D := Real.sqrt (normSq fun x => b x - a x) with hD
  have hA2 : A ^ 2 = normSq a := Real.sq_sqrt (normSq_nonneg a)
  have hB2 : B ^ 2 = normSq b := Real.sq_sqrt (normSq_nonneg b)
  have hD2 : D ^ 2 = normSq (fun x => b x - a x) := Real.sq_sqrt (normSq_nonneg _)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  -- `D ≥ B - A`
  have hD' : (B - A) ^ 2 ≤ D ^ 2 := by nlinarith
  have hBA : B - A ≤ D := by
    rcases le_or_gt (B - A) 0 with h | h
    · linarith
    · by_contra hc
      have hc' : D < B - A := lt_of_not_ge hc
      nlinarith
  rw [← hA2, ← hB2]
  rcases le_or_gt (B - D) 0 with h | h
  · nlinarith
  · nlinarith

theorem norm_chi_eq (r : ℕ) (x : Pt m) : ‖chi r x‖ = 1 := by
  unfold chi
  have : 2 * Real.pi * Complex.I * ((2 ^ r * x.val : ℕ) : ℂ) / (2 ^ m : ℂ) =
      ((2 * Real.pi * ((2 ^ r * x.val : ℕ) : ℝ) / 2 ^ m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem normSq_chi (r : ℕ) : normSq (chi (m := m) r) = 1 := by
  unfold normSq
  simp only [norm_chi_eq, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_pt', div_self two_pow_pos'.ne']

/-- Cauchy–Schwarz on a set of points, against the `L⁴` norm. -/
theorem strip_sum_le (φ : Pt m → ℂ) (S : Finset (Pt m)) :
    (∑ x ∈ S, ‖φ x‖ ^ 2) / 2 ^ m ≤ Real.sqrt (S.card / 2 ^ m) * Real.sqrt (normFour φ) := by
  have hN := two_pow_pos' (m := m)
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) (fun x => ‖φ x‖ ^ 2)
  have e1 : ∑ x ∈ S, (1 : ℝ) * ‖φ x‖ ^ 2 = ∑ x ∈ S, ‖φ x‖ ^ 2 :=
    Finset.sum_congr rfl fun x _ => one_mul _
  have e2 : ∑ x ∈ S, ((1 : ℝ)) ^ 2 = S.card := by simp
  have e3 : ∑ x ∈ S, (‖φ x‖ ^ 2) ^ 2 = ∑ x ∈ S, ‖φ x‖ ^ 4 :=
    Finset.sum_congr rfl fun x _ => by ring
  rw [e1, e2, e3] at h1
  have h2 : ∑ x ∈ S, ‖φ x‖ ^ 4 ≤ ∑ x, ‖φ x‖ ^ 4 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => by positivity
  have h3 : Real.sqrt (∑ x ∈ S, ‖φ x‖ ^ 4) ≤ Real.sqrt (∑ x, ‖φ x‖ ^ 4) := Real.sqrt_le_sqrt h2
  unfold normFour
  rw [Real.sqrt_div' _ hN.le, Real.sqrt_div' _ hN.le, div_mul_div_comm,
    Real.mul_self_sqrt hN.le]
  refine div_le_div_of_nonneg_right (h1.trans ?_) hN.le
  exact mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)

/-! ### `condExp` -/

theorem fibreCard_pos (W : Pt m → ι) (x : Pt m) : 0 < fibreCard W x := by
  unfold fibreCard
  exact Finset.card_pos.2 ⟨x, by simp⟩

private theorem fibreCard_congr' (W : Pt m → ι) {x y : Pt m} (h : W x = W y) :
    fibreCard W x = fibreCard W y := by
  unfold fibreCard; rw [h]

private theorem condExp_eq' (W : Pt m → ι) (g : Pt m → ℂ) (x : Pt m) :
    condExp W g x = (∑ y ∈ univ.filter (fun y => W y = W x), g y) / (fibreCard W x : ℂ) := by
  unfold condExp; rw [Finset.sum_filter]

/-- Summing fibre averages over all points gives the total sum. -/
private theorem sum_fibre' {K : Type} [Field K] [CharZero K] (W : Pt m → ι) (h : Pt m → K) :
    ∑ x, (∑ y, if W y = W x then h y else 0) / (fibreCard W x : K) = ∑ y, h y := by
  have e1 : ∀ x, (∑ y, if W y = W x then h y else 0) / (fibreCard W x : K) =
      ∑ y, if W y = W x then h y / (fibreCard W y : K) else 0 := by
    intro x
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rw [fibreCard_congr' W hy]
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

private theorem sum_condExp' (W : Pt m → ι) (g : Pt m → ℂ) : ∑ x, condExp W g x = ∑ x, g x :=
  sum_fibre' W g

private theorem mul_condExp' (W : Pt m → ι) (k g : Pt m → ℂ) (hk : ∀ x y, W x = W y → k x = k y)
    (x : Pt m) : k x * condExp W g x = condExp W (fun y => k y * g y) x := by
  unfold condExp
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · simp only [hk y x hy]
  · simp

theorem norm_condExp_le (W : Pt m → ι) (g : Pt m → ℂ) (B : ℝ) (hg : ∀ y, ‖g y‖ ≤ B)
    (x : Pt m) : ‖condExp W g x‖ ≤ B := by
  rw [condExp_eq', norm_div, Complex.norm_natCast]
  have hN : (0 : ℝ) < fibreCard W x := by exact_mod_cast fibreCard_pos W x
  rw [div_le_iff₀ hN]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ y ∈ univ.filter (fun y => W y = W x), ‖g y‖
      ≤ ∑ y ∈ univ.filter (fun y => W y = W x), B := Finset.sum_le_sum fun y _ => hg y
    _ = B * fibreCard W x := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl

theorem condExp_congr (W : Pt m → ι) (g : Pt m → ℂ) {x y : Pt m} (h : W x = W y) :
    condExp W g x = condExp W g y := by
  unfold condExp; rw [h, fibreCard_congr' W h]

theorem condExp_add (W : Pt m → ι) (g h : Pt m → ℂ) (x : Pt m) :
    condExp W (fun y => g y + h y) x = condExp W g x + condExp W h x := by
  unfold condExp
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

theorem condExp_sub (W : Pt m → ι) (g h : Pt m → ℂ) (x : Pt m) :
    condExp W (fun y => g y - h y) x = condExp W g x - condExp W h x := by
  unfold condExp
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

/-- `g - E_W g` sums to zero on every class of `W`. -/
theorem sum_sub_condExp (W : Pt m → ι) (g : Pt m → ℂ) (x : Pt m) :
    ∑ y, (if W y = W x then g y - condExp W g y else 0) = 0 := by
  set k : Pt m → ℂ := fun y => if W y = W x then 1 else 0 with hk
  have hk' : ∀ y y', W y = W y' → k y = k y' := by
    intro y y' hy; simp only [hk, hy]
  have e1 : ∀ y, (if W y = W x then g y - condExp W g y else 0) =
      k y * g y - k y * condExp W g y := by
    intro y; simp only [hk]; split_ifs <;> simp
  simp_rw [e1, mul_condExp' W k g hk']
  rw [Finset.sum_sub_distrib, sum_condExp', sub_self]

/-- Tower property: if `V` refines `U` then `E_U E_V = E_U`. -/
theorem condExp_tower (U : Pt m → ι) (V : Pt m → κ) (hUV : ∀ x y, V x = V y → U x = U y)
    (g : Pt m → ℂ) : condExp U (condExp V g) = condExp U g := by
  funext x
  show (∑ y, if U y = U x then condExp V g y else 0) / (fibreCard U x : ℂ) =
    (∑ y, if U y = U x then g y else 0) / (fibreCard U x : ℂ)
  congr 1
  set k : Pt m → ℂ := fun y => if U y = U x then 1 else 0 with hk
  have hk' : ∀ y y', V y = V y' → k y = k y' := by
    intro y y' hy; simp only [hk, hUV y y' hy]
  have e1 : ∀ y, (if U y = U x then condExp V g y else 0) = k y * condExp V g y := by
    intro y; simp only [hk]; split_ifs <;> simp
  have e2 : ∀ y, (if U y = U x then g y else 0) = k y * g y := by
    intro y; simp only [hk]; split_ifs <;> simp
  simp_rw [e1, e2, mul_condExp' V k g hk']
  exact sum_condExp' V _

/-- Pythagoras for the conditional expectation. -/
theorem normSq_pyth (W : Pt m → ι) (g : Pt m → ℂ) :
    normSq g = normSq (condExp W g) + normSq (fun x => g x - condExp W g x) := by
  set e : Pt m → ℂ := fun x => g x - condExp W g x with he
  set q : Pt m → ℂ := condExp W g with hq
  have hqW : ∀ x y, W x = W y → (starRingEnd ℂ) (q x) = (starRingEnd ℂ) (q y) := by
    intro x y hxy
    simp only [hq, condExp_congr W g hxy]
  have hcross : ∑ x, (starRingEnd ℂ) (q x) * e x = 0 := by
    have h1 : ∑ x, (starRingEnd ℂ) (q x) * e x =
        ∑ x, (starRingEnd ℂ) (q x) * g x - ∑ x, (starRingEnd ℂ) (q x) * condExp W g x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by simp only [he]; ring
    rw [h1]
    simp_rw [mul_condExp' W (fun x => (starRingEnd ℂ) (q x)) g hqW]
    rw [sum_condExp']; ring
  unfold normSq
  rw [← add_div]
  congr 1
  have hpt : ∀ x, ‖g x‖ ^ 2 =
      ‖q x‖ ^ 2 + ‖e x‖ ^ 2 + 2 * ((starRingEnd ℂ) (q x) * e x).re := by
    intro x
    have : g x = q x + e x := by simp only [he, hq]; ring
    rw [this, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    hcross, Complex.zero_re, mul_zero, add_zero]

theorem normSq_sub_condExp_le (W : Pt m → ι) (g : Pt m → ℂ) :
    normSq (fun x => g x - condExp W g x) ≤ normSq g := by
  rw [normSq_pyth W g]
  linarith [normSq_nonneg (condExp W g)]

theorem normSq_condExp_le (W : Pt m → ι) (g : Pt m → ℂ) :
    normSq (condExp W g) ≤ normSq g := by
  rw [normSq_pyth W g]
  linarith [normSq_nonneg (fun x => g x - condExp W g x)]

private theorem fibre_sq (F : Pt m → ι) (φ : Pt m → ℂ) (x : Pt m) :
    ∑ y, (if F y = F x then ‖φ x - φ y‖ ^ 2 else 0) =
      (fibreCard F x : ℝ) * ‖φ x - condExp F φ x‖ ^ 2 +
        ∑ y, (if F y = F x then ‖φ y - condExp F φ y‖ ^ 2 else 0) := by
  set a : ℂ := φ x - condExp F φ x with ha
  set b : Pt m → ℂ := fun y => φ y - condExp F φ y with hb
  have hpt : ∀ y, (if F y = F x then ‖φ x - φ y‖ ^ 2 else 0) =
      (if F y = F x then ‖a‖ ^ 2 else 0) + (if F y = F x then ‖b y‖ ^ 2 else 0) -
        2 * (a * (starRingEnd ℂ) (if F y = F x then b y else 0)).re := by
    intro y
    split_ifs with hc
    · have h1 : φ x - φ y = a - b y := by
        simp only [ha, hb, condExp_congr F φ hc]; ring
      rw [h1, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
    · simp
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    ← Finset.mul_sum, ← map_sum]
  have h0 : ∑ y, (if F y = F x then b y else 0) = 0 := sum_sub_condExp F φ x
  rw [h0, map_zero, mul_zero, Complex.zero_re, mul_zero, sub_zero, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  rfl

/-- The variance on each class, as a sum over pairs. -/
theorem sum_sq_sub_condExp (F : Pt m → ι) (φ : Pt m → ℂ) :
    ∑ x, ‖φ x - condExp F φ x‖ ^ 2 =
      ∑ x, ∑ y, (if F y = F x then ‖φ x - φ y‖ ^ 2 / (2 * fibreCard F x) else 0) := by
  have e1 : ∀ x, ∑ y, (if F y = F x then ‖φ x - φ y‖ ^ 2 / (2 * fibreCard F x) else 0) =
      ‖φ x - condExp F φ x‖ ^ 2 / 2 +
        (∑ y, if F y = F x then ‖φ y - condExp F φ y‖ ^ 2 else 0) / (fibreCard F x : ℝ) / 2 := by
    intro x
    have hN : (0 : ℝ) < fibreCard F x := by exact_mod_cast fibreCard_pos F x
    have h1 : ∑ y, (if F y = F x then ‖φ x - φ y‖ ^ 2 / (2 * fibreCard F x) else 0) =
        (∑ y, if F y = F x then ‖φ x - φ y‖ ^ 2 else 0) / (2 * fibreCard F x) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [h1, fibre_sq]
    field_simp
  simp_rw [e1]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    sum_fibre' F fun y => ‖φ y - condExp F φ y‖ ^ 2]
  ring

/-! ### The averages -/

theorem avgAR_mono_on {φ ψ : ℕ → ℕ → ℝ}
    (h : ∀ a, a ≤ m - Tp m → ∀ ρ, ρ < Lp m ^ 2 →
      φ a (a + Lp m ^ 2 + ρ) ≤ ψ a (a + Lp m ^ 2 + ρ)) :
    avgAR m φ ≤ avgAR m ψ := by
  unfold avgAR
  exact div_le_div_of_nonneg_right (sum_le_sum fun a ha => sum_le_sum fun ρ hρ =>
    h a (by simp at ha; omega) ρ (by simpa using hρ)) (Nat.cast_nonneg _)

theorem avgAR_add (φ ψ : ℕ → ℕ → ℝ) :
    avgAR m (fun a r => φ a r + ψ a r) = avgAR m φ + avgAR m ψ := by
  unfold avgAR
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib

theorem avgAR_const_mul (c : ℝ) (φ : ℕ → ℕ → ℝ) :
    avgAR m (fun a r => c * φ a r) = c * avgAR m φ := by
  unfold avgAR
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

private theorem one_le_Lp' (hm : 1 ≤ m) : 1 ≤ Lp m :=
  Nat.le_findGreatest hm (by simpa using hm)

private theorem avgAR_den_pos (hm : 1 ≤ m) : (0 : ℝ) < (((m - Tp m + 1) * Lp m ^ 2 : ℕ) : ℝ) := by
  have : 0 < Lp m := one_le_Lp' hm
  positivity

theorem avgAR_const (hm : 1 ≤ m) (c : ℝ) : avgAR m (fun _ _ => c) = c := by
  unfold avgAR
  have hN := avgAR_den_pos hm
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [div_eq_iff hN.ne']
  push_cast
  ring

theorem avgAR_nonneg {φ : ℕ → ℕ → ℝ} (h : ∀ a r, 0 ≤ φ a r) : 0 ≤ avgAR m φ := by
  unfold avgAR
  exact div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun ρ _ => h _ _)
    (Nat.cast_nonneg _)

theorem avgAR_sqrt_le (hm : 1 ≤ m) (φ : ℕ → ℕ → ℝ) (hφ : ∀ a r, 0 ≤ φ a r) :
    avgAR m (fun a r => Real.sqrt (φ a r)) ≤ Real.sqrt (avgAR m φ) := by
  apply Real.le_sqrt_of_sq_le
  have hN := avgAR_den_pos hm
  unfold avgAR
  set A := m - Tp m + 1
  set B := Lp m ^ 2
  have hprod : ∀ f : ℕ → ℕ → ℝ, ∑ a ∈ range A, ∑ ρ ∈ range B, f a (a + B + ρ) =
      ∑ p ∈ range A ×ˢ range B, f p.1 (p.1 + B + p.2) := fun f =>
    (Finset.sum_product (range A) (range B) (fun p => f p.1 (p.1 + B + p.2))).symm
  rw [hprod (fun a r => Real.sqrt (φ a r)), hprod φ]
  have hc : ((range A ×ˢ range B).card : ℝ) = ((A * B : ℕ) : ℝ) := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have cs := sq_sum_le_card_mul_sum_sq (s := range A ×ˢ range B)
    (f := fun p => Real.sqrt (φ p.1 (p.1 + B + p.2)))
  have e : ∑ p ∈ range A ×ˢ range B, Real.sqrt (φ p.1 (p.1 + B + p.2)) ^ 2 =
      ∑ p ∈ range A ×ˢ range B, φ p.1 (p.1 + B + p.2) :=
    Finset.sum_congr rfl fun p _ => Real.sq_sqrt (hφ _ _)
  rw [e, hc] at cs
  rw [div_pow, div_le_div_iff₀ (by positivity) hN]
  calc (∑ p ∈ range A ×ˢ range B, Real.sqrt (φ p.1 (p.1 + B + p.2))) ^ 2 * ((A * B : ℕ) : ℝ)
      ≤ ((A * B : ℕ) : ℝ) * (∑ p ∈ range A ×ˢ range B, φ p.1 (p.1 + B + p.2)) *
          ((A * B : ℕ) : ℝ) := mul_le_mul_of_nonneg_right cs hN.le
    _ = (∑ p ∈ range A ×ˢ range B, φ p.1 (p.1 + B + p.2)) * ((A * B : ℕ) : ℝ) ^ 2 := by ring

theorem avgS_mono {φ ψ : Fin (64 * m) → ℝ} (h : ∀ i, φ i ≤ ψ i) : avgS φ ≤ avgS ψ := by
  unfold avgS
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem avgS_add (φ ψ : Fin (64 * m) → ℝ) :
    avgS (fun i => φ i + ψ i) = avgS φ + avgS ψ := by
  unfold avgS; rw [Finset.sum_add_distrib, add_div]

theorem avgS_const_mul (c : ℝ) (φ : Fin (64 * m) → ℝ) :
    avgS (fun i => c * φ i) = c * avgS φ := by
  unfold avgS; rw [← Finset.mul_sum, mul_div_assoc]

theorem avgS_const (hm : 1 ≤ m) (c : ℝ) : avgS (m := m) (fun _ => c) = c := by
  unfold avgS
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (0 : ℝ) < ((64 * m : ℕ) : ℝ) := by
    have : 0 < 64 * m := by omega
    exact_mod_cast this
  rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ this.ne']

theorem avgS_nonneg {φ : Fin (64 * m) → ℝ} (h : ∀ i, 0 ≤ φ i) : 0 ≤ avgS φ := by
  unfold avgS
  exact div_nonneg (Finset.sum_nonneg fun i _ => h i) (by positivity)

end Step11

end

end QueueByStack.Analysis
