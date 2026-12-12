import conjectures.queue_by_stack.Blueprint

/-!
# Entropy toolkit, part 1: definitions and the counting identities

Everything is on the finite uniform space `Pt m`. A *labelling* is any function
`W : Pt m → α` with decidable equality on `α`; only its partition into fibres matters.

* `ent W`        : the entropy of `W` in bits, `E_x log₂ (2^m / |fibre of x|)`.
* `condEnt W Z`  : `H(W | Z) := H(W, Z) - H(Z)` (so the chain rule is the definition).
* `cprob W Z w x`: the conditional probability that `W = w` on the `Z`-fibre of `x`.
* `tvAt W Z Z' x`: the `ℓ¹` distance between the laws of `W` on the `Z`-fibre and on the
  `Z'`-fibre of `x`.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

namespace Ent1

variable {m : ℕ}

/-- The pair labelling `x ↦ (W x, Z x)`. -/
def pr {α β : Type} (W : Pt m → α) (Z : Pt m → β) : Pt m → α × β := fun x => (W x, Z x)

/-- Entropy in bits of a labelling for the uniform measure on `Pt m`. -/
def ent {α : Type} [DecidableEq α] (W : Pt m → α) : ℝ :=
  (∑ x, Real.logb 2 ((2 ^ m : ℝ) / (fibreCard W x : ℝ))) / 2 ^ m

/-- Conditional entropy `H(W | Z) = H(W, Z) - H(Z)`, in bits. -/
def condEnt {α β : Type} [DecidableEq α] [DecidableEq β] (W : Pt m → α) (Z : Pt m → β) : ℝ :=
  ent (pr W Z) - ent Z

/-- `P(W = w | Z = Z x)`. -/
def cprob {α β : Type} [DecidableEq α] [DecidableEq β] (W : Pt m → α) (Z : Pt m → β) (w : α)
    (x : Pt m) : ℝ :=
  ((univ.filter fun y => W y = w ∧ Z y = Z x).card : ℝ) / (fibreCard Z x : ℝ)

/-- `ℓ¹` distance between the law of `W` given `Z = Z x` and given `Z' = Z' x`. -/
def tvAt {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] (W : Pt m → α)
    (Z : Pt m → β) (Z' : Pt m → γ) (x : Pt m) : ℝ :=
  ∑ w ∈ univ.image W, |cprob W Z w x - cprob W Z' w x|

variable {α β γ δ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-! ## Counting -/

theorem card_univ_Pt : (univ : Finset (Pt m)).card = 2 ^ m := by
  rw [Finset.card_univ, ZMod.card]

theorem fibreCard_pos (W : Pt m → α) (x : Pt m) : 0 < fibreCard W x := by
  unfold fibreCard
  exact Finset.card_pos.mpr ⟨x, by simp⟩

theorem fibreCard_le (W : Pt m → α) (x : Pt m) : fibreCard W x ≤ 2 ^ m := by
  unfold fibreCard
  exact (card_filter_le _ _).trans card_univ_Pt.le

/-- `fibreCard` is constant on fibres. -/
theorem fibreCard_eq_of_eq (W : Pt m → α) {x y : Pt m} (h : W x = W y) :
    fibreCard W x = fibreCard W y := by
  unfold fibreCard
  rw [h]

/-- Two labellings with the same partition have the same fibre sizes. -/
theorem fibreCard_congr (W : Pt m → α) (W' : Pt m → β)
    (h : ∀ x y, W x = W y ↔ W' x = W' y) : fibreCard W = fibreCard W' := by
  funext x
  unfold fibreCard
  congr 1
  ext y
  simp [h y x]

theorem fibreCard_pr (W : Pt m → α) (Z : Pt m → β) (x : Pt m) :
    fibreCard (pr W Z) x = (univ.filter fun y => W y = W x ∧ Z y = Z x).card := by
  unfold fibreCard pr
  simp only [Prod.mk.injEq]

/-- The tower identity: averaging over fibres first does not change a sum. -/
theorem sum_fibre_div (W : Pt m → α) (g : Pt m → ℝ) :
    ∑ x, (∑ y ∈ univ.filter (fun y => W y = W x), g y) / (fibreCard W x : ℝ) = ∑ x, g x := by
  have hn : ∀ x, (fibreCard W x : ℝ) ≠ 0 := fun x => by
    exact_mod_cast (fibreCard_pos W x).ne'
  calc ∑ x, (∑ y ∈ univ.filter (fun y => W y = W x), g y) / (fibreCard W x : ℝ)
      = ∑ x, ∑ y, if W y = W x then g y / (fibreCard W y : ℝ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_filter, sum_div]
        refine sum_congr rfl fun y _ => ?_
        split_ifs with h
        · rw [fibreCard_eq_of_eq W h]
        · simp
    _ = ∑ y, ∑ x, if W y = W x then g y / (fibreCard W y : ℝ) else 0 := sum_comm
    _ = ∑ y, g y := by
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have : (univ.filter fun x => W y = W x).card = fibreCard W y := by
          unfold fibreCard; congr 1; ext; simp [eq_comm]
        rw [this]
        field_simp [hn y]

/-- Pointwise regrouping: a `cprob`-weighted sum is a fibre average. -/
theorem sum_cprob_mul (W : Pt m → α) (Z : Pt m → β) (k : α → ℝ) (x : Pt m) :
    ∑ w ∈ univ.image W, cprob W Z w x * k w
      = (∑ y ∈ univ.filter (fun y => Z y = Z x), k (W y)) / (fibreCard Z x : ℝ) := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun y => Z y = Z x)) (t := univ.image W)
    (g := W) (fun y _ => mem_image_of_mem W (mem_univ y)), sum_div]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_congr rfl (fun y hy => show k (W y) = k w by rw [(mem_filter.1 hy).2]), sum_const,
    nsmul_eq_mul, filter_filter]
  unfold cprob
  rw [filter_congr (fun y _ => and_comm (a := Z y = Z x))]
  ring

/-- Regrouping a sum by the value of `W` on `Z`-fibres. `h x` must depend on `x` only
through `Z x`. -/
theorem sum_eq_sum_cprob (W : Pt m → α) (Z : Pt m → β) (h : Pt m → α → ℝ)
    (hh : ∀ x y, Z x = Z y → h x = h y) :
    ∑ x, h x (W x) = ∑ x, ∑ w ∈ univ.image W, cprob W Z w x * h x w := by
  have key : ∀ x, ∑ w ∈ univ.image W, cprob W Z w x * h x w
      = (∑ y ∈ univ.filter (fun y => Z y = Z x), h y (W y)) / (fibreCard Z x : ℝ) := by
    intro x
    rw [sum_cprob_mul W Z (h x) x]
    congr 1
    exact sum_congr rfl fun y hy => by rw [hh y x (mem_filter.1 hy).2]
  rw [sum_congr rfl fun x _ => key x]
  exact (sum_fibre_div Z (fun y => h y (W y))).symm

theorem cprob_nonneg (W : Pt m → α) (Z : Pt m → β) (w : α) (x : Pt m) :
    0 ≤ cprob W Z w x := by
  unfold cprob
  positivity

theorem sum_cprob (W : Pt m → α) (Z : Pt m → β) (x : Pt m) :
    ∑ w ∈ univ.image W, cprob W Z w x = 1 := by
  have h := sum_cprob_mul W Z (fun _ => 1) x
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  rw [h]
  have : (univ.filter fun y => Z y = Z x).card = fibreCard Z x := rfl
  rw [this]
  exact div_self (by exact_mod_cast (fibreCard_pos Z x).ne')

theorem cprob_self_pos (W : Pt m → α) (Z : Pt m → β) (x : Pt m) : 0 < cprob W Z (W x) x := by
  unfold cprob
  apply div_pos
  · exact_mod_cast Finset.card_pos.mpr ⟨x, by simp⟩
  · exact_mod_cast fibreCard_pos Z x

/-! ## Entropy: congruence, pointwise formula, nonnegativity -/

theorem ent_congr (W : Pt m → α) (W' : Pt m → β) (h : ∀ x y, W x = W y ↔ W' x = W' y) :
    ent W = ent W' := by
  unfold ent
  rw [fibreCard_congr W W' h]

theorem condEnt_congr (W : Pt m → α) (W' : Pt m → β) (Z : Pt m → γ) (Z' : Pt m → δ)
    (hW : ∀ x y, W x = W y ↔ W' x = W' y) (hZ : ∀ x y, Z x = Z y ↔ Z' x = Z' y) :
    condEnt W Z = condEnt W' Z' := by
  unfold condEnt
  rw [ent_congr Z Z' hZ, ent_congr (pr W Z) (pr W' Z')]
  intro x y
  simp only [pr, Prod.mk.injEq, hW x y, hZ x y]

/-- The usual pointwise formula `H(W | Z) = E_x log₂ (|Z-fibre| / |(W,Z)-fibre|)`. -/
theorem condEnt_eq_sum (W : Pt m → α) (Z : Pt m → β) :
    condEnt W Z =
      (∑ x, Real.logb 2 ((fibreCard Z x : ℝ) / (fibreCard (pr W Z) x : ℝ))) / 2 ^ m := by
  unfold condEnt ent
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  have h1 : (fibreCard Z x : ℝ) ≠ 0 := by exact_mod_cast (fibreCard_pos Z x).ne'
  have h2 : (fibreCard (pr W Z) x : ℝ) ≠ 0 := by exact_mod_cast (fibreCard_pos (pr W Z) x).ne'
  have h3 : (2 ^ m : ℝ) ≠ 0 := by positivity
  rw [Real.logb_div h3 h1, Real.logb_div h3 h2, Real.logb_div h1 h2]
  ring

theorem fibreCard_pr_le (W : Pt m → α) (Z : Pt m → β) (x : Pt m) :
    fibreCard (pr W Z) x ≤ fibreCard Z x := by
  rw [fibreCard_pr]
  unfold fibreCard
  exact card_le_card fun y hy => by simp only [mem_filter] at hy ⊢; exact ⟨hy.1, hy.2.2⟩

theorem condEnt_nonneg (W : Pt m → α) (Z : Pt m → β) : 0 ≤ condEnt W Z := by
  rw [condEnt_eq_sum]
  apply div_nonneg _ (by positivity)
  refine sum_nonneg fun x _ => Real.logb_nonneg one_lt_two ?_
  rw [one_le_div (by exact_mod_cast fibreCard_pos (pr W Z) x)]
  exact_mod_cast fibreCard_pr_le W Z x

/-- If `W` is a function of `Z` then `H(W | Z) = 0`. -/
theorem condEnt_eq_zero (W : Pt m → α) (Z : Pt m → β) (h : ∀ x y, Z x = Z y → W x = W y) :
    condEnt W Z = 0 := by
  rw [condEnt_eq_sum]
  have e : ∀ x, fibreCard (pr W Z) x = fibreCard Z x := by
    intro x
    rw [fibreCard_pr]
    unfold fibreCard
    congr 1
    ext y
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hz => h y x hz
  simp only [e]
  rw [sum_eq_zero fun x _ => by
    rw [div_self (by exact_mod_cast (fibreCard_pos Z x).ne'), Real.logb_one]]
  simp

/-- Chain rule: `H(A, B | Z) = H(A | Z) + H(B | A, Z)`. -/
theorem condEnt_pr (A : Pt m → α) (B : Pt m → β) (Z : Pt m → γ) :
    condEnt (pr A B) Z = condEnt A Z + condEnt B (pr A Z) := by
  unfold condEnt
  have : ent (pr (pr A B) Z) = ent (pr B (pr A Z)) := by
    apply ent_congr
    intro x y
    simp only [pr, Prod.mk.injEq]
    tauto
  rw [this]
  ring

/-- Symmetry of conditional mutual information:
`H(A | G) - H(A | G, B) = H(B | G) - H(B | G, A)`. -/
theorem condEnt_sub_symm (A : Pt m → α) (B : Pt m → β) (G : Pt m → γ) :
    condEnt A G - condEnt A (pr G B) = condEnt B G - condEnt B (pr G A) := by
  unfold condEnt
  have h1 : ent (pr A G) = ent (pr G A) := by
    apply ent_congr; intro x y; simp only [pr, Prod.mk.injEq]; tauto
  have h2 : ent (pr G B) = ent (pr B G) := by
    apply ent_congr; intro x y; simp only [pr, Prod.mk.injEq]; tauto
  have h3 : ent (pr A (pr G B)) = ent (pr B (pr G A)) := by
    apply ent_congr; intro x y; simp only [pr, Prod.mk.injEq]; tauto
  rw [h1, h2, h3]
  ring

/-- `H(W | Z) ≤ H(W' | Z)` when `W` is a function of `(W', Z)`. -/
theorem condEnt_mono_left (W : Pt m → α) (W' : Pt m → β) (Z : Pt m → γ)
    (h : ∀ x y, W' x = W' y → Z x = Z y → W x = W y) : condEnt W Z ≤ condEnt W' Z := by
  have e1 : condEnt (pr W' W) Z = condEnt (pr W W') Z := by
    apply condEnt_congr _ _ Z Z _ (fun _ _ => Iff.rfl)
    intro x y; simp only [pr, Prod.mk.injEq]; tauto
  have e2 : condEnt W (pr W' Z) = 0 := by
    apply condEnt_eq_zero
    intro x y hxy
    simp only [pr, Prod.mk.injEq] at hxy
    exact h x y hxy.1 hxy.2
  have c1 := condEnt_pr W' W Z
  have c2 := condEnt_pr W W' Z
  have n := condEnt_nonneg W' (pr W Z)
  linarith

end Ent1

end

end QueueByStack.Analysis
