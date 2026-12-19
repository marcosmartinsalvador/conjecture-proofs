import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
namespace Packets

open Finset Real

def copies (D : ℕ) := 16*D^3
def draws (D : ℕ) := (4*D-1)*copies D
abbrev Slots (D : ℕ) := Fin (copies D) ⊕ Fin (draws D)
abbrev Pool (D : ℕ) := Slots D ⊕ Slots D
def rate (D : ℕ) : ℝ := 1/(4*(D:ℝ))
def beta (D : ℕ) : ℝ := 1-2*rate D
def err (D : ℕ) : ℝ := 4*(D:ℝ)^2

variable {D : ℕ}

theorem enough (hD : 1 ≤ D) : copies D ≤ draws D := by
  unfold draws
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem slots (hD : 1 ≤ D) : Fintype.card (Slots D) = 64*D^4 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, draws]
  rw [← one_add_mul, Nat.add_sub_cancel' (show 1 ≤ 4*D by omega)]
  unfold copies
  ring

theorem rate_pos (hD : 1 ≤ D) : 0 < rate D := by
  unfold rate
  positivity

theorem rate_id (hD : 1 ≤ D) : 4*(D:ℝ)*rate D = 1 := by
  unfold rate
  have : (0:ℝ) < D := by exact_mod_cast hD
  field_simp

theorem beta_bounds (hD : 1 ≤ D) : 0 ≤ beta D ∧ beta D ≤ 1 := by
  have h : (1:ℝ) ≤ D := by exact_mod_cast hD
  have := rate_pos hD
  have := rate_id hD
  unfold beta
  constructor <;> nlinarith

private theorem scale (hD : 1 ≤ D) :
    (draws D : ℝ) = (1-rate D)*(Fintype.card (Pool D) : ℝ)/2 := by
  rw [Fintype.card_sum, slots hD]
  unfold draws copies
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 4*D)]
  push_cast
  linear_combination 16*(D:ℝ)^3 * rate_id hD

private theorem mgf {I : Type} [Fintype I] (hn : 0 < Fintype.card I)
    (s : ℕ) (f : I → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (t : ℝ) (ht : 0 < t) (b : ℝ)
    (hb : b ≤ t*(1-t)*(∑ i, f i)*s / (Fintype.card I : ℝ)) :
    ∑ A : Fin s → I, exp (b - t * ∑ j, f (A j)) ≤ (Fintype.card I : ℝ)^s := by
  classical
  let n : ℝ := Fintype.card I
  have np : 0 < n := by unfold n; exact_mod_cast hn
  let z := -(t*(1-t)*(∑ i, f i))/n
  have one : ∑ i, exp (-(t*f i)) ≤ n * exp z := by
    have est : exp (-t) ≤ 1-t*(1-t) := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      have := mul_le_mul_of_nonneg_right (add_one_le_exp t)
        (show 0 ≤ 1-t*(1-t) by nlinarith [sq_nonneg (t-1/2)])
      nlinarith [show 0 ≤ t*t*t by positivity]
    calc
      _ ≤ ∑ i, (1 - t*(1-t)*f i) := by
        apply sum_le_sum
        intro i _
        rcases hf i with e|e
        · simp [e]
        · simpa [e] using est
      _ = n*(z+1) := by
        rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        change n*1 - _ = _
        unfold z
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) np.le
  have total : b + s*z ≤ 0 := by
    change b ≤ _ / n at hb
    unfold z
    rw [le_div_iff₀ np] at hb
    field_simp
    linarith
  calc
    _ = exp b * (∑ i, exp (-(t*f i)))^s := by
      conv_rhs =>
        rw [← Fintype.card_fin s, ← card_univ, ← prod_const]
      rw [Fintype.prod_sum (κ := fun _ : Fin s => I) (fun _ i => exp (-(t*f i))), mul_sum]
      apply sum_congr rfl
      intro A _
      rw [sub_eq_add_neg, exp_add, mul_sum, ← sum_neg_distrib, exp_sum]
    _ ≤ exp b * (n * exp z)^s := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) one _) (exp_pos _).le
    _ = n^s * exp (b + s*z) := by rw [mul_pow, exp_add, exp_nat_mul]; ring
    _ ≤ n^s := mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr total)

/-- A single deterministic sample simultaneously controls all U missing counts. -/
theorem sampling {U : ℕ} (hD : 1 ≤ D) (small : U ≤ 2^D)
    (f : Fin U → Pool D → ℝ) (bits : ∀ c i, f c i = 0 ∨ f c i = 1) :
    ∃ A : Fin (draws D) → Pool D, ∀ c,
      beta D * (∑ i, f c i) / 2 ≤ (∑ j, f c (A j)) + err D := by
  classical
  have np : 0 < Fintype.card (Pool D) := by
    rw [Fintype.card_sum, slots hD]
    positivity
  let b (c : Fin U) := rate D * (beta D * (∑ i, f c i) / 2)
  let W (A : Fin (draws D) → Pool D) (c : Fin U) :=
    exp (b c - rate D * ∑ j, f c (A j))
  have rp := rate_pos hD
  have bound (c : Fin U) :
      ∑ A, W A c ≤ (Fintype.card (Pool D) : ℝ)^(draws D) := by
    apply mgf np _ (f c) (bits c) _ rp
    rw [scale hD]
    have hn : (0:ℝ) < Fintype.card (Pool D) := by exact_mod_cast np
    have nn : 0 ≤ ∑ i, f c i := sum_nonneg fun i _ => by
      rcases bits c i with e|e <;> simp [e]
    unfold b beta
    field_simp
    nlinarith [show 0 ≤ (rate D)^2 * ∑ i, f c i by positivity,
      show 0 ≤ (rate D)^3 * ∑ i, f c i by positivity]
  have expD : (U:ℝ) ≤ exp D := by
    have e : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    have e' := pow_le_pow_left₀ (by norm_num) e D
    rw [← exp_nat_mul, mul_one] at e'
    exact le_trans (by exact_mod_cast small) e'
  by_contra! h
  have : Nonempty (Pool D) := Fintype.card_pos_iff.mp np
  have lt (A : Fin (draws D) → Pool D) : (U:ℝ) < ∑ c, W A c := by
    obtain ⟨c,hc⟩ := h A
    refine lt_of_lt_of_le (lt_of_le_of_lt expD ?_)
      (single_le_sum (f := W A) (fun i _ => (exp_pos _).le) (mem_univ c))
    apply exp_lt_exp.mpr
    have he : rate D * err D = D := by
      unfold err
      linear_combination (D:ℝ) * rate_id hD
    unfold b
    linarith [mul_lt_mul_of_pos_left hc rp]
  have strict := sum_lt_sum_of_nonempty univ_nonempty (fun A _ => lt A)
  rw [sum_comm (f := W)] at strict
  have contra := lt_of_lt_of_le strict (sum_le_sum (fun c _ => bound c))
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow] at contra
  exact (not_lt_of_ge (le_of_eq (mul_comm _ _))) contra

end Packets
