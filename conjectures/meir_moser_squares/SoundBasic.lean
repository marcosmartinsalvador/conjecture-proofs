import conjectures.meir_moser_squares.Check
import conjectures.meir_moser_squares.Sum
import conjectures.meir_moser_squares.Moves

/-!
**The checker is right, part 1**: the basic functions. Every function of `Check.lean` hands its result to a continuation `c`. The theorems
have the form: if `f x c = true`, then `c y = true` for some `y` with the wanted property.
-/

namespace MeirMoser.Check

open Finset

theorem frc_eq {α : Type} (n : ℕ) (f : ℕ → α) : frc n f = f n := by cases n <;> rfl
theorem br_eq (b : Bool) (x y : Bool) : br b x y = if b then x else y := by cases b <;> rfl
theorem bn_eq (b : Bool) (x y : ℕ) : bn b x y = if b then x else y := by cases b <;> rfl
@[simp] theorem br_true (x y : Bool) : br true x y = x := rfl
@[simp] theorem br_false (x y : Bool) : br false x y = y := rfl
@[simp] theorem bn_true (x y : ℕ) : bn true x y = x := rfl
@[simp] theorem bn_false (x y : ℕ) : bn false x y = y := rfl

/-- `br b x false = true` says that both are true. -/
theorem br_and {b x : Bool} : br b x false = true ↔ b = true ∧ x = true := by cases b <;> simp
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]
theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]

theorem U_eq : (U : ℝ) = 2 ^ 96 := by norm_num [U]
theorem U_nat : U = 2 ^ 96 := by norm_num [U]
theorem B0_eq : (B0 : ℝ) = 4096 * 2 ^ 96 := by norm_num [B0]
theorem U_pos : (0 : ℝ) < U := by rw [U_eq]; positivity

/-- `|2^96 x - a| ≤ e`. -/
def Near (e a : ℕ) (x : ℝ) : Prop := |(U : ℝ) * x - a| ≤ e

theorem Near.lo {e a : ℕ} {x : ℝ} (h : Near e a x) : (a : ℝ) - e ≤ U * x := by have := (abs_le.1 h).1; linarith
theorem Near.hi {e a : ℕ} {x : ℝ} (h : Near e a x) : U * x ≤ (a : ℝ) + e := by have := (abs_le.1 h).2; linarith
theorem Near.mk {e a : ℕ} {x : ℝ} (h1 : (a : ℝ) - e ≤ U * x) (h2 : U * x ≤ (a : ℝ) + e) : Near e a x := by
  unfold Near; rw [abs_le]; constructor <;> linarith
theorem Near.mono {e e' a : ℕ} {x : ℝ} (h : Near e a x) (he : e ≤ e') : Near e' a x :=
  le_trans h (by exact_mod_cast he)
theorem Near.add {e e' a a' : ℕ} {x x' : ℝ} (h : Near e a x) (h' : Near e' a' x') : Near (e + e') (a + a') (x + x') := by
  have := h.lo; have := h.hi; have := h'.lo; have := h'.hi
  apply Near.mk <;> push_cast <;> linarith
theorem Near.sub {e e' a a' : ℕ} {x x' : ℝ} (h : Near e a x) (h' : Near e' a' x') (ha : a' ≤ a) : Near (e + e') (a - a') (x - x') := by
  have := h.lo; have := h.hi; have := h'.lo; have := h'.hi
  apply Near.mk <;> push_cast [Nat.cast_sub ha] <;> linarith
/-- Nothing is lost if a difference is cut off at 0, as long as the true value is not negative. -/
theorem Near.sub' {e e' a a' : ℕ} {x x' : ℝ} (h : Near e a x) (h' : Near e' a' x') (hx : x' ≤ x) : Near (e + e') (a - a') (x - x') := by
  rcases le_total a' a with ha | ha
  · exact h.sub h' ha
  · have h1 := h.lo; have h2 := h.hi; have h3 := h'.lo; have h4 := h'.hi
    have h5 : (a : ℝ) ≤ a' := by exact_mod_cast ha
    have h6 : (U : ℝ) * x' ≤ U * x := mul_le_mul_of_nonneg_left hx U_pos.le
    rw [Nat.sub_eq_zero_of_le ha]
    apply Near.mk <;> push_cast <;> linarith
theorem Near.zero : Near 0 0 0 := by simp [Near]
theorem Near.exact (a : ℕ) : Near 0 a (a / U) := by
  unfold Near; rw [mul_div_cancel₀ _ U_pos.ne']; simp

/-! ### `inv` -/

theorem inv_le (n : ℕ) : (inv n : ℝ) ≤ U * (1 / n) := by
  rw [mul_one_div]; exact Nat.cast_div_le
theorem lt_inv {n : ℕ} (hn : 1 ≤ n) : U * (1 / (n : ℝ)) < inv n + 1 := by
  rw [mul_one_div, div_lt_iff₀ (by exact_mod_cast hn)]
  have h : U < n * (U / n + 1) := Nat.lt_mul_div_succ U hn
  have : (U : ℝ) < n * ((inv n : ℕ) + 1) := by exact_mod_cast h
  linarith
theorem inv_near {n : ℕ} (hn : 1 ≤ n) : Near 1 (inv n) (1 / n) := by
  have h1 := inv_le n; have h2 := (lt_inv hn).le
  apply Near.mk <;> push_cast <;> linarith
theorem inv_anti {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : inv n ≤ inv m := Nat.div_le_div_left h hm

/-! ### Sums -/

theorem sumL_succ (r q n s) : sumL r (q + 1) n s = sumL r q (n + r) (s + inv n) := rfl

theorem sumL_eq (r q : ℕ) (n s : ℕ) : sumL r q n s = s + ∑ t ∈ range q, inv (n + t * r) := by
  induction q generalizing n s with
  | zero => simp [sumL]
  | succ q ih =>
    rw [sumL_succ, ih, sum_range_succ', Nat.zero_mul, Nat.add_zero]
    have : ∀ t, inv (n + r + t * r) = inv (n + (t + 1) * r) := fun t => by congr 1; ring
    simp only [this]; ring

/-- The value of `sum`. -/
def sumV (n q r : ℕ) : ℕ := if q * r * 8192 ≤ n then ap n q r else ∑ t ∈ range q, inv (n + t * r)

theorem sum_eq (n q r : ℕ) : sum n q r = sumV n q r := by
  unfold sum sumV
  by_cases h : q * r * 8192 ≤ n
  · rw [show Nat.ble (Nat.mul (Nat.mul q r) 8192) n = true from ble_iff.2 h, bn_true, ite_eq_left h]
    have e : U = 2 ^ 96 := U_nat
    unfold ap apU ap1 ap2
    rw [← e]
    simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, mul_assoc]
    rfl
  · rw [show Nat.ble (Nat.mul (Nat.mul q r) 8192) n = false by
      rw [← Bool.not_eq_true, ble_iff]; exact h, bn_false, ite_eq_right h, sumL_eq, Nat.zero_add]

/-- The sum of the sides of the squares `n, n + r, ..., n + (q - 1) r`. -/
noncomputable def ssum (n q r : ℕ) : ℝ := ∑ t ∈ range q, 1 / ((n + t * r : ℕ) : ℝ)

theorem ssum_nonneg (n q r) : 0 ≤ ssum n q r := sum_nonneg fun _ _ => by positivity
theorem ssum_one (n k) : ssum n k 1 = hsum n k := by simp [ssum, hsum]

theorem sumV_near {n q r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hq : q ≤ 2 ^ 28) : Near E0 (sumV n q r) (ssum n q r) := by
  unfold sumV
  split_ifs with h
  · rcases Nat.eq_zero_or_pos q with rfl | hq0
    · have : ap n 0 r = 0 := by simp [ap, apU]
      rw [this]; simp [ssum, Near]
    · have := ap_near hq0 hr h
      unfold Near ssum
      rw [U_eq, show ((E0 : ℕ) : ℝ) = 2 ^ 28 by norm_num [E0]]
      exact this
  · have h1 : ((∑ t ∈ range q, inv (n + t * r) : ℕ) : ℝ) ≤ U * ssum n q r := by
      rw [Nat.cast_sum, ssum, mul_sum]; exact sum_le_sum fun t _ => inv_le _
    have h2 : U * ssum n q r ≤ (∑ t ∈ range q, inv (n + t * r) : ℕ) + q := by
      rw [Nat.cast_sum, ssum, mul_sum]
      calc _ ≤ ∑ t ∈ range q, ((inv (n + t * r) : ℝ) + 1) := sum_le_sum fun t _ => (lt_inv (by omega)).le
        _ = _ := by rw [sum_add_distrib]; simp
    have h3 : (q : ℝ) ≤ E0 := by
      have : q ≤ E0 := hq.trans (by norm_num [E0])
      exact_mod_cast this
    apply Near.mk <;> linarith [(Nat.cast_nonneg E0 : (0 : ℝ) ≤ E0)]

end MeirMoser.Check
