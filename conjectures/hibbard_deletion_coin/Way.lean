import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! The side of a deletion: the next update goes to the right with the chance `p`, and the chance
for the update after it is `1 - p`. A fair coin is `p = 1 / 2`; taking turns is `p = 0` or
`p = 1`. -/

namespace Coin

open Finset

/-- How the walkers go: the places where they stop, and the chance of the right side in the next
update. -/
structure Way where
  out : ℤ → Bool
  p : ℝ
  p0 : 0 ≤ p
  p1 : p ≤ 1

instance : Coe Way (ℤ → Bool) := ⟨Way.out⟩

/-- The same after one update. -/
@[reducible] def Way.sw (o : Way) : Way :=
  ⟨o.out, 1 - o.p, by linarith [o.p1], by linarith [o.p0]⟩

/-- The same after `k` updates. -/
def Way.at (o : Way) : ℕ → Way
  | 0 => o
  | k + 1 => o.sw.at k

/-- The chance of the side `b`. -/
noncomputable def Way.wt (o : Way) (b : Bool) : ℝ := if b then o.p else 1 - o.p

lemma Way.sw_sw (o : Way) : o.sw.sw = o := by
  cases o; simp [Way.sw]

lemma Way.at_zero (o : Way) : o.at 0 = o := rfl
lemma Way.at_succ (o : Way) (k : ℕ) : o.at (k + 1) = o.sw.at k := rfl

lemma Way.at_succ' (o : Way) (k : ℕ) : o.at (k + 1) = (o.at k).sw := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih => rw [at_succ, ih, at_succ]

lemma Way.at_add (o : Way) (a b : ℕ) : o.at (a + b) = (o.at a).at b := by
  induction a generalizing o with
  | zero => simp [Way.at]
  | succ a ih => rw [Nat.succ_add, at_succ, ih, at_succ]

@[simp] lemma Way.at_out (o : Way) (k : ℕ) : (o.at k).out = o.out := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih => rw [at_succ, ih]

lemma Way.wt_nonneg (o : Way) (b : Bool) : 0 ≤ o.wt b := by
  unfold wt; split_ifs <;> linarith [o.p0, o.p1]

lemma Way.wt_le_one (o : Way) (b : Bool) : o.wt b ≤ 1 := by
  unfold wt; split_ifs <;> linarith [o.p0, o.p1]

lemma Way.wt_add (o : Way) : o.wt true + o.wt false = 1 := by simp [wt]

lemma Way.wt_sw (o : Way) (b : Bool) : o.sw.wt b = o.wt (!b) := by cases b <;> simp [wt, sw]

lemma Way.wt_sum (o : Way) : ∑ b, o.wt b = 1 := by rw [Fintype.sum_bool, o.wt_add]

lemma Way.wt_sum' (o : Way) (e : Bool) : ∑ b, o.wt (b == e) = 1 := by
  rw [Fintype.sum_bool]; cases e <;> simp [wt]

/-- An average over the two sides. -/
lemma Way.sum_const (o : Way) (r : ℝ) : ∑ b, o.wt b * r = r := by
  rw [← sum_mul, o.wt_sum, one_mul]

lemma Way.sum_const' (o : Way) (e : Bool) (r : ℝ) : ∑ b, o.wt (b == e) * r = r := by
  rw [← sum_mul, o.wt_sum', one_mul]

lemma Way.sum_le (o : Way) {f : Bool → ℝ} {v : ℝ} (h : ∀ b, f b ≤ v) : ∑ b, o.wt b * f b ≤ v :=
  (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (o.wt_nonneg b)).trans (o.sum_const v).le

lemma Way.sum_le' (o : Way) (e : Bool) {f : Bool → ℝ} {v : ℝ} (h : ∀ b, f b ≤ v) :
    ∑ b, o.wt (b == e) * f b ≤ v :=
  (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (o.wt_nonneg _)).trans
    (o.sum_const' e v).le

lemma Way.le_sum (o : Way) {f : Bool → ℝ} {v : ℝ} (h : ∀ b, v ≤ f b) : v ≤ ∑ b, o.wt b * f b :=
  (o.sum_const v).ge.trans
    (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (o.wt_nonneg b))

lemma Way.le_sum' (o : Way) (e : Bool) {f : Bool → ℝ} {v : ℝ} (h : ∀ b, v ≤ f b) :
    v ≤ ∑ b, o.wt (b == e) * f b :=
  (o.sum_const' e v).ge.trans
    (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (o.wt_nonneg _))

/-- `k` updates, one after the other: `f o` is the average over one update. -/
def itr {β : Sort*} (f : Way → β → β) (o : Way) : ℕ → β → β
  | 0, B => B
  | k + 1, B => f o (itr f o.sw k B)

variable {β : Sort*} (f : Way → β → β)

lemma itr_zero (o : Way) (B : β) : itr f o 0 B = B := rfl

/-- The first update. -/
lemma itr_succ (o : Way) (k : ℕ) (B : β) : itr f o (k + 1) B = f o (itr f o.sw k B) := rfl

/-- The last update. -/
lemma itr_last (o : Way) (k : ℕ) (B : β) : itr f o (k + 1) B = itr f o k (f (o.at k) B) := by
  induction k generalizing o with
  | zero => rfl
  | succ k ih => rw [itr_succ, ih, itr_succ]; rfl

lemma itr_add (o : Way) (a b : ℕ) (B : β) :
    itr f o (a + b) B = itr f o a (itr f (o.at a) b B) := by
  induction a generalizing o with
  | zero => simp [itr, Way.at]
  | succ a ih => rw [Nat.succ_add, itr_succ, ih, itr_succ]; rfl

end Coin
