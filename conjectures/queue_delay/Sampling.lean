import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Delay
open Finset Real
open scoped Classical

def slots (D : ℕ) := 8 * D^2
abbrev Packet (D : ℕ) (X : Type) := Fin (slots D) → X

variable {X : Type} {D : ℕ}

def rows (p : Packet D X) := univ.image p
def bit (A : Finset X) (x : X) : ℝ := if x ∈ A then 1 else 0
def hits (p : Packet D X) (A : Finset X) : ℝ := ∑ i, bit A (p i)

theorem mem_rows (p : Packet D X) (i) : p i ∈ rows p := mem_image_of_mem _ (mem_univ i)
theorem rows_size (p : Packet D X) : (rows p).card ≤ slots D :=
  card_image_le.trans (by simp)

private theorem pair (A : Finset X) (x y : X) (t : ℝ) :
    ∑ b : Bool, exp (t * (2 * bit A (if b then x else y) - bit A x - bit A y))
      ≤ 2 * exp (t^2/2) := by
  have hc := cosh_le_exp_half_sq t
  rw [cosh_eq] at hc
  have he := add_one_le_exp (t^2/2)
  rw [Fintype.sum_bool]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
    norm_num [bit,hx,hy] <;> linarith [sq_nonneg t]

def draw (p r : Packet D X) (a : Fin (slots D) → Bool) : Packet D X :=
  fun i => if a i then p i else r i

theorem moment (p r : Packet D X) (A : Finset X) (t : ℝ) :
    ∑ a, exp (t * (2 * hits (draw p r a) A - hits p A - hits r A))
      ≤ (2 * exp (t^2/2))^slots D := by
  let f (i : Fin (slots D)) (b : Bool) :=
    exp (t * (2 * bit A (if b then p i else r i) - bit A (p i) - bit A (r i)))
  calc
    _ = ∏ i, ∑ b, f i b := by
      rw [Fintype.prod_sum (κ := fun _ => Bool) f]
      refine sum_congr rfl fun a _ => ?_
      unfold hits draw f
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum, exp_sum]
    _ ≤ ∏ _i : Fin (slots D), (2 * exp (t^2/2)) := by
      apply prod_le_prod₀
      · intro i _
        exact sum_nonneg fun b _ => (exp_pos _).le
      intro i _
      exact pair A (p i) (r i) t
    _ = _ := by simp


end Delay
