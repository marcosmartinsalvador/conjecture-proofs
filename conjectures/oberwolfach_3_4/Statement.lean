import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup

namespace Ober

abbrev Night := List (List ℕ)
abbrev Arc := ℕ × ℕ

/-- Both directions of every step from x through the list and finally to z. -/
def path (x z : ℕ) : List ℕ → List Arc
  | [] => [(x,z), (z,x)]
  | y :: ys => (x,y) :: (y,x) :: path y z ys

def circle : List ℕ → List Arc
  | [] => []
  | x :: xs => path x x xs

def sides (t : Night) : List Arc := t.flatMap circle

/-- The table lengths are read in the given order. Each diner occurs exactly once. -/
def Seating (sizes : List ℕ) (t : Night) : Prop :=
  t.map List.length = sizes ∧ t.flatten.Perm (List.range (sizes.sum))

/-- The omitted pairs form an involution without fixed points at even order.
At odd order only the diagonal is omitted. -/
def Matching (n : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ x < n, p x < n ∧ p (p x) = x ∧ (p x = x ↔ n % 2 = 1)

/-- Each ordered pair on a table is recorded in both directions. Thus the
absence of duplicates and the membership test specify the exact decomposition. -/
def OP (sizes : List ℕ) : Prop :=
  let n := sizes.sum
  ∃ (days : List Night) (p : ℕ → ℕ),
    days.length = (n-1)/2 ∧ (∀ t ∈ days, Seating sizes t) ∧
    Matching n p ∧ (days.flatMap sides).Nodup ∧
    ∀ x < n, ∀ y < n, (x,y) ∈ days.flatMap sides ↔ y ≠ x ∧ y ≠ p x

end Ober

/-- Every list of tables of 3 and 4 has a plan, with two exceptions: two
tables of 3, and four tables of 3. -/
def Claim : Prop :=
  ∀ sizes : List ℕ, (∀ d ∈ sizes, d = 3 ∨ d = 4) →
    (Ober.OP sizes ↔ sizes ≠ [3,3] ∧ sizes ≠ [3,3,3,3])
