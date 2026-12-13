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

/-- The order of the three tables is fixed. Each diner occurs exactly once. -/
def Seating (a b c : ℕ) (t : Night) : Prop :=
  t.map List.length = [a,b,c] ∧ t.flatten.Perm (List.range (a+b+c))

/-- The omitted pairs form an involution without fixed points at even order.
At odd order only the diagonal is omitted. -/
def Matching (n : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ x < n, p x < n ∧ p (p x) = x ∧ (p x = x ↔ n % 2 = 1)

/-- Each ordered pair on a table is recorded in both directions. Thus the
absence of duplicates and the membership test specify the exact decomposition. -/
def OP (a b c : ℕ) : Prop :=
  let n := a+b+c
  ∃ (days : List Night) (p : ℕ → ℕ),
    days.length = (n-1)/2 ∧ (∀ t ∈ days, Seating a b c t) ∧
    Matching n p ∧ (days.flatMap sides).Nodup ∧
    ∀ x < n, ∀ y < n, (x,y) ∈ days.flatMap sides ↔ y ≠ x ∧ y ≠ p x

def Classification : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c →
    (OP a b c ↔ ¬ (a = 3 ∧ b = 3 ∧ c = 5))

def GoodOrder (n : ℕ) :=
  ∀ a b c, 3 ≤ a → a ≤ b → b ≤ c → a+b+c = n →
    ¬ (a = 3 ∧ b = 3 ∧ c = 5) → OP a b c

def InRange (lo hi : ℕ) := ∀ n, lo ≤ n → n ≤ hi → GoodOrder n

end Ober

/-- The three-table Oberwolfach problem, including the unique exception. -/
def Claim : Prop := Ober.Classification
