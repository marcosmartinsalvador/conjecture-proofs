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

/-- The order of the four tables is fixed. Each diner occurs exactly once. -/
def Seating (a b c w : ℕ) (t : Night) : Prop :=
  t.map List.length = [a,b,c,w] ∧ t.flatten.Perm (List.range (a+b+c+w))

/-- The omitted pairs form an involution without fixed points at even order.
At odd order only the diagonal is omitted. -/
def Matching (n : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ x < n, p x < n ∧ p (p x) = x ∧ (p x = x ↔ n % 2 = 1)

/-- Each ordered pair on a table is recorded in both directions. Thus the
absence of duplicates and the membership test specify the exact decomposition. -/
def OP (a b c w : ℕ) : Prop :=
  let n := a+b+c+w
  ∃ (days : List Night) (p : ℕ → ℕ),
    days.length = (n-1)/2 ∧ (∀ t ∈ days, Seating a b c w t) ∧
    Matching n p ∧ (days.flatMap sides).Nodup ∧
    ∀ x < n, ∀ y < n, (x,y) ∈ days.flatMap sides ↔ y ≠ x ∧ y ≠ p x

def Classification : Prop :=
  ∀ a b c w : ℕ, 3 ≤ a → a ≤ b → b ≤ c → c ≤ w →
    (OP a b c w ↔ ¬ (a = 3 ∧ b = 3 ∧ c = 3 ∧ w = 3))

def GoodOrder (n : ℕ) :=
  ∀ a b c w, 3 ≤ a → a ≤ b → b ≤ c → c ≤ w → a+b+c+w = n →
    ¬ (a = 3 ∧ b = 3 ∧ c = 3 ∧ w = 3) → OP a b c w

def InRange (lo hi : ℕ) := ∀ n, lo ≤ n → n ≤ hi → GoodOrder n

end Ober

/-- The four-table Oberwolfach classification with its unique exception. -/
def Claim : Prop := Ober.Classification
