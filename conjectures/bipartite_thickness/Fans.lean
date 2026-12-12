import Mathlib.Data.Finset.Card

/-!
Combinatorial drawing certificates for complete bipartite thickness.
A certificate describes a cover. Deleting any repeated edges gives a partition.
Geometric interpretation and the Euler lower bound are in PROOF.md.
-/

namespace BT
open Finset

/-- An interval starts at u and has h interior columns. All column
numbers in walks are lifts, read modulo N. -/
structure Band where
  u : ℕ
  h : ℕ

def Band.contains (B : Band) (N y : ℕ) :=
  ∃ j, j ≤ B.h+1 ∧ (B.u+j)%N = y

def Band.inside (B : Band) (N y : ℕ) :=
  ∃ j, j < B.h ∧ (B.u+1+j)%N = y

/-- On a changed circle the order is 1,...,N-2,0,N-1. We keep
all intervals within the unchanged stretch 1,...,N-2 on that layer. -/
def Band.good (B : Band) (N : ℕ) (changed : Prop) :=
  0 < B.h ∧ B.h+2 < N ∧ (changed → 1 ≤ B.u ∧ B.u+B.h+1 ≤ N-2)

/-- The first interval ends before or at the second, after translating
the latter by one turn. Neither can use a gap of the other. -/
def Band.apart (B C : Band) (N : ℕ) :=
  B.u+B.h+1 ≤ C.u+N ∧ C.u+C.h+1 < B.u ∧ B.u < N

def Gap (N : ℕ) (changed : Prop) (p : ℕ × ℕ) :=
  (p.2 = p.1+1 ∧ (changed → 1 ≤ p.1 ∧ p.2 ≤ N-2)) ∨
  (changed ∧ p.1 = N-1 ∧ p.2 = 1)

/-- The row may use one path across a gap in each available layer.
All its outstanding columns must occur among the path endpoints. -/
def Paired (N : ℕ) (move : Prop) (free : Finset ℕ) (need : ℕ → Prop) :=
  ∃ path : ℕ → ℕ × ℕ,
    (∀ i ∈ free, Gap N (move ∧ i = 0) (path i)) ∧
    ∀ y < N, need y → ∃ i ∈ free, (path i).1%N = y ∨ (path i).2%N = y

/-- There are 2k hubs and a extra rows. Each hub q is in one hemisphere
of layer home q. The first k hubs go north and the rest south. Each
active extra row takes a sector in the hemisphere of its hub. A hub
keeps all columns outside the interiors of its sectors. -/
def Fans (k a N : ℕ) :=
  4 ≤ N ∧ ∃ (move : Prop) (home : ℕ → ℕ) (active : ℕ → ℕ → Prop)
      (arc : ℕ → ℕ → Band) (busy : ℕ → Finset ℕ),
    (∀ q < 2*k, home q < k) ∧
    (∀ q z, q < z → z < 2*k → home q = home z → q < k ∧ k ≤ z) ∧
    (∀ x < a, ∀ q < 2*k, active x q →
      (arc x q).good N (move ∧ home q = 0) ∧ home q ∈ busy x) ∧
    (∀ x < a, ∀ q < 2*k, ∀ z < 2*k, active x q → active x z →
      home q = home z → q = z) ∧
    (∀ q < 2*k, ∀ x z, x < z → z < a → active x q → active z q →
      (arc x q).apart (arc z q) N) ∧
    (∀ q < 2*k, Paired N move (range k \ {home q})
      (fun y => ∃ x < a, active x q ∧ (arc x q).inside N y)) ∧
    (∀ x < a, Paired N move (range k \ busy x)
      (fun y => ¬ ∃ q < 2*k, active x q ∧ (arc x q).contains N y))

end BT

/-- The drawing certificate for the range containing all BHM exceptions. -/
def FanClaim : Prop :=
  ∀ m n k : ℕ, 3 ≤ m+n → m ≤ n → m*n ≤ k*(2*(m+n-2)) → 2*k+2 ≤ m →
    ∃ a N, m = 2*k+a ∧ n ≤ N ∧ BT.Fans k a N
