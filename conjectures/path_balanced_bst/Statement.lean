import Mathlib.Data.Tree.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Path-balanced binary search trees (Sleator's path-balance heuristic)

After every look-up in a binary search tree, the search path, and only the search path, is rebuilt
into a complete balanced tree (every level full, except perhaps the lowest). The subtrees hanging
off the path go back in the only way the order of the keys allows. The cost of a look-up is the
number of nodes on its search path.

The claim: any sequence of `m` look-ups in any starting tree with `n` keys costs at most
`C * (m + n) * log n` in total, so a look-up takes amortized time `O(log n)`. Dorfman, Kaplan,
Kozma, Pettie and Zwick (arXiv:1806.08692) proved this with an extra factor
`2 ^ (log* n) * (log* n) ^ 2` and called closing the gap "a challenging open problem".

`BinaryTree` is Mathlib's type of binary trees: `nil` is the empty tree, and `node a l r` has key
`a`, left subtree `l` and right subtree `r`.
-/

namespace PathBalance

open BinaryTree

/-- The keys of a tree from left to right. -/
def keys : BinaryTree ℕ → List ℕ
  | nil => []
  | node a l r => keys l ++ a :: keys r

/-- A binary search tree: the keys increase from left to right. -/
def IsBST (T : BinaryTree ℕ) : Prop := (keys T).Pairwise (· < ·)

/-- Search for `x` from the root. The result is the list of the keys on the search path, and the list
of the subtrees that hang off the search path, both from left to right. -/
def search (x : ℕ) : BinaryTree ℕ → List ℕ × List (BinaryTree ℕ)
  | nil => ([], [nil])
  | node a l r =>
      if x < a then ((search x l).1 ++ [a], (search x l).2 ++ [r])
      else if a < x then (a :: (search x r).1, l :: (search x r).2)
      else ([a], [l, r])

/-- The cost of looking up `x`: the number of nodes on the search path. -/
def cost (x : ℕ) (T : BinaryTree ℕ) : ℕ := (search x T).1.length

/-- The number of full levels at the top of a tree. -/
def fullLevels : BinaryTree ℕ → ℕ
  | nil => 0
  | node _ l r => min (fullLevels l) (fullLevels r) + 1

/-- A complete balanced tree: every level is full, except perhaps the lowest one. -/
def Complete (B : BinaryTree ℕ) : Prop := B.height ≤ fullLevels B + 1

/-- Replace the empty subtrees of `B`, from left to right, by the trees in the list. -/
def graft : BinaryTree ℕ → List (BinaryTree ℕ) → BinaryTree ℕ
  | nil, H => H.headD nil
  | node a l r, H => node a (graft l (H.take l.numLeaves)) (graft r (H.drop l.numLeaves))

/-- `T'` can be the tree after looking up `x` in `T`: the keys on the search path have been rebuilt into
some complete balanced tree `B`, and the subtrees that hung off the path hang off `B`. -/
def LookUp (x : ℕ) (T T' : BinaryTree ℕ) : Prop :=
  ∃ B, Complete B ∧ keys B = (search x T).1 ∧ T' = graft B (search x T).2

end PathBalance

open PathBalance in
/-- Path-balanced binary search trees have amortized look-up cost `O(log n)`. -/
def Claim : Prop :=
  ∃ C : ℝ, ∀ (n m : ℕ) (T : ℕ → BinaryTree ℕ) (x : ℕ → ℕ),
    2 ≤ n → IsBST (T 0) → (T 0).numNodes = n →
    (∀ i < m, x i ∈ keys (T i) ∧ LookUp (x i) (T i) (T (i + 1))) →
    ∑ i ∈ Finset.range m, (cost (x i) (T i) : ℝ) ≤ C * (m + n) * Real.log n
