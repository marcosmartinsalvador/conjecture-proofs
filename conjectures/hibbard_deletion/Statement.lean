import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Tree.Basic

/-! A search tree is a tree of Mathlib's type `BinaryTree ℕ`: it is `nil`, the empty tree, or
`node k l r`, a root with the key `k`, a left subtree `l` and a right subtree `r`. -/

namespace BinaryTree

/-- The usual insertion: smaller keys go to the left, larger keys to the right, and the new key
becomes a new leaf. -/
def insert (x : ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | nil => node x nil nil
  | node k l r => if x < k then node k (insert x l) r else node k l (insert x r)

/-- The smallest key of a tree that is not empty. -/
def minKey : BinaryTree ℕ → ℕ
  | nil => 0
  | node k nil _ => k
  | node _ (node a b c) _ => minKey (node a b c)

/-- The tree without its smallest key, whose right subtree takes its place. -/
def deleteMin : BinaryTree ℕ → BinaryTree ℕ
  | nil => nil
  | node _ nil r => r
  | node k (node a b c) r => node k (deleteMin (node a b c)) r

/-- Hibbard's rule for taking away the root of a tree with subtrees `l` and `r`: if `r` is empty,
`l` takes its place; otherwise the smallest key of `r` moves to the root. -/
def hibbardJoin (l : BinaryTree ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | nil => l
  | node a b c => node (minKey (node a b c)) l (deleteMin (node a b c))

/-- The textbook variant, which also lets `r` take the place of the root if `l` is empty. -/
def textbookJoin : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ
  | nil, r => r
  | node a b c, r => hibbardJoin (node a b c) r

/-- Delete the key `x`: go down to it and take it away by the rule `join`. -/
def delete (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (x : ℕ) :
    BinaryTree ℕ → BinaryTree ℕ
  | nil => nil
  | node k l r =>
    if x < k then node k (delete join x l) r
    else if k < x then node k l (delete join x r)
    else join l r

/-- The keys in increasing order. -/
def keys : BinaryTree ℕ → List ℕ
  | nil => []
  | node k l r => keys l ++ k :: keys r

/-- The sum of the depths of all keys, when the root has depth `d`. -/
def depthSum (d : ℕ) : BinaryTree ℕ → ℕ
  | nil => 0
  | node _ l r => d + depthSum (d + 1) l + depthSum (d + 1) r

end BinaryTree

/-- Insert the first `n` keys `key 0, ..., key (n - 1)` in an empty tree. -/
def insertAll (key : ℕ → ℕ) : ℕ → BinaryTree ℕ
  | 0 => BinaryTree.nil
  | i + 1 => (insertAll key i).insert (key i)

/-- The tree after `n` insertions and `t` updates. Update number `t` deletes the key that has
`pick t` smaller keys in the tree, and then inserts the next new key, `key (n + t)`. -/
def afterUpdates (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (n : ℕ)
    (key pick : ℕ → ℕ) : ℕ → BinaryTree ℕ
  | 0 => insertAll key n
  | t + 1 =>
    let tree := afterUpdates join n key pick t
    (tree.delete join (tree.keys.getD (pick t) 0)).insert (key (n + t))

/-- The average depth of a key after `n` random insertions and `T` random updates: the average over
all orders `σ` of the `n + T` keys, and all choices `d` of the key to delete in each update. -/
noncomputable def averageDepth (join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (n T : ℕ) :
    ℝ :=
  (∑ σ : Equiv.Perm (Fin (n + T)), ∑ d : Fin T → Fin n,
    ((afterUpdates join n (fun i => if h : i < n + T then σ ⟨i, h⟩ else 0)
      (fun t => if h : t < T then d ⟨t, h⟩ else 0) T).depthSum 0 : ℝ) / n) /
  (Fintype.card (Equiv.Perm (Fin (n + T))) * Fintype.card (Fin T → Fin n))

/-- **Long random updates of a search tree.** Build a tree from `n` random keys, and then do
`T ≥ n ^ 2` updates: delete a random key of the tree and insert a new random key. The average depth
of a key is then of order `√n`: it lies between two constant multiples of `√n`, both with
Hibbard's rule for the deletions and with its textbook variant. -/
def Claim : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ join, (join = BinaryTree.hibbardJoin ∨ join = BinaryTree.textbookJoin) →
      ∀ n T : ℕ, 2 ≤ n → n ^ 2 ≤ T →
        c * √n ≤ averageDepth join n T ∧ averageDepth join n T ≤ C * √n
