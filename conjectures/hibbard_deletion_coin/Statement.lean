import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

/-- The largest key of a tree that is not empty. -/
def maxKey : BinaryTree ℕ → ℕ
  | nil => 0
  | node k _ nil => k
  | node _ _ (node a b c) => maxKey (node a b c)

/-- The tree without its largest key, whose left subtree takes its place. -/
def deleteMax : BinaryTree ℕ → BinaryTree ℕ
  | nil => nil
  | node _ l nil => l
  | node k l (node a b c) => node k l (deleteMax (node a b c))

/-- Hibbard's rule for taking away the root of a tree with subtrees `l` and `r`: if `r` is empty,
`l` takes its place; otherwise the smallest key of `r` moves to the root. -/
def rightJoin (l : BinaryTree ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | nil => l
  | node a b c => node (minKey (node a b c)) l (deleteMin (node a b c))

/-- The mirror image of Hibbard's rule: if `l` is empty, `r` takes the place of the root; otherwise
the largest key of `l` moves to the root. -/
def leftJoin : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ
  | nil, r => r
  | node a b c, r => node (maxKey (node a b c)) (deleteMax (node a b c)) r

/-- The first rule with two sides: Hibbard's rule if `right` is true, and its mirror image if not. -/
def fullJoin (right : Bool) (l r : BinaryTree ℕ) : BinaryTree ℕ :=
  if right then rightJoin l r else leftJoin l r

/-- The textbook rule with two sides: if one subtree is empty, the other one takes the place of the
root; the side counts only if there are two subtrees. -/
def textbookJoin (right : Bool) : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ
  | nil, r => r
  | node a b c, nil => node a b c
  | node a b c, node a' b' c' => fullJoin right (node a b c) (node a' b' c')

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
`pick t` smaller keys in the tree, by the rule `join` with the side `side t`, and then inserts the
next new key, `key (n + t)`. -/
def afterUpdates (join : Bool → BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (n : ℕ)
    (key pick : ℕ → ℕ) (side : ℕ → Bool) : ℕ → BinaryTree ℕ
  | 0 => insertAll key n
  | t + 1 =>
    let tree := afterUpdates join n key pick side t
    (tree.delete (join (side t)) (tree.keys.getD (pick t) 0)).insert (key (n + t))

/-- The average depth of a key after `n` random insertions and `T` random updates, when the sides of
the deletions are `side 0, side 1, ...`: the average over all orders `σ` of the `n + T` keys and all
choices `d` of the key to delete in each update. -/
noncomputable def averageDepth (join : Bool → BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ)
    (side : ℕ → Bool) (n T : ℕ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin (n + T)), ∑ d : Fin T → Fin n,
    ((afterUpdates join n (fun i => if h : i < n + T then σ ⟨i, h⟩ else 0)
      (fun t => if h : t < T then d ⟨t, h⟩ else 0) side T).depthSum 0 : ℝ) / n) /
  (Fintype.card (Equiv.Perm (Fin (n + T))) * Fintype.card (Fin T → Fin n))

/-- The same when a fair coin says the side of each deletion: the average over all outcomes `ε` of
the `T` coins. -/
noncomputable def averageDepthCoin (join : Bool → BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ)
    (n T : ℕ) : ℝ :=
  (∑ ε : Fin T → Bool, averageDepth join (fun t => if h : t < T then ε ⟨t, h⟩ else false) n T) /
    Fintype.card (Fin T → Bool)

/-- **Symmetric deletions keep a search tree shallow.** Build a tree from `n` random keys, and then
do any number `T` of updates: delete a random key of the tree and insert a new random key. If the
deletions take turns between the two sides, whichever side is first, the average depth of a key is
always of order `log n`: it lies between two constant multiples of `log n`. The same is true if a
fair coin says the side of each deletion. All this holds for both rules: `fullJoin`, and the
`textbookJoin`, where the side counts only if the deleted key has two subtrees. -/
def StaysShallow : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ join, (join = BinaryTree.fullJoin ∨ join = BinaryTree.textbookJoin) →
      ∀ n T : ℕ, 2 ≤ n →
        (∀ side : ℕ → Bool, (∀ t, side (t + 1) = !side t) →
          c * Real.log n ≤ averageDepth join side n T ∧
            averageDepth join side n T ≤ C * Real.log n) ∧
        c * Real.log n ≤ averageDepthCoin join n T ∧ averageDepthCoin join n T ≤ C * Real.log n

/-- **Symmetric deletions make a search tree shorter than a fresh random tree, by a constant
factor.** With the first rule, `fullJoin`, and `n` large: after `n ^ 3` or more updates, the average
depth of a key is at most 94% of the average depth in the tree of `n` random keys before the first
update. This holds if the deletions take turns between the two sides, whichever side is first, and
if a fair coin says the side of each deletion. -/
def GetsShorter : Prop :=
  ∃ N : ℕ, ∀ n T : ℕ, N ≤ n → n ^ 3 ≤ T →
    (∀ side : ℕ → Bool, (∀ t, side (t + 1) = !side t) →
      averageDepth BinaryTree.fullJoin side n T ≤
        94 / 100 * averageDepth BinaryTree.fullJoin side n 0) ∧
    averageDepthCoin BinaryTree.fullJoin n T ≤
      94 / 100 * averageDepthCoin BinaryTree.fullJoin n 0

/-- **Eppinger's conjecture (1983)**, both halves. -/
def Claim : Prop := StaysShallow ∧ GetsShorter
