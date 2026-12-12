import conjectures.queue_by_stack.CoreDef

/-!
# The tree of copies and the concrete pages (the graph half of the written proof)

Shared definitions. The statements proved about them are in `TreeStack.lean` (three stacks),
`Record.lean` (order is preserved along paths with equal records), `Forced.lean` (the
constraints forced by a layout with few queues) and `Proof.lean` (assembly).
-/

namespace QueueByStack

/-- A vertex of the tree of copies: a node of the complete binary tree of height `h`, written
as its path from the root (a list of at most `h` booleans; the first entry is the first step
from the root, the children of `ν` are `ν ++ [false]` and `ν ++ [true]`), together with a base
vertex. So every node of the tree carries one copy of the whole base vertex set `B`. -/
abbrev TVert (h : ℕ) (B : Type) : Type := {ν : List Bool // ν.length ≤ h} × B

/-- The root copy of a base vertex. -/
def rootCopy (h : ℕ) {B : Type} (b : B) : TVert h B := (⟨[], Nat.zero_le h⟩, b)

/-- The relation generating the edges of the tree of copies.
* Tree edges: the copy of `b` at a node is joined to the copy of the same `b` at each child.
* Page edges: at the leaf `leaf p` assigned to the page `p`, the copies of `u` and `v` are
  joined whenever `E p u v`. -/
def treeRel (h : ℕ) {B P : Type} (E : P → B → B → Prop) (leaf : P → List Bool) :
    TVert h B → TVert h B → Prop :=
  fun v w =>
    (v.2 = w.2 ∧ ∃ x : Bool, w.1.1 = v.1.1 ++ [x]) ∨
    (v.1 = w.1 ∧ ∃ p : P, leaf p = v.1.1 ∧ E p v.2 w.2)

/-- The tree of copies as a simple graph (the relation is symmetrised and loops are dropped). -/
def treeGraph (h : ℕ) {B P : Type} (E : P → B → B → Prop) (leaf : P → List Bool) :
    SimpleGraph (TVert h B) :=
  SimpleGraph.fromRel (treeRel h E leaf)

/-! ## The concrete pages -/

/-- Base vertices: the `2^m` points `ℤ/2^m`, and for each level `j + 1` (`j < m`) one prefix
vertex for each binary word of length `j + 1`, written as a number below `2^(j+1)`. -/
abbrev Base (m : ℕ) : Type := ZMod (2 ^ m) ⊕ (Σ j : Fin m, Fin (2 ^ (j.val + 1)))

/-- Pages: one for each of the `64 m` reflections and one for each level `j + 1`, `j < m`. -/
abbrev Page (m : ℕ) : Type := Fin (64 * m) ⊕ Fin m

/-- The edges of the pages.
* Reflection page `i`: the point `x` is joined to the point `S i - x`.
* Level page `j`: the point `x` is joined to the prefix vertex of level `j + 1` whose word is
  the first `j + 1` binary digits of `x` (written with `m` digits). -/
def pageRel (m : ℕ) (S : Fin (64 * m) → ZMod (2 ^ m)) : Page m → Base m → Base m → Prop
  | Sum.inl i, Sum.inl x, Sum.inl y => y = S i - x
  | Sum.inr j, Sum.inl x, Sum.inr w => w.1 = j ∧ w.2.val = x.val / 2 ^ (m - (j.val + 1))
  | _, _, _ => False

/-- The position of a base vertex in the base list: the points in their natural order, then
level by level the prefix vertices, each level in decreasing order of the word. -/
def basePos (m : ℕ) : Base m → ℕ
  | Sum.inl x => x.val
  | Sum.inr w => 2 ^ m + (2 ^ (w.1.val + 1) - 2) + (2 ^ (w.1.val + 1) - 1 - w.2.val)

end QueueByStack
