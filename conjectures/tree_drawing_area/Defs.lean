import conjectures.tree_drawing_area.Statement

/-! Rooted trees with labelled vertices, their items (vertices and edges), drawings. -/

namespace TreeDrawingArea

variable {V : Type*}

/-- The segment of an item `(u, v)`; `(u, u)` is a vertex. -/
def sg (f : V → ℤ × ℤ) (e : V × V) : Set (ℝ × ℝ) :=
  segment ℝ (toPlane (f e.1)) (toPlane (f e.2))

/-- `f` draws the items `S` without crossings (and vertices apart). -/
def Pl (f : V → ℤ × ℤ) (S : Set (V × V)) : Prop :=
  ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → ∀ z, z ∈ sg f e → z ∈ sg f e' →
    ∃ u, (u = e.1 ∨ u = e.2) ∧ (u = e'.1 ∨ u = e'.2) ∧ z = toPlane (f u)

/-- Rooted trees with vertex labels in `V`. -/
inductive Tr (V : Type*) where
  | node : V → List (Tr V) → Tr V

namespace Tr

def root : Tr V → V
  | node a _ => a

def kids : Tr V → List (Tr V)
  | node _ l => l

end Tr

mutual
/-- the vertices of a tree -/
def vsT : Tr V → List V
  | .node a l => a :: vsF l
/-- the vertices of a forest -/
def vsF : List (Tr V) → List V
  | [] => []
  | t :: l => vsT t ++ vsF l
end

mutual
/-- the items of a tree: `(u, u)` for vertices, `(parent, child)` for edges -/
def itT : Tr V → Set (V × V)
  | .node a l => {(a, a)} ∪ itE a l
/-- the items of a forest together with the edges from `a` to the roots -/
def itE (a : V) : List (Tr V) → Set (V × V)
  | [] => ∅
  | t :: l => ({(a, t.root)} ∪ itT t) ∪ itE a l
end

/-- the vertex `a` with the forest `l` hanging from it -/
def star (a : V) (l : List (Tr V)) : Set (V × V) := {(a, a)} ∪ itE a l

/-- weights -/
def wT (t : Tr V) : ℕ := (vsT t).length
def wF (l : List (Tr V)) : ℕ := (vsF l).length

/-- A caterpillar: a path of vertices, each with a forest hanging from it. -/
abbrev Cat (V : Type*) := List (V × List (Tr V))

def vsP : Cat V → List V
  | [] => []
  | p :: K => p.1 :: (vsF p.2 ++ vsP K)

def itP : Cat V → Set (V × V)
  | [] => ∅
  | [p] => star p.1 p.2
  | p :: q :: K => star p.1 p.2 ∪ {(p.1, q.1)} ∪ itP (q :: K)

def wP (K : Cat V) : ℕ := (vsP K).length

/-- `l` hangs from `a` at the corner of a box: `a` at the origin, all other vertices in
`[1, L] × [1, d]`. -/
def BoxOK (a : V) (l : List (Tr V)) (L d : ℕ) : Prop :=
  ∃ f : V → ℤ × ℤ, f a = (0, 0) ∧
    (∀ u ∈ vsF l, 1 ≤ (f u).1 ∧ (f u).1 ≤ L ∧ 1 ≤ (f u).2 ∧ (f u).2 ≤ d) ∧ Pl f (star a l)

/-- `l` hangs from `a` in the triangle `x, y ≥ 1`, `α x + β y ≤ 1`. -/
def TriOK (a : V) (l : List (Tr V)) (α β : ℝ) : Prop :=
  ∃ f : V → ℤ × ℤ, f a = (0, 0) ∧
    (∀ u ∈ vsF l, 1 ≤ (f u).1 ∧ 1 ≤ (f u).2 ∧ α * (f u).1 + β * (f u).2 ≤ 1) ∧ Pl f (star a l)

/-- The caterpillar `K` followed by the vertex `z` with forest `l`, drawn in `[0, L] × [0, h]`: first path
vertex at `(0, 0)`, `z` at `(L, 0)` or `(L, h)`, nothing else in the column `L`. -/
def ChainOK (p : V × List (Tr V)) (K : Cat V) (z : V) (l : List (Tr V)) (L h : ℕ) : Prop :=
  ∃ f : V → ℤ × ℤ, f p.1 = (0, 0) ∧ (f z = ((L : ℤ), 0) ∨ f z = ((L : ℤ), (h : ℤ))) ∧
    (∀ u ∈ vsP (p :: K ++ [(z, l)]), 0 ≤ (f u).1 ∧ (f u).1 ≤ L ∧ 0 ≤ (f u).2 ∧ (f u).2 ≤ h) ∧
    (∀ u ∈ vsP (p :: K ++ [(z, l)]), u ≠ z → (f u).1 < L) ∧ Pl f (itP (p :: K ++ [(z, l)]))

end TreeDrawingArea
