import Mathlib

/-!
# The upper bounds of Klarner and Rivest for the number of polyominoes

D. A. Klarner and R. L. Rivest, *A procedure for improving the upper bound for the number of n-ominoes*,
Canad. J. Math. 25 (1973), 585-602. There `t n` is the number of polyominoes with `n` cells (up to
translation) and `θ = lim (t n) ^ (1 / n)`. A procedure builds sets of "twigs" `C 1, C 2, ...`, and each of
them gives an upper bound `lam i` for `θ`. Page 599: "we only know that `λ ≥ θ`. We conjecture that
`λ = θ`", where `λ = lim lam i`.
-/

namespace KlarnerRivest

open Filter Topology
open scoped ENNReal

/-- A cell of the plane: (column, row). -/
abbrev Cell := ℤ × ℤ

/-! ### Polyominoes -/

/-- Two cells that share an edge. -/
def Adj (a b : Cell) : Prop := |a.1 - b.1| + |a.2 - b.2| = 1

/-- Any two cells of `X` are joined by a walk inside `X`. -/
def Connected (X : Finset Cell) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, Relation.ReflTransGen (fun u v => Adj u v ∧ v ∈ X) a b

/-- The polyominoes placed so that the leftmost cell of the bottom row is `(0, 0)`: one from each
translation class. -/
def Placed (X : Finset Cell) : Prop :=
  Connected X ∧ (0, 0) ∈ X ∧ ∀ c ∈ X, 0 < c.2 ∨ (c.2 = 0 ∧ 0 ≤ c.1)

/-- The number of polyominoes with `n` cells. -/
noncomputable def t (n : ℕ) : ℕ∞ := {X : Finset Cell | Placed X ∧ X.card = n}.encard

/-- The growth constant of polyominoes. -/
noncomputable def θ : ℝ≥0∞ := limsup (fun n : ℕ => ((t n : ℕ∞) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop

/-! ### Twigs -/

/-- The five ways to go on from an open cell. -/
inductive L | L1 | L2 | L3 | L4 | L5
  deriving DecidableEq

/-- An open cell, with its L-context: `dir` points away from the three context cells behind it, `side`
points to the fourth one, next to it. -/
structure OpenCell where
  pos : Cell
  dir : Cell
  side : Cell

/-- The new open cells, in their order, when `L1, ..., L5` is put on the open cell `a`. -/
def newOpen (a : OpenCell) : L → List OpenCell
  | .L1 => []
  | .L2 => [⟨a.pos + a.dir, a.dir, -a.side⟩]
  | .L3 => [⟨a.pos + a.dir, a.dir, -a.side⟩, ⟨a.pos + a.dir - a.side, -a.side, -a.dir⟩]
  | .L4 => [⟨a.pos - a.side, -a.side, -a.dir⟩]
  | .L5 => [⟨a.pos - a.side, -a.side, -a.dir⟩, ⟨a.pos + a.dir, a.dir, -a.side⟩]

/-- The new open cells and the newly forbidden cells together. -/
def settled (a : OpenCell) : L → Finset Cell
  | .L1 | .L4 | .L5 => {a.pos + a.dir, a.pos - a.side}
  | .L2 | .L3 => {a.pos + a.dir, a.pos - a.side, a.pos + a.dir - a.side}

/-- What the procedure remembers of a twig: its open cells in their order, and the set of all its cells
(dead or open) and forbidden cells. -/
structure Twig where
  openCells : List OpenCell
  known : Finset Cell

/-- One open cell and its L-context: the cell to the left and the three cells below. -/
def start : Twig :=
  ⟨[⟨(0, 0), (0, 1), (-1, 0)⟩], {(0, 0), (-1, 0), (-1, -1), (0, -1), (1, -1)}⟩

/-- Put one of `L1, ..., L5` on the first open cell, which becomes dead. The new open cells go to the end of
the queue; none of them may be a cell or a forbidden cell of the twig. -/
def step (T : Twig) (x : L) : Option Twig :=
  match T.openCells with
  | [] => none
  | a :: rest =>
    if ∀ b ∈ newOpen a x, b.pos ∉ T.known then
      some ⟨rest ++ newOpen a x, T.known ∪ settled a x⟩
    else none

/-- The twig that belongs to a word in `L1, ..., L5`, if every step is allowed. The word determines the
twig, and its length is the number of dead cells. -/
def grow (w : List L) : Option Twig := w.foldlM step start

/-- `w` belongs to a twig with `b` open cells. -/
def HasOpen (w : List L) (b : ℕ) : Prop := ∃ T, grow w = some T ∧ T.openCells.length = b

/-- The cut set `C i`: the twigs with exactly `i` dead cells, and the twigs with fewer than `i` dead cells
and no open cells. -/
def C (i : ℕ) : Set (List L) := {w | (w.length = i ∧ ∃ b, HasOpen w b) ∨ (w.length < i ∧ HasOpen w 0)}

/-! ### The bounds -/

/-- The number of open cells of the twig of `w`. -/
def opens (w : List L) : ℕ := ((grow w).map fun T => T.openCells.length).getD 0

/-- A twig with `d` dead and `b` open cells has the weight `x ^ (d + b - 1) * y ^ d`. This is the number of
finite sequences of twigs from `C i` for which `x` times the product of the weights is `x ^ n * y ^ n`. -/
noncomputable def l (i n : ℕ) : ℕ∞ :=
  {S : List (List L) | (∀ w ∈ S, w ∈ C i) ∧ (S.map fun w => w.length + opens w - 1).sum + 1 = n ∧
    (S.map fun w => w.length).sum = n}.encard

/-- The upper bound for `θ` that comes from `C i`. -/
noncomputable def lam (i : ℕ) : ℝ≥0∞ :=
  limsup (fun n : ℕ => ((l i n : ℕ∞) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop

end KlarnerRivest

open KlarnerRivest Filter Topology in
/-- **The conjecture of Klarner and Rivest is false**: the bounds `lam i` do not tend to `θ`. From some `i` on
they even stay above a number that is larger than `θ`. -/
def Claim : Prop := ¬ Tendsto lam atTop (𝓝 θ) ∧ ∃ c, θ < c ∧ ∀ᶠ i in atTop, c ≤ lam i
