import Mathlib

/-!
# Queue-number is not bounded by stack-number

Dujmović and Wood (2005), Open Problem 2: "Is queue-number bounded by stack-number?"
(Heath, Leighton and Rosenberg 1992; Katheder, Kaufmann, Pupyrev and Ueckerdt, Open Problem 1.)

`Claim` is the negative answer: for every `q` there is a finite simple graph with a
3-stack layout and no `q`-queue layout.

Nothing is assumed. An earlier version of this file took three classical theorems about the
Hilbert transform (the `L²` identity, the `L⁴` bound of M. Riesz and Calderón's first
commutator estimate, each for step functions) as premises of `Claim`. They are now proved in
this folder: they are stated in `Classical.lean` and proved in `Bridge2.lean` and
`Bridge5.lean`. So `Claim` is the bare statement.
-/

namespace QueueByStack

/-- A `k`-stack layout of a simple graph `G`: the vertices are placed on a line by an injective
map `pos`, every edge gets one of `k` colours, and no two edges of the same colour cross.
Two edges `ab` and `cd` cross when their ends alternate: `a < c < b < d` on the line. -/
def HasStackLayout {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (pos : V → ℕ) (col : Sym2 V → ℕ), Function.Injective pos ∧
    (∀ e ∈ G.edgeSet, col e < k) ∧
    ∀ a b c d : V, G.Adj a b → G.Adj c d → col s(a, b) = col s(c, d) →
      ¬ (pos a < pos c ∧ pos c < pos b ∧ pos b < pos d)

/-- A `k`-queue layout of a simple graph `G`: the same, except that no two edges of the same
colour nest. Two edges `ab` and `cd` nest when one lies inside the other: `a < c < d < b`. -/
def HasQueueLayout {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (pos : V → ℕ) (col : Sym2 V → ℕ), Function.Injective pos ∧
    (∀ e ∈ G.edgeSet, col e < k) ∧
    ∀ a b c d : V, G.Adj a b → G.Adj c d → col s(a, b) = col s(c, d) →
      ¬ (pos a < pos c ∧ pos c < pos d ∧ pos d < pos b)

/-- Queue-number is not bounded by stack-number: for every `q` there is a finite simple graph
with a 3-stack layout and no `q`-queue layout. -/
def NoBound : Prop :=
  ∀ q : ℕ, ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    HasStackLayout G 3 ∧ ¬ HasQueueLayout G q

end QueueByStack

/-- Queue-number is not bounded by stack-number: for every `q` there is a finite simple graph
with a 3-stack layout and no `q`-queue layout. -/
def Claim : Prop := QueueByStack.NoBound
