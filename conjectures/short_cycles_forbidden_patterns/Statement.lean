import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic

/-- A directed cycle of length `m`: different vertices `v 0 → v 1 → ⋯ → v (m - 1) → v 0`.
(`m = 1` is a loop, `m = 2` a pair of opposite arcs.) -/
def Digraph.HasDirectedCycle {V : Type} (D : Digraph V) (m : ℕ) : Prop :=
  ∃ v : ZMod m → V, Function.Injective v ∧ ∀ i, D.Adj (v i) (v (i + 1))

/-- The number of arcs out of `x`. -/
noncomputable def Digraph.outDegree {V : Type} (D : Digraph V) (x : V) : ℕ :=
  {y | D.Adj x y}.ncard

/-- `D` contains `P` as an induced subdigraph. -/
def Digraph.HasInduced {V : Type} {k : ℕ} (D : Digraph V) (P : Digraph (Fin k)) : Prop :=
  ∃ f : Fin k → V, Function.Injective f ∧ ∀ i j, D.Adj (f i) (f j) ↔ P.Adj i j

/-- The digraph on `0, …, k - 1` with the given arcs. -/
def pattern (k : ℕ) (arcs : List (ℕ × ℕ)) : Digraph (Fin k) where
  Adj i j := (i.val, j.val) ∈ arcs

/-- A transitive triangle `0 → 1 → 2`, `0 → 2` and an arc `3 → 1` into its middle vertex. -/
def inPendant : Digraph (Fin 4) := pattern 4 [(0, 1), (1, 2), (0, 2), (3, 1)]

/-- A transitive triangle `0 → 1 → 2`, `0 → 2` and an arc `1 → 3` out of its middle vertex. -/
def outPendant : Digraph (Fin 4) := pattern 4 [(0, 1), (1, 2), (0, 2), (1, 3)]

/-- The quasi-`k`-cycle: a path `0 → 1 → ⋯ → k - 1` and the arc `0 → k - 1`. -/
def quasiCycle (k : ℕ) : Digraph (Fin k) where
  Adj i j := j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = k)

/-- The in-fan: a path `0 → 1 → 2` and arcs from its three vertices to `3`. -/
def inFan : Digraph (Fin 4) := pattern 4 [(0, 1), (1, 2), (0, 3), (1, 3), (2, 3)]

/-- The squared path: `0 → 1 → 2 → 3`, `0 → 2`, `1 → 3`. -/
def squaredPath : Digraph (Fin 4) := pattern 4 [(0, 1), (1, 2), (2, 3), (0, 2), (1, 3)]

/-- **The Caccetta–Häggkvist conjecture (1978) for digraphs with a few small patterns left out, every `l ≥ 3`.**
Let `D` be a digraph on `n` vertices without a directed cycle of length at most `l`. If `D` has no induced in-pendant and
no induced quasi-`k`-cycle, `4 ≤ k ≤ l + 1`, and at least one of the out-pendant, the in-fan and the squared path is
not an induced subdigraph of `D` either, then some vertex has out-degree at most `(n - 1) / l`.

With the out-pendant as the missing pattern, this is Razborov's theorem (2012) for `l = 3`, and for `l ≥ 4` it answers the
question of Bai (2014), whose theorem leaves out one more pattern, the double 3-path. -/
def Claim : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (D : Digraph V) (l : ℕ), 3 ≤ l →
    (∀ m, 1 ≤ m → m ≤ l → ¬ D.HasDirectedCycle m) →
    ¬ D.HasInduced inPendant →
    (∀ k, 4 ≤ k → k ≤ l + 1 → ¬ D.HasInduced (quasiCycle k)) →
    (¬ D.HasInduced outPendant ∨ ¬ D.HasInduced inFan ∨ ¬ D.HasInduced squaredPath) →
    ∃ x, l * D.outDegree x < Fintype.card V
