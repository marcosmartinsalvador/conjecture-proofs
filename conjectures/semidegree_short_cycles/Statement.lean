import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Short directed cycles: the semidegree case of the Caccetta-Häggkvist conjecture for length 4

Caccetta and Häggkvist (1978): a digraph on `n` points whose out-degrees are all at least `r` has a directed cycle of
length at most `⌈n / r⌉`. Behzad, Chartrand and Wall (1970) asked it for digraphs with all in- and out-degrees equal to `r`.

`Claim` has two parts:

* if all in-degrees and all out-degrees are at least `r ≥ 1` and `n ≤ 4 r`, there is a directed cycle of length at most `4`;
* the neighbourhood theorem behind it: if there is no directed cycle of length at most `2 j`, then some vertex `v` reaches
  in at most `j + 1` steps at least `j + 1` times as many other vertices as its out-degree. For `j = 1` this is Seymour's
  second neighbourhood conjecture.
-/

/-- A directed cycle of length `k`: `k` different vertices, each with an arc to the next one, and the last to the first.
(`k = 1` is a loop, `k = 2` a pair of opposite arcs.) -/
def HasCycle {V : Type} (G : Digraph V) (k : ℕ) : Prop :=
  ∃ c : ZMod k → V, Function.Injective c ∧ ∀ i, G.Adj (c i) (c (i + 1))

/-- `Walk G s v w`: there is a directed walk with `s` arcs from `v` to `w`. -/
def Walk {V : Type} (G : Digraph V) : ℕ → V → V → Prop
  | 0, v, w => v = w
  | s + 1, v, w => ∃ u, G.Adj v u ∧ Walk G s u w

/-- Minimum in- and out-degree at least a quarter of the order forces a directed cycle of length at most `4`. -/
def SemidegreeQuarter : Prop :=
  ∀ (V : Type) [Finite V] [Nonempty V] (G : Digraph V) (r : ℕ), 1 ≤ r → Nat.card V ≤ 4 * r →
    (∀ v, r ≤ Nat.card {w // G.Adj v w}) → (∀ v, r ≤ Nat.card {u // G.Adj u v}) →
    ∃ k, 1 ≤ k ∧ k ≤ 4 ∧ HasCycle G k

/-- The neighbourhood theorem, for every `j ≥ 1`. -/
def Neighbourhoods : Prop :=
  ∀ (V : Type) [Finite V] [Nonempty V] (G : Digraph V) (j : ℕ), 1 ≤ j →
    (∀ k, 1 ≤ k → k ≤ 2 * j → ¬ HasCycle G k) →
    ∃ v, (j + 1) * Nat.card {w // G.Adj v w} ≤
      Nat.card {w // w ≠ v ∧ ∃ s, s ≤ j + 1 ∧ Walk G s v w}

def Claim : Prop := SemidegreeQuarter ∧ Neighbourhoods
