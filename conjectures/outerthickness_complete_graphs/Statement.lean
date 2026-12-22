import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Outerthickness of complete graphs: K_{4t-1} for t ≡ 1 (mod 3) and for composite t - 1

**Source of the problem.** Y. Okada, Y. Otachi, L. Volk, *On Edge-Disjoint Maximal Outerplanar
Graphs*, arXiv:2601.05885v1 (9 January 2026): "Guy and Nowakowski determined the outerthickness
of K_n in most cases, but as they stated in the follow-up paper, the case of n ≡ 3 mod 4
actually remains open." The *outerthickness* of a graph is the least number of outerplanar
graphs whose union is the graph. The formula attributed to Guy and Nowakowski (1990) predicts
outerthickness t for K_{4t-1}, t ≥ 3. The lower bound t is a count of edges (an outerplanar
graph on n vertices has at most 2n - 3 edges). So the open question is:

> for every t ≥ 3, is K_{4t-1} the union of t outerplanar graphs?

**What is stated here** is the upper bound for three families of t:

(A) every t ≥ 4 with t ≡ 1 (mod 3): writing t = 3j + 1 with j ≥ 1, the graph
K_{4t-1} = K_{12j+3} is the union of 3j + 1 graphs, each of which can be drawn with its
vertices on a circle and its edges as chords, no two chords crossing;

(B) every t with t - 1 = u * d, where u ≥ 4, u ≠ 6, and d ≥ 5 is odd: K_{4(ud)+3} is the
union of ud + 1 such graphs;

(C) every t with m = t - 1 ≥ 22 such that m is not a prime, not twice a prime and not a
power of 2: K_{4m+3} is the union of m + 1 such graphs.

A graph with such a drawing is outerplanar: the drawing is a plane drawing with every vertex on
the outer face. (The converse also holds, but it is not needed.) So each part of `Claim` gives
outerthickness at most t for the K_{4t-1} it names, hence exactly t by the count above. The
count and the notion "outerplanar" itself are not formalised; `Claim` is the combinatorial
statement below, nothing more.

This is a partial result: the question stays open for t - 1 a prime at least 23, twice a prime
at least 11, or a power of 2 at least 32, and the values t - 1 ≤ 21 not covered by (A) or (B)
are only in the written proof (see PROOF.md in this folder). Earlier versions of this file stated
only (A), and before that only the case j = 3w of (A), with the same definitions.
-/

namespace Outerthickness

/-- A *circular drawing* of a graph on `Fin n`: the vertices are placed at distinct positions
`pos v` along a circle (only the order of the positions matters), and no two edges cross.
Two chords cross exactly when their four ends are distinct and alternate around the circle,
that is, when one can name the ends `x, y` and `u, v` so that
`pos x < pos u < pos y < pos v`. Since adjacency is symmetric and both edges are arbitrary,
forbidding this pattern for all `x y u v` forbids every crossing. -/
def HasCircularDrawing {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ pos : Fin n → ℕ, Function.Injective pos ∧
    ∀ x y u v : Fin n, G.Adj x y → G.Adj u v →
      ¬ (pos x < pos u ∧ pos u < pos y ∧ pos y < pos v)

/-- The complete graph on `n` vertices is the union of `t` graphs, each with a circular
drawing: every pair of distinct vertices is an edge of at least one of the `t` graphs. -/
def CoveredByCircular (n t : ℕ) : Prop :=
  ∃ parts : Fin t → SimpleGraph (Fin n),
    (∀ i, HasCircularDrawing (parts i)) ∧
    ∀ x y : Fin n, x ≠ y → ∃ i, (parts i).Adj x y

end Outerthickness

/-- **Claim.** (A) For every `j ≥ 1` the complete graph on `12 j + 3` vertices is the union of
`3 j + 1` graphs with circular drawings. (B) For all `u ≥ 4` with `u ≠ 6` and every odd
`d ≥ 5`, the complete graph on `4 u d + 3` vertices is the union of `u d + 1` graphs with
circular drawings. (C) For every `m ≥ 22` that is not a prime, not twice a prime and not a
power of 2, the complete graph on `4 m + 3` vertices is the union of `m + 1` graphs with
circular drawings. -/
def Claim : Prop :=
  (∀ j : ℕ, 1 ≤ j → Outerthickness.CoveredByCircular (12 * j + 3) (3 * j + 1)) ∧
  (∀ u d : ℕ, 4 ≤ u → u ≠ 6 → 5 ≤ d → d % 2 = 1 →
    Outerthickness.CoveredByCircular (4 * (u * d) + 3) (u * d + 1)) ∧
  (∀ m : ℕ, 22 ≤ m → ¬ m.Prime → (∀ p, p.Prime → m ≠ 2 * p) → (∀ k, m ≠ 2 ^ k) →
    Outerthickness.CoveredByCircular (4 * m + 3) (m + 1))
