import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ZMod.Basic

/-!
# The Berge-Fulkerson conjecture for graphs on simple surfaces

**Source.** C. Berge and D. R. Fulkerson (D. R. Fulkerson, *Blocking and anti-blocking pairs of polyhedra*,
Math. Programming 1 (1971), 168-194): every cubic graph without bridges has six perfect matchings that together
contain every edge exactly twice. M. Albertson asked (B. Mohar's list of problems, "Berge-Fulkerson conjecture",
2001) if this is easier for graphs on the torus.

**What is stated here:** it is true for every graph on a closed surface of Euler characteristic at least 0: the
sphere, the projective plane, the torus and the Klein bottle. And for every other closed surface it is true if it
is true for the graphs with a bounded number of vertices, 120 times the absolute value of the Euler characteristic.

A cubic graph is drawn in a closed surface, cut into discs, exactly if there are closed walks, the boundaries of
the discs, that use each corner once. A corner is a vertex with two of its three edges. Glue a disc along each walk:
the three corners at a vertex close up around it.
-/

namespace BergeFulkerson

variable {V : Type}

/-- The graph `G` has three edges at every vertex, it is connected, and it has no bridge. -/
structure IsBridgelessCubic [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  cubic : G.IsRegularOfDegree 3
  connected : G.Connected
  bridgeless : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e

/-- Six perfect matchings that together contain every edge exactly twice. -/
def HasSixMatchings (G : SimpleGraph V) : Prop :=
  ∃ M : Fin 6 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧ ∀ e ∈ G.edgeSet, {i | e ∈ (M i).edgeSet}.ncard = 2

/-- The cubic graph `G` is drawn in a closed surface, with the discs `F`. The boundary of the disc `f` is a closed
walk with `len f` steps. It never turns back, and every corner lies on these walks exactly once. -/
structure SurfaceDrawing (G : SimpleGraph V) (F : Type) where
  len : F → ℕ
  len_pos : ∀ f, 0 < len f
  walk : (f : F) → ZMod (len f) → V
  adj : ∀ f i, G.Adj (walk f i) (walk f (i + 1))
  turn : ∀ f i, walk f (i - 1) ≠ walk f (i + 1)
  corner : ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → ∃! p : (f : F) × ZMod (len f),
    walk p.1 p.2 = v ∧ s(walk p.1 (p.2 - 1), walk p.1 (p.2 + 1)) = s(u, w)

/-- `G` is drawn, cut into discs, in a closed surface with vertices - edges + discs at least `x`. -/
def DrawnWithEulerCharAtLeast [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℤ) : Prop :=
  ∃ (F : Type) (_ : Fintype F) (_ : SurfaceDrawing G F),
    x ≤ (Fintype.card V : ℤ) - G.edgeFinset.card + Fintype.card F

end BergeFulkerson

open BergeFulkerson in
/-- First: every connected cubic graph without bridges on the sphere, the projective plane, the torus or the Klein
bottle has six perfect matchings that contain every edge exactly twice. Second, for every number `c`: if all such
graphs with at most `120 c` vertices have them, then so have all such graphs on the surfaces of Euler
characteristic at least `-c`. -/
def Claim : Prop :=
  (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsBridgelessCubic G → DrawnWithEulerCharAtLeast G 0 → HasSixMatchings G) ∧
  ∀ c : ℕ,
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBridgelessCubic G → Fintype.card V ≤ 120 * c → HasSixMatchings G) →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBridgelessCubic G → DrawnWithEulerCharAtLeast G (-c) → HasSixMatchings G
