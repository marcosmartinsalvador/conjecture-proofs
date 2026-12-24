import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic

/-!
Common definitions for the proof (the public statement is in `Statement.lean`).

A cubic multigraph on `V`: every vertex `v` has three darts `(v,0), (v,1), (v,2)`; `mate` sends a dart to the
other end of its edge. The corner `(v,i)` is the corner at `v` between the two darts other than `(v,i)`.
-/

namespace BFS

abbrev Dart (V : Type) := V × Fin 3

/-- A cubic multigraph on the vertex set `V`. -/
structure Cubic (V : Type) where
  mate : Dart V → Dart V
  invol : ∀ d, mate (mate d) = d
  ne : ∀ d, mate d ≠ d

variable {V : Type}

/-- Number of edges between `X` and the rest is at least 2, for every set `X` that is neither empty nor everything:
the graph is connected and has no bridge. -/
def Cubic.TwoConn (G : Cubic V) [Fintype V] [DecidableEq V] : Prop :=
  ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ →
    2 ≤ (Finset.univ.filter fun d : Dart V => d.1 ∈ X ∧ (G.mate d).1 ∉ X).card

/-- A labelling of the corners, constant along faces, with at least `|V|/2` labels: along each edge the two labels
seen at the one end are the two labels seen at the other end. -/
def Cubic.Faces (G : Cubic V) [Fintype V] : Prop :=
  ∃ (F : Type) (_ : Fintype F) (face : V × Fin 3 → F), Function.Surjective face ∧
    (∀ d : Dart V, s(face (d.1, d.2 + 1), face (d.1, d.2 + 2)) =
      s(face ((G.mate d).1, (G.mate d).2 + 1), face ((G.mate d).1, (G.mate d).2 + 2))) ∧
    Fintype.card V ≤ 2 * Fintype.card F

/-- Six perfect matchings, every edge in exactly two: `L d` is the pair of matchings that contain the edge of `d`. -/
def Cubic.BF (G : Cubic V) : Prop :=
  ∃ L : Dart V → Finset (Fin 6), (∀ d, L (G.mate d) = L d) ∧ (∀ d, (L d).card = 2) ∧
    ∀ v i j, i ≠ j → Disjoint (L (v, i)) (L (v, j))

/-- The same for the graph without the edges of a matching `S`. `S v = some i`: the dart `(v,i)` is deleted.
At an end of a deleted edge the two other edges carry the same pair. `L` of a deleted dart means nothing. -/
def Cubic.DelBF (G : Cubic V) (S : V → Option (Fin 3)) : Prop :=
  ∃ L : Dart V → Finset (Fin 6), (∀ d, L (G.mate d) = L d) ∧ (∀ d, S d.1 ≠ some d.2 → (L d).card = 2) ∧
    (∀ v, S v = none → ∀ i j, i ≠ j → Disjoint (L (v, i)) (L (v, j))) ∧
    (∀ v i, S v = some i → ∀ j k, j ≠ i → k ≠ i → L (v, j) = L (v, k))

/-- A patch with `n` vertices: `pm p i = some (q, j)` if the dart `(p,i)` is joined to `(q,j)` inside the patch, `none` if it goes out. -/
structure Patch (n : ℕ) where
  pm : Fin n → Fin 3 → Option (Fin n × Fin 3)

/-- The patch sits in `G`: different vertices go to different vertices, darts at `p` to darts at `f p`, inner edges to edges.
(Two darts that go out may be joined to each other in `G`.) -/
structure Patch.Emb {n : ℕ} (P : Patch n) (G : Cubic V) where
  f : Fin n → V
  inj : Function.Injective f
  g : Fin n → Equiv.Perm (Fin 3)
  edge : ∀ p i q j, P.pm p i = some (q, j) → G.mate (f p, g p i) = (f q, g q j)

end BFS
