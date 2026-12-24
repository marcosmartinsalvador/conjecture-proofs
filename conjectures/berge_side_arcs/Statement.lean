import Mathlib

/-!
# Berge's strong path partition conjecture when no cycle ties two long paths together

A digraph is a relation `adj` on a finite set `V`, without loops. The definitions of a directed
path, a path partition, its `k`-norm, a `k`-optimal partition, a `k`-colouring and orthogonality
are those of the file `BergePathPartitionConjecture` of `google-deepmind/formal-conjectures`.
Berge (1982) conjectured that every `k`-optimal path partition has an orthogonal `k`-colouring.

New here is `SideArc`: an arc `u → v` that enters a long path (at least `k` vertices) in the
middle: `v` lies on the path, is not its first vertex, and `u` is not the vertex just before it.
The claim is Berge's conjecture for every `k`, when no directed cycle has side arcs into two
different long paths of the partition, and with no condition at all when `k > |V| / 2`.
-/

namespace BergeSideArcs

open Finset

/-- A directed path: a nonempty list of distinct vertices, consecutive ones joined by arcs. -/
def IsDipath {V : Type} (adj : V → V → Prop) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain adj

/-- A path partition: directed paths such that every vertex lies on exactly one of them. -/
def IsPathPartition {V : Type} (adj : V → V → Prop) (P : Finset (List V)) : Prop :=
  (∀ p ∈ P, IsDipath adj p) ∧ ∀ v : V, ∃! p, p ∈ P ∧ v ∈ p

/-- The `k`-norm of a path partition. -/
def kNorm {V : Type} (k : ℕ) (P : Finset (List V)) : ℕ :=
  ∑ p ∈ P, min p.length k

/-- `k`-optimal: a path partition of least `k`-norm. -/
def IsKOptimal {V : Type} (adj : V → V → Prop) (k : ℕ) (P : Finset (List V)) : Prop :=
  IsPathPartition adj P ∧ ∀ Q, IsPathPartition adj Q → kNorm k P ≤ kNorm k Q

/-- `k` pairwise disjoint sets of vertices, none of which contains an arc. -/
def IsKColoring {V : Type} (adj : V → V → Prop) (k : ℕ) (C : Fin k → Set V) : Prop :=
  (∀ i, ∀ u ∈ C i, ∀ v ∈ C i, ¬ adj u v) ∧ ∀ i j, i ≠ j → Disjoint (C i) (C j)

/-- Every path `p` of the partition meets exactly `min |p| k` of the sets. -/
def IsOrthogonal {V : Type} {k : ℕ} (P : Finset (List V)) (C : Fin k → Set V) : Prop :=
  ∀ p ∈ P, Set.ncard {i : Fin k | ∃ v ∈ p, v ∈ C i} = min p.length k

/-- An arc `u → v` is a side arc into `p` if `p` has at least `k` vertices and the vertex `w`
just before `v` on `p` exists and is not `u`. -/
def SideArc {V : Type} (k : ℕ) (p : List V) (u v : V) : Prop :=
  k ≤ p.length ∧ ∃ w, [w, v] <:+: p ∧ w ≠ u

/-- For every directed cycle `c 0 → c 1 → ... → c n → c 0` (distinct vertices), all side arcs
on it enter the same path of `P`. -/
def NoCycleTiesTwoLongPaths {V : Type} (adj : V → V → Prop) (k : ℕ) (P : Finset (List V)) :
    Prop :=
  ∀ (n : ℕ) (c : Fin (n + 1) → V), Function.Injective c → (∀ i, adj (c i) (c (i + 1))) →
    ∀ p ∈ P, ∀ q ∈ P, ∀ i j, SideArc k p (c i) (c (i + 1)) → SideArc k q (c j) (c (j + 1)) →
      p = q

end BergeSideArcs

open BergeSideArcs in
/-- For every finite digraph without loops, every `k ≥ 1` and every `k`-optimal path partition
`P`, there are `k` disjoint stable sets orthogonal to `P` in each of these two cases:
* no directed cycle has side arcs into two different long paths of `P`;
* `2 k` is more than the number of vertices. -/
def Claim : Prop :=
  ∀ (V : Type) [Fintype V] (adj : V → V → Prop), (∀ v, ¬ adj v v) →
    ∀ k : ℕ, 1 ≤ k → ∀ P : Finset (List V), IsKOptimal adj k P →
      NoCycleTiesTwoLongPaths adj k P ∨ Fintype.card V < 2 * k →
        ∃ C : Fin k → Set V, IsKColoring adj k C ∧ IsOrthogonal P C
