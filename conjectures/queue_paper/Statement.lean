import Mathlib

/-!
# Queue-number, stack-number and treewidth

Definitions and main statements of the paper by Martín Salvador and Wood on
queue-number, stack-number and treewidth. Numbers in comments (Theorem 1.1,
Lemma 2.1, ...) are the numbers used in that paper.

All graphs are finite and simple.
-/

namespace QueuePaper

open SimpleGraph

/-! ## Section 1: stack layouts, queue layouts, mixed layouts -/

section Layouts

variable {V : Type}

/-- A set of edges is a *stack* if no two of its edges cross. -/
def IsStack [LinearOrder V] (S : Set (Sym2 V)) : Prop :=
  ∀ a b c d : V, s(a, b) ∈ S → s(c, d) ∈ S → ¬ (a < c ∧ c < b ∧ b < d)

/-- A set of edges is a *queue* if no two of its edges nest. -/
def IsQueue [LinearOrder V] (S : Set (Sym2 V)) : Prop :=
  ∀ a b c d : V, s(a, b) ∈ S → s(c, d) ∈ S → ¬ (a < c ∧ c < d ∧ d < b)

/-- The edges of `G` that are given colour `i`. -/
def edgeClass (G : SimpleGraph V) {ι : Type} (col : Sym2 V → ι) (i : ι) : Set (Sym2 V) :=
  {e | e ∈ G.edgeSet ∧ col e = i}

/-- `G` has a `k`-stack layout: a linear order of the vertices and a partition of the
edges into at most `k` stacks. -/
def HasStackLayout (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (_ : LinearOrder V) (col : Sym2 V → Fin k), ∀ i, IsStack (edgeClass G col i)

/-- `G` has a `k`-queue layout: a linear order of the vertices and a partition of the
edges into at most `k` queues. -/
def HasQueueLayout (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (_ : LinearOrder V) (col : Sym2 V → Fin k), ∀ i, IsQueue (edgeClass G col i)

/-- `G` has a mixed layout with at most `s` stacks and at most `q` queues. -/
def HasMixedLayout (G : SimpleGraph V) (s q : ℕ) : Prop :=
  ∃ (_ : LinearOrder V) (col : Sym2 V → Fin s ⊕ Fin q),
    (∀ i, IsStack (edgeClass G col (.inl i))) ∧ ∀ i, IsQueue (edgeClass G col (.inr i))

/-- The stack-number `sn(G)`: the least `k ≥ 1` such that `G` has a `k`-stack layout. -/
noncomputable def stackNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | 1 ≤ k ∧ HasStackLayout G k}

/-- The queue-number `qn(G)`: the least `k ≥ 1` such that `G` has a `k`-queue layout. -/
noncomputable def queueNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | 1 ≤ k ∧ HasQueueLayout G k}

/-- The mixed number: the least total number of stacks and queues in a mixed layout. -/
noncomputable def mixedNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | 1 ≤ k ∧ ∃ s q, s + q = k ∧ HasMixedLayout G s q}

end Layouts

/-! ## Section 1: tree-decompositions and treewidth -/

/-- A tree-decomposition of `G`: a finite tree and a bag for each of its nodes, such that
the nodes whose bags contain a given vertex induce a nonempty connected subtree, and every
edge lies in some bag. (`Connected` includes nonempty.) -/
structure TreeDecomposition {V : Type} (G : SimpleGraph V) where
  Node : Type
  finite : Finite Node
  tree : SimpleGraph Node
  isTree : tree.IsTree
  bag : Node → Finset V
  connected : ∀ v, (tree.induce {t | v ∈ bag t}).Connected
  edge : ∀ v w, G.Adj v w → ∃ t, v ∈ bag t ∧ w ∈ bag t

/-- The treewidth `tw(G)`: the least `k` such that `G` has a tree-decomposition of width at
most `k`, that is, with at most `k + 1` vertices in every bag. -/
noncomputable def treewidth {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : TreeDecomposition G, ∀ t, (T.bag t).card ≤ k + 1}

/-- `Q(k)`, the supremum of the queue-numbers of the graphs with treewidth at most `k`. -/
noncomputable def Q (k : ℕ) : ℕ∞ :=
  ⨆ (V : Type) (_ : Finite V) (G : SimpleGraph V) (_ : treewidth G ≤ k), (queueNumber G : ℕ∞)

/-! ## Section 1: subdivisions -/

/-- The vertices of a walk other than its two ends. -/
def interior {V : Type} {G : SimpleGraph V} {v w : V} (p : G.Walk v w) : Set V :=
  {x | x ∈ p.support ∧ x ≠ v ∧ x ≠ w}

/-- `G'` is a subdivision of `G`. The vertices of `G` sit in `G'` through `emb`, each edge
`vw` of `G` is replaced by a path of `G'` from `v` to `w`, interior vertices of the paths are
new vertices, paths of distinct edges share no interior vertex, and `G'` has no other vertices
or edges. -/
structure Subdivision {V V' : Type} (G : SimpleGraph V) (G' : SimpleGraph V') where
  emb : V → V'
  emb_injective : Function.Injective emb
  path : ∀ {v w : V}, G.Adj v w → G'.Walk (emb v) (emb w)
  isPath : ∀ {v w : V} (h : G.Adj v w), (path h).IsPath
  path_symm : ∀ {v w : V} (h : G.Adj v w), path h.symm = (path h).reverse
  interior_new : ∀ {v w : V} (h : G.Adj v w), ∀ x ∈ interior (path h), x ∉ Set.range emb
  interior_disjoint : ∀ {v w v' w' : V} (h : G.Adj v w) (h' : G.Adj v' w'),
    s(v, w) ≠ s(v', w') → Disjoint (interior (path h)) (interior (path h'))
  vertex : ∀ x, x ∈ Set.range emb ∨ ∃ (v w : V) (h : G.Adj v w), x ∈ interior (path h)
  edge : ∀ e ∈ G'.edgeSet, ∃ (v w : V) (h : G.Adj v w), e ∈ (path h).edges

/-- The number of subdivision vertices on an edge of `G`. -/
def Subdivision.count {V V' : Type} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (S : Subdivision G G') {v w : V} (h : G.Adj v w) : ℕ :=
  (S.path h).length - 1

/-! ## Section 2: monotone colourings -/

/-- The bipartite graph with left vertices `X`, right vertices `Y` and edge set `E`. -/
def bipartiteGraph {X Y : Type} (E : X → Y → Prop) : SimpleGraph (X ⊕ Y) where
  Adj
    | .inl x, .inr y => E x y
    | .inr y, .inl x => E x y
    | _, _ => False
  symm := ⟨by rintro (x | y) (x' | y') h <;> exact h⟩
  loopless := ⟨by rintro (x | y) h <;> exact h⟩

/-- `φ` is a monotone colouring of the bipartite graph `E`, for the given orders of the left
and of the right vertices. (Values of `φ` outside `E` play no role.) -/
def IsMonotone {X Y κ : Type} [LinearOrder X] [LinearOrder Y] (E : X → Y → Prop)
    (φ : X → Y → κ) : Prop :=
  ∀ x y x' y', E x y → E x' y' → φ x y = φ x' y' → y < y' → x ≤ x'

/-- The colours that `φ` uses on the edges `E`. -/
def usedColours {X Y κ : Type} (E : X → Y → Prop) (φ : X → Y → κ) : Set κ :=
  {c | ∃ x y, E x y ∧ φ x y = c}

/-! ## Section 2: the tree `T` and the graph `G_D` -/

/-- `L = 2^D` -/
def L (D : ℕ) : ℕ := 2 ^ D
/-- `N = 3 D^3` -/
def N (D : ℕ) : ℕ := 3 * D ^ 3
/-- `k₀ = D N = 3 D^4` -/
def k₀ (D : ℕ) : ℕ := D * N D
/-- `M = 2 k₀ L^2` -/
def M (D : ℕ) : ℕ := 2 * k₀ D * L D ^ 2

/-- Names for the nodes of `T`: the root, and the child `(p, K, i)` of a node `p` with kept
set `K` and index `i`. The members of `K` are left vertices of ancestors of `p` (or of `p`
itself). No two of these have the same depth, so `K` is written as a set of depths. -/
inductive Node : Type
  | root : Node
  | child (p : Node) (K : Finset ℕ) (i : ℕ) : Node

namespace Node

/-- The depth of a node. -/
def depth : Node → ℕ
  | root => 0
  | child p _ _ => p.depth + 1

/-- The node at depth `s` on the path from the root to `p` (and `p` itself if `s` exceeds the
depth of `p`). -/
def anc : Node → ℕ → Node
  | root, _ => root
  | child p K i, s => if s ≤ p.depth then p.anc s else child p K i

/-- The depths of the members of the active set of a node: empty at the root, and the kept
set together with the new left vertex at any other node. -/
def act : Node → Finset ℕ
  | root => ∅
  | child p K _ => insert (p.depth + 1) K

/-- The active set `A_p`, as a set of nodes: the member of depth `s` stands for `z_u`, where
`u` is the node of depth `s` on the path from the root to `p`. -/
noncomputable def active (p : Node) : Set Node :=
  {u | ∃ s ∈ p.act, u = p.anc s}

/-- The nodes that belong to `T`: a node of depth less than `L` has the children `(p, K, i)`
with `K ⊆ A_p`, `|K| ≤ k₀ - 1` and `M` values of `i`. -/
def InTree (D : ℕ) : Node → Prop
  | root => True
  | child p K i => p.InTree D ∧ p.depth < L D ∧ K ⊆ p.act ∧ K.card + 1 ≤ k₀ D ∧ i < M D

end Node

/-- `P`: the nodes of `T` other than the root. -/
def P (D : ℕ) : Type := {p : Node // p.InTree D ∧ p ≠ .root}

/-- The left vertices `z_p`, one for each `p ∈ P`. -/
structure Left (D : ℕ) where
  node : P D

/-- The right vertices `y_p`, one for each `p ∈ P`. -/
structure Right (D : ℕ) where
  node : P D

/-- The edges of `G_D`: `y_p` is joined to the vertices of the active set `A_p`. -/
def Edge (D : ℕ) (x : Left D) (y : Right D) : Prop :=
  x.node.1 ∈ y.node.1.active

/-- The graph `G_D`. -/
def GD (D : ℕ) : SimpleGraph (Left D ⊕ Right D) := bipartiteGraph (Edge D)

/-! ## The statements

`2 ^ (D - 2)` is a real number, equal to `1/2` for `D = 1`, so the exponent is an integer.
`Nat.clog 2 n` is the logarithm of `n` to base 2, rounded up. -/

/-- Theorem 1.1. -/
def Theorem_1_1 : Prop :=
  ∀ q : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    G.IsBipartite ∧ stackNumber G ≤ 3 ∧ q < queueNumber G

/-- The equivalence of Katheder, Kaufmann, Pupyrev and Ueckerdt that gives Corollary 1.2:
queue-number is bounded by a function of mixed number; queue-number is bounded by a function of
stack-number; graphs with a mixed 1-stack 1-queue layout have bounded queue-number. -/
def MixedEquivalence : Prop :=
  List.TFAE [
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V), queueNumber G ≤ f (mixedNumber G),
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V), queueNumber G ≤ f (stackNumber G),
    ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V), HasMixedLayout G 1 1 →
      queueNumber G ≤ c]

/-- Corollary 1.2. -/
def Corollary_1_2 : Prop :=
  ∀ q : ℕ, ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
    HasMixedLayout G 1 1 ∧ q < queueNumber G

/-- Theorem 1.3, for the graph `G_D` of Section 2. -/
def Theorem_1_3 : Prop :=
  ∀ D : ℕ, 1 ≤ D → (GD D).IsBipartite ∧ treewidth (GD D) ≤ 3 * D ^ 4 ∧
    (2 : ℝ) ^ ((D : ℤ) - 2) ≤ queueNumber (GD D)

open scoped ENNReal in
/-- Inequality (1). -/
def Inequality_1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (2 : ℝ≥0∞) ^ ((⌊((k : ℝ) / 3) ^ (1 / 4 : ℝ)⌋₊ : ℤ) - 2) ≤ (Q k : ℝ≥0∞)

/-- The consequence stated before Theorem 1.3: no polynomial is an upper bound on `Q(k)`. -/
def NoPolynomialBound : Prop :=
  ¬ ∃ C d : ℕ, ∀ k : ℕ, 1 ≤ k → Q k ≤ ((C * k ^ d : ℕ) : ℕ∞)

/-- Lemma 1.4 (Dujmović and Wood). -/
def Lemma_1_4 : Prop :=
  ∀ (V V' : Type) [Finite V] [Finite V'] (G : SimpleGraph V) (G' : SimpleGraph V')
    (S : Subdivision G G') (t : ℕ), 1 ≤ t →
    (∀ (v w : V) (h : G.Adj v w), S.count h ≤ t) →
    (queueNumber G : ℝ) ≤ 1 / 2 * (2 * queueNumber G' + 2) ^ (2 * t) - 1

/-- Theorem 1.5 (Ganley and Heath). -/
def Theorem_1_5 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V) (k : ℕ), treewidth G ≤ k → stackNumber G ≤ k + 1

/-- Theorem 1.6 (Dujmović and Wood). -/
def Theorem_1_6 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), 2 ≤ stackNumber G →
    ∃ (V' : Type) (_ : Finite V') (G' : SimpleGraph V') (S : Subdivision G G'),
      (∀ (v w : V) (h : G.Adj v w), S.count h = 2 * Nat.clog 2 (stackNumber G) - 2) ∧
      HasStackLayout G' 3

/-- Lemma 2.1 (Pemmaraju), with the `2q` pairs of a queue and a direction as colours. -/
def Lemma_2_1 : Prop :=
  ∀ (X Y : Type) (E : X → Y → Prop) (q : ℕ), 1 ≤ q → HasQueueLayout (bipartiteGraph E) q →
    ∃ (_ : LinearOrder X) (_ : LinearOrder Y) (φ : X → Y → Fin q × Bool), IsMonotone E φ

/-- Lemma 2.2. -/
def Lemma_2_2 : Prop :=
  ∀ (X Y κ : Type) [LinearOrder X] [LinearOrder Y] (E : X → Y → Prop) (φ : X → Y → κ),
    IsMonotone E φ →
    (∀ (z z' : X) (y y' : Y) (c : κ), z < z' → E z y → φ z y = c → E z' y' → φ z' y' = c →
      y ≤ y') ∧
    (∀ (x : X) (y₁ y₂ : Y) (d : κ), E x y₁ → φ x y₁ = d → E x y₂ → φ x y₂ = d →
      ∀ (x' : X) (y : Y), E x' y → φ x' y = d → y₁ < y → y < y₂ → x' = x)

/-- Theorem 2.3. -/
def Theorem_2_3 : Prop :=
  ∀ D : ℕ, 1 ≤ D → treewidth (GD D) ≤ 3 * D ^ 4 ∧
    ∀ [LinearOrder (Left D)] [LinearOrder (Right D)] (κ : Type) (φ : Left D → Right D → κ),
      IsMonotone (Edge D) φ → 2 ^ (D - 1) ≤ (usedColours (Edge D) φ).ncard

/-- Lemma 2.4, with the tree-decomposition itself, and the fact that `G_D` is finite. -/
def Lemma_2_4 : Prop :=
  ∀ D : ℕ, 1 ≤ D → Finite (Left D ⊕ Right D) ∧
    ∃ T : TreeDecomposition (GD D), ∀ t, (T.bag t).card ≤ 3 * D ^ 4 + 1

/-- Proposition 4.1. -/
def Proposition_4_1 : Prop :=
  ∀ D : ℕ, 1 ≤ D → queueNumber (GD D) ≤ 2 ^ D

/-- Proposition 4.2. -/
def Proposition_4_2 : Prop :=
  (∀ D : ℕ, 19 ≤ D → 3 * D ^ 4 - 1 ≤ treewidth (GD D)) ∧
  (fun D => (treewidth (GD D) : ℝ)) =Θ[Filter.atTop] fun D : ℕ => (D : ℝ) ^ 4

open scoped ENNReal in
/-- The lower bound in the last display of Section 4: `Q(k)` is at least `2` to the power
`Ω(k^(1/4))`. -/
def FinalLowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop,
    (2 : ℝ≥0∞) ^ (c * (k : ℝ) ^ (1 / 4 : ℝ)) ≤ (Q k : ℝ≥0∞)

end QueuePaper

open QueuePaper in
/-- All numbered statements of Sections 1, 2 and 4, and the known results on graphs that the proofs
use.
(The lemmas of Section 3 are steps of the proof of Theorem 2.3; they are in the proof files.) -/
def Claim : Prop :=
  Theorem_1_1 ∧ MixedEquivalence ∧ Corollary_1_2 ∧ Theorem_1_3 ∧ Inequality_1 ∧
  NoPolynomialBound ∧ Lemma_1_4 ∧ Theorem_1_5 ∧ Theorem_1_6 ∧ Lemma_2_1 ∧ Lemma_2_2 ∧
  Theorem_2_3 ∧ Lemma_2_4 ∧ Proposition_4_1 ∧ Proposition_4_2 ∧ FinalLowerBound
