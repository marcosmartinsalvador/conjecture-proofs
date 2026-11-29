import Mathlib

/-!
# Flag layered families of triples with almost twice as many layers as vertices

Source of the definitions: B. Benedetti and G. Menara, *Diameter bounds for complexes
that are close to flag or close to normal*, arXiv:2611.08071v1 (5 Nov 2026), Sections 2
and 7.

* "a 1-layered family of r-sets is a set of r-subsets of a finite set, partitioned into
  nonempty layers L_0, ..., L_N, such that for every nonempty S the set of t with
  S ⊆ F for some F ∈ L_t is an interval" (`IsOneLayered`);
* such a family "is flag if no facet lies in an (r+1)-clique of the graph whose edges
  are the pairs of vertices contained in a common facet" (`IsFlag`).

Their Conjecture 7.1 says that a flag 1-layered family of r-subsets of an m-set has at
most `m - r + 1` layers. It is false: a family with r = 3, m = 30 and 29 layers was
published on 29 Nov 2026 (pull request 112799 of `lefttosolve2/open-math-agents`).
That disproof is not ours.

`Claim` is a stronger statement about how the conjecture fails for r = 3: for every
k ≥ 1 there is a flag 1-layered family of 3-subsets of an m-set with N layers and
`2 * k * m < k * N + m`, that is, `N > (2 - 1/k) * m`. The conjecture would give
`N ≤ m - 2`.
-/

/-- `L t` is the set of members of layer `t` of a family of `r`-subsets of `V` with `N`
layers. The family is 1-layered: every layer is nonempty, every member has `r` elements,
no set is a member of two layers, and for every nonempty `S` the layers that have a
member containing `S` form an interval. -/
def IsOneLayered {V : Type} (r : ℕ) {N : ℕ} (L : Fin N → Set (Finset V)) : Prop :=
  (∀ t, (L t).Nonempty) ∧
  (∀ t, ∀ F ∈ L t, F.card = r) ∧
  (∀ t t', ∀ F, F ∈ L t → F ∈ L t' → t = t') ∧
  (∀ S : Finset V, S.Nonempty → ∀ a b c : Fin N, a ≤ b → b ≤ c →
    (∃ F ∈ L a, S ⊆ F) → (∃ F ∈ L c, S ⊆ F) → ∃ F ∈ L b, S ⊆ F)

/-- Two different vertices are adjacent if some member of the family contains both. -/
def Adjacent {V : Type} {N : ℕ} (L : Fin N → Set (Finset V)) (u v : V) : Prop :=
  u ≠ v ∧ ∃ t, ∃ F ∈ L t, u ∈ F ∧ v ∈ F

/-- The family is flag: no member `F` has a vertex `w` outside it that is adjacent to
every vertex of `F` (so that `F` and `w` would form a clique with one vertex more). -/
def IsFlag {V : Type} {N : ℕ} (L : Fin N → Set (Finset V)) : Prop :=
  ∀ t, ∀ F ∈ L t, ¬ ∃ w, w ∉ F ∧ ∀ u ∈ F, Adjacent L u w

/-- For every `k ≥ 1` there is a flag 1-layered family of 3-subsets of `Fin m` with `N`
layers such that `2 * k * m < k * N + m`. -/
def Claim : Prop :=
  ∀ k : ℕ, 0 < k → ∃ (m N : ℕ) (L : Fin N → Set (Finset (Fin m))),
    IsOneLayered 3 L ∧ IsFlag L ∧ 2 * k * m < k * N + m
