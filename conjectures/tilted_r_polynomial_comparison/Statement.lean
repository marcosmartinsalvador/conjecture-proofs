import Mathlib

/-!
# Tilted R-polynomials: the path formula of GGG Conjecture 6.23

This file is the statement of the Lean check of Theorems A and B of
`conjectures/tilted_r_polynomial_comparison/PROOF.md`: Theorem A (GGG Conj. 6.23), its
combinatorial core (GGG's recurrences determine the path formula) and, since 2026-12-06, the
point count; and, since 2026-12-06, Theorem B (He-Yu Conj. 4.15).

Sources. GGG = J. Gao, S. Gao, Y. Gao, *Tilted Richardson varieties*, arXiv:2602.05326v2.
Definitions and results are cited by their TeX labels (and by the numbers PROOF.md uses):
`def:tilted-bruhat-interval` (Def. 2.16 in PROOF.md), `def:shifted-gale-order` (3.7),
`def:tilted-bruhat-order` (3.8), `def:ascdes`, `def:flatten` (3.27), `prop:r-poly-2`
(Prop. 6.19), the conjecture after `conj:tiltedKLconj` (Conj. 6.23). HY = He and Yu, *Affine
realization of tilted Richardson varieties*, arXiv:2610.14991v1 (Def. 4.4, the tilted Bruhat
graph; for Theorem B see below), cited by TeX label and by line of its source `main10.tex`.

`Claim` has no hypothesis. It says that for every `n`:
* every pair `u, v` has some `a` with `u ≲_a v` (GGG `thm:lesssim-exist`);
* for every commutative ring `K`, unit `t` (playing `q^{1/2}`) and reflection ordering `L`,
  the family `pathFamily t L` (the right side of GGG Conj. 6.23 when `u ≲_a v`, and `0`
  otherwise) satisfies the four rules of GGG Prop. 6.19, and every family satisfying the
  four rules is equal to it;
* `MarkedInv n`: the numbers of increasing *marked* paths do not depend on the reflection
  ordering (Claim 1 in PROOF.md's proof of Lemma 3). It is proved here directly for the
  symmetric group: any two reflection orderings are joined by two kinds of moves, the
  exchange of two adjacent roots with four different indices and the reversal of an adjacent
  triple `ij, ik, jk`, and each move preserves the counts by an explicit matching of marked
  paths. This is the type `A` case, coefficient by coefficient, of Theorem 3.1 of
  Brenti-Fomin-Postnikov and of Schremmer's `cor:reflectionOrderInvariance`;
* `Lemma3 n`: Lemma 3 of PROOF.md, which follows from `MarkedInv n` (Claim 2 of its proof).
* `PointCountClaim` (added 2026-12-06; C7 of PROOF.md): for every finite field `K` and all
  `u, v, a` with `u ≤_a v`, the set of `K`-points of GGG's open tilted Richardson variety
  `T°_{u,v,a}` (GGG Def. 4.1, by rank conditions) does not depend on `a`, and its number of
  points is the right side of GGG Conj. 6.23 at `q = #K`. Since GGG define
  `R^tilt_{u,v}(q) := #T°_{u,v}(F_q)` (Prop. 6.18), this is GGG Conj. 6.23 itself, i.e.
  Theorem A of PROOF.md. The proof shows that the point counts satisfy the four rules
  (GGG Prop. 6.19), by linear algebra over `K`, and then uses the second item.

* `TheoremBClaim`, `TheoremBExists`, `TheoremBPoints` (added 2026-12-06; Theorem B of PROOF.md,
  HY Conjecture 4.15 `conj:R-polynomial-comparison`). For every `n`, every sufficiently
  dominant regular `μ` (HY §3.2, l. 970: `⟨μ, α⟩ ≥ 3 ℓ(w_0) + 3` for every positive root),
  all `x, u, v` with `u ≤_x v` (HY `def:tilted-Bruhat-order` (1), l. 895-900, with `wt(x, z)`
  the weight of a shortest path of the quantum Bruhat graph, `lem:QBG` (1), l. 855-860), and
  every family `R` satisfying HY's three rules for the `R`-polynomials of `W_aff`
  (l. 1485-1500): HY's tilted `R`-polynomial `R̃_{w_{μ,x}(u), w_{μ,x}(v)}`
  (`def:tilted-R-poly`, l. 1507-1513, with `w_{μ,x}(z) = z t^{-(μ + wt(x,z))} x^{-1}`,
  `eq:psi`, l. 978-985) at `q = t^2` is the right side of GGG Conj. 6.23 (`TheoremBClaim`);
  at `q = #K` it is the number of `K`-points of GGG's open tilted Richardson variety
  (`TheoremBPoints`); and such families exist for every `n` (`TheoremBExists`, so the claim
  is not vacuous). The model of HY's affine Weyl group is described in the section
  "Theorem B: He-Yu's affine realization" below.

Nothing of Theorems A and B of PROOF.md stays on paper. That the model below matches HY's
conventions (the sign of `t^λ`, the indexing of the simple reflections, the length function)
is a reading of HY, explained in that section; Lean does not check it.

Conventions: everything is 0-indexed. Positions and values of a permutation are `Fin n`;
GGG's `w_i` (`i ∈ [n]`) is `w (i-1) + 1` here, GGG's `a_k ∈ [n]` is `a (k-1) + 1`, and the
simple root `α_k = e_k - e_{k+1}` of GGG is `simple (k-1)`. A coweight
`λ = Σ λ_k α_k^∨` is a function `Fin n → ℤ` whose coordinate `m` is GGG's `λ_{m+1}`; the
last coordinate `n - 1` is not one of GGG's and is `0` for every weight that occurs.
-/

open Finset

namespace TiltedCore

/-- Permutations of `Fin n`. `w : Perm n` is the word `w 0, w 1, ..., w (n-1)`: position `i`
holds the value `w i` (GGG write `w = w_1 ⋯ w_n`; `w_i = w (i-1) + 1`). -/
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-- Positive roots of type `A_{n-1}`: `⟨(i, j), _⟩` with `i < j` is `e_{i+1} - e_{j+1}` in GGG's
1-indexed notation (`e_i - e_j` for positions `i < j` here); its reflection is the
transposition `t_{ij}` of the positions `i, j`. -/
abbrev PosRoot (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

variable {n : ℕ}

/-- `w t_β` (GGG §2, right multiplication by a transposition): the entries of `w` in the
positions `β.1.1` and `β.1.2` exchanged. -/
def mulRefl (w : Perm n) (β : PosRoot n) : Perm n := w * Equiv.swap β.1.1 β.1.2

/-- The length `ℓ(w)`: the number of inversions `i < j`, `w_i > w_j` (GGG §2). -/
def invCount (w : Perm n) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- The coroot `β^∨ = α_i^∨ + ⋯ + α_{j-1}^∨` of `β = e_i - e_j` in simple-coroot coordinates:
coordinate `m` is `1` iff `i ≤ m < j` (PROOF.md §0; GGG's weight `q_{ij} = q_i ⋯ q_{j-1}`
of a quantum edge). Coordinate `n - 1` is always `0`. -/
def coroot (β : PosRoot n) : Fin n → ℤ := fun m => if β.1.1 ≤ m ∧ m < β.1.2 then 1 else 0

/-- Weight of the edge `w → w t_β` of the tilted Bruhat graph (HY Def. 4.4; PROOF.md §0):
`0` if `w(β) > 0`, i.e. `w_i < w_j`, and `β^∨` otherwise. -/
def edgeWt (w : Perm n) (β : PosRoot n) : Fin n → ℤ :=
  if w β.1.1 < w β.1.2 then 0 else coroot β

/-- The positive root `e_i - e_j` for positions `i < j`. -/
def root (i j : Fin n) (h : i < j) : PosRoot n := ⟨(i, j), h⟩

/-- Reflection ordering (GGG §2, before `lemma:bjorner-reflection-order`): a list of all
positive roots, each exactly once, in which `e_i - e_k` lies (not necessarily consecutively)
between `e_i - e_j` and `e_j - e_k`, for all `i < j < k`. -/
def IsReflOrd (L : List (PosRoot n)) : Prop :=
  L.Nodup ∧ (∀ β, β ∈ L) ∧
  ∀ (i j k : Fin n) (hij : i < j) (hjk : j < k),
    [root i j hij, root i k (hij.trans hjk), root j k hjk].Sublist L ∨
    [root j k hjk, root i k (hij.trans hjk), root i j hij].Sublist L

/-- Walk in the tilted Bruhat graph: start at `x` with weight `0`, run through the list `L`
and, for each entry `β` that lies in `S`, take the edge `w → w t_β` (adding its weight
`edgeWt w β`). Returns the end point and the total weight. For a reflection ordering `L`,
the label sets `S` correspond exactly to the paths from `x` whose labels strictly increase
for `L` (PROOF.md §0, path sums). For an arbitrary list `l`, `walk l univ x` is the path from
`x` with label sequence `l`; these are all paths of the tilted Bruhat graph. -/
def walk (L : List (PosRoot n)) (S : Finset (PosRoot n)) (x : Perm n) :
    Perm n × (Fin n → ℤ) :=
  L.foldl (fun p β => if β ∈ S then (mulRefl p.1 β, p.2 + edgeWt p.1 β) else p) (x, 0)

/-- Number of `L`-increasing paths of the tilted Bruhat graph from `x` to `y` with `r` edges
and weight `lam`: the coefficient of `z^r` in `Γ^L_{x,y}[lam]` of PROOF.md §0. -/
def incCount (L : List (PosRoot n)) (x y : Perm n) (lam : Fin n → ℤ) (r : ℕ) : ℕ :=
  (univ.filter fun S : Finset (PosRoot n) => walk L S x = (y, lam) ∧ S.card = r).card

/-- Lemma 3 of PROOF.md, in the form its proof gives (proved for every `n`: third part of
`Claim`). For any two reflection
orderings, any `x, y`, and any weight `lam` that is at most (coordinatewise) the weight of
every path of the tilted Bruhat graph from `x` to `y`, the numbers of increasing paths from
`x` to `y` of weight `lam` with `r` edges agree. (PROOF.md's proof of Lemma 3: Claim 1 is
the invariance of the marked-path counts, `MarkedInv n` below; the argument of Claim 2 applies verbatim to such a `lam`. The only such `lam` carried by a path
is the minimal weight `wt(x,y)`; for the others both counts are `0`.) -/
def Lemma3 (n : ℕ) : Prop :=
  ∀ L₁ L₂ : List (PosRoot n), IsReflOrd L₁ → IsReflOrd L₂ →
    ∀ (x y : Perm n) (lam : Fin n → ℤ),
      (∀ l : List (PosRoot n), (walk l univ x).1 = y → lam ≤ (walk l univ x).2) →
      ∀ r : ℕ, incCount L₁ x y lam r = incCount L₂ x y lam r

/-! ### Marked paths (PROOF.md, proof of Lemma 3) -/

/-- Marked walk. A *marked path* (PROOF.md, proof of Lemma 3) is a path of the tilted Bruhat
graph with an integer mark `m_j` on each edge, `m_j ≥ 0` if the edge has weight `0` and
`m_j ≥ 1` otherwise; its weight is `Σ m_j β_j^∨`. Like `walk`: start at `x`, run through the
list `L` and, for each entry `β` that lies in `S`, take the edge `w → w t_β`, with the mark
`m β`. Returns the end point, the weight `Σ (m β) β^∨`, and the proposition that every mark is
allowed: `1 ≤ m β` unless the edge has weight `0`, that is unless `w(β) > 0`, `w_i < w_j`. -/
def mwalk (L : List (PosRoot n)) (S : Finset (PosRoot n)) (m : PosRoot n → ℕ) (x : Perm n) :
    Perm n × (Fin n → ℤ) × Prop :=
  L.foldl (fun p β => if β ∈ S then
      (mulRefl p.1 β, p.2.1 + (m β : ℤ) • coroot β,
        p.2.2 ∧ (p.1 β.1.1 < p.1 β.1.2 ∨ 1 ≤ m β))
    else p) (x, 0, True)

/-- The `L`-increasing marked paths from `x` to `y` with `r` edges and weight `lam`, each one
given by its label set `S` and its marks `m`; the marks are required to be `0` off `S`, so
that every marked path is listed exactly once. -/
def markedPaths (L : List (PosRoot n)) (x y : Perm n) (lam : Fin n → ℤ) (r : ℕ) :
    Set (Finset (PosRoot n) × (PosRoot n → ℕ)) :=
  {p | (∀ β, β ∉ p.1 → p.2 β = 0) ∧ (mwalk L p.1 p.2 x).1 = y ∧
    (mwalk L p.1 p.2 x).2.1 = lam ∧ (mwalk L p.1 p.2 x).2.2 ∧ p.1.card = r}

/-- Claim 1 in PROOF.md's proof of Lemma 3: the number of increasing marked paths from `x` to
`y` with `r` edges and weight `lam` does not depend on the reflection ordering. PROOF.md cites
it from Theorem 3.1 of Brenti-Fomin-Postnikov (C9 there, with C8), by expanding the product of
the operators `R_τ`; it is also Schremmer's `cor:reflectionOrderInvariance` (arXiv:2306.05933v2)
in type `A`. Proved here for every `n` (second part of `Claim`), directly for the symmetric
group: any two reflection orderings are joined by exchanges of two adjacent roots with four
different indices and reversals of an adjacent triple `ij, ik, jk`, and each move preserves the
counts by an explicit matching of marked paths. (`Set.encard`
is the cardinality in `ℕ∞`; these sets are finite, since `m β ≤ lam_i` for `β = e_i - e_j` in
`S`.) -/
def MarkedInv (n : ℕ) : Prop :=
  ∀ L₁ L₂ : List (PosRoot n), IsReflOrd L₁ → IsReflOrd L₂ →
    ∀ (x y : Perm n) (lam : Fin n → ℤ) (r : ℕ),
      (markedPaths L₁ x y lam r).encard = (markedPaths L₂ x y lam r).encard

/-! ### GGG's orders (Section 3 of GGG) -/

/-- Position of the value `x` in the shifted linear order `≤_r` of GGG `def:shifted-gale-order`,
`r < r+1 < ⋯ < n-1 < 0 < ⋯ < r-1` (0-indexed): `keyR r x = (x - r) mod n`. -/
def keyR (r x : Fin n) : ℕ := (x.val + n - r.val) % n

/-- The elements of `A` listed in increasing order for `≤_r`, each one given by its position
`keyR r x` in `≤_r`: the list `a_1 <_r a_2 <_r ⋯ <_r a_k` of GGG `def:shifted-gale-order`,
written as `keyR r a_1 < ⋯ < keyR r a_k`. -/
def rKeys (r : Fin n) (A : Finset (Fin n)) : List ℕ :=
  (List.range n).filter fun c => ∃ x ∈ A, keyR r x = c

/-- The shifted Gale order `A ≤_r B` (GGG `def:shifted-gale-order`, Def. 3.7 of PROOF.md),
literally: with `A = {a_1 <_r ⋯ <_r a_k}` and `B = {b_1 <_r ⋯ <_r b_k}`, `a_i ≤_r b_i` for all
`i` (`List.Forall₂` also requires the two lists to have the same length). Here it is only
used for `A`, `B` of the same size (prefix sets `u[k]`, `v[k]`); for sets of different sizes
it is false. -/
def galeLe (r : Fin n) (A B : Finset (Fin n)) : Prop :=
  List.Forall₂ (· ≤ ·) (rKeys r A) (rKeys r B)

/-- The cyclic interval `[a, b)_c` (GGG `def:cyclicinterval`): `{a, a+1, …, b-1}` read
cyclically, empty when `a = b`. -/
def cycIco (a b : Fin n) : Finset (Fin n) := univ.filter fun x => keyR a x < keyR a b

/-- `w[k] = {w_1, …, w_k}` (GGG `thm:weight-distance`): the set of values in the first `k`
positions. -/
def pre (w : Perm n) (k : ℕ) : Finset (Fin n) :=
  (univ.filter fun i : Fin n => i.val < k).image w

/-- `u ≲_a v` (GGG `def:tilted-bruhat-order`, Def. 3.8 of PROOF.md): `u ≤_a v`, i.e.
`u[k] ≤_{a_k} v[k]` for all `k ∈ [n]` (here `k + 1` for `k : Fin n`), and `u ∼_a v`, i.e.
`|u[k] ∩ [a_k, a_{k+1})_c| = |v[k] ∩ [a_k, a_{k+1})_c|`; GGG write the latter for
`k ∈ [n]`, but for `k = n` both sides are `|[a_n, a_{n+1})_c|` whatever `a_{n+1}` means, so
it is stated for `k ∈ [n-1]`. -/
def lessA (a : Fin n → Fin n) (u v : Perm n) : Prop :=
  (∀ k : Fin n, galeLe (a k) (pre u (k.val + 1)) (pre v (k.val + 1))) ∧
  (∀ (k : Fin n) (h : k.val + 1 < n),
    (pre u (k.val + 1) ∩ cycIco (a k) (a ⟨k.val + 1, h⟩)).card =
    (pre v (k.val + 1) ∩ cycIco (a k) (a ⟨k.val + 1, h⟩)).card)

/-- The simple root `e_k - e_{k+1}` (0-indexed positions `k, k+1`; GGG's `α_{k+1}`), whose
reflection is `s_{k+1}` in GGG's numbering. -/
def simple (k : Fin n) (h : k.val + 1 < n) : PosRoot n :=
  ⟨(k, ⟨k.val + 1, h⟩), by simp [Fin.lt_def]⟩

/-- `k ∈ Des_a(w)` (GGG `def:ascdes`; 0-indexed `k`, GGG's `k+1`): `a_k = a_{k+1}` and
`w_k >_{a_k} w_{k+1}`. -/
def IsDesA (a : Fin n → Fin n) (w : Perm n) (k : Fin n) (h : k.val + 1 < n) : Prop :=
  a k = a ⟨k.val + 1, h⟩ ∧ keyR (a k) (w ⟨k.val + 1, h⟩) < keyR (a k) (w k)

/-- `k ∈ Asc_a(w)` (GGG `def:ascdes`): `a_k = a_{k+1}` and `w_k <_{a_k} w_{k+1}`. -/
def IsAscA (a : Fin n → Fin n) (w : Perm n) (k : Fin n) (h : k.val + 1 < n) : Prop :=
  a k = a ⟨k.val + 1, h⟩ ∧ keyR (a k) (w k) < keyR (a k) (w ⟨k.val + 1, h⟩)

/-- `a_{j+1}`, with GGG's convention `a_{n+1} := 1` of `def:flatten` (that is `0` here). -/
def aNext (a : Fin n → Fin n) (j : Fin n) : Fin n :=
  if h : j.val + 1 < n then a ⟨j.val + 1, h⟩ else ⟨0, Nat.zero_lt_of_lt j.isLt⟩

/-- `flatten(a)` (GGG `def:flatten`, Def. 3.27 of PROOF.md): with `j = min Jump_a`, where
`Jump_a = {j : a_j ≠ a_{j+1}}`, replace `a_1, …, a_j` by `a_{j+1}`. GGG define it only when
`Jump_a ≠ ∅` (that is `a ≠ (1, …, 1)`); here it is `a` itself in that case, which makes
rule (4) below the triviality `R u v a = R u v a` there. -/
def flatten (a : Fin n → Fin n) : Fin n → Fin n :=
  if h : (univ.filter fun j => a j ≠ aNext a j).Nonempty then
    let j := (univ.filter fun j => a j ≠ aNext a j).min' h
    fun i => if i ≤ j then aNext a j else a i
  else a

/-- The four rules of GGG `prop:r-poly-2` (Prop. 6.19; C7 of PROOF.md) for a family
`R u v a`, with `q = t ^ 2`:
(1) `R u u a = 1`; (2) `R u v a = 0` if `u ≴_a v`; (3) if `u ≲_a v` and `k ∈ Des_a(v)`, then
`R u v a = R (u s_k) (v s_k) a` when `k ∈ Des_a(u)`, and
`R u v a = q R (u s_k) (v s_k) a + (q - 1) R u (v s_k) a` when `k ∈ Asc_a(u)`;
(4) if `u ≲_a v` and `Des_a(v) = ∅`, then `R u v a = R u v (flatten a)`. -/
def GGGRules {K : Type} [CommRing K] (t : Kˣ) (R : Perm n → Perm n → (Fin n → Fin n) → K) :
    Prop :=
  (∀ u a, R u u a = 1) ∧
  (∀ u v a, ¬ lessA a u v → R u v a = 0) ∧
  (∀ u v a, lessA a u v → ∀ (k : Fin n) (h : k.val + 1 < n), IsDesA a v k h →
    (IsDesA a u k h →
      R u v a = R (mulRefl u (simple k h)) (mulRefl v (simple k h)) a) ∧
    (IsAscA a u k h →
      R u v a = (t : K) ^ 2 * R (mulRefl u (simple k h)) (mulRefl v (simple k h)) a
        + ((t : K) ^ 2 - 1) * R u (mulRefl v (simple k h)) a)) ∧
  (∀ u v a, lessA a u v → (∀ (k : Fin n) (h : k.val + 1 < n), ¬ IsDesA a v k h) →
    R u v a = R u v (flatten a))

/-! ### The quantum Bruhat graph and the tilted Bruhat interval graph -/

/-- Edge of the quantum Bruhat graph `Γ_n` out of `w` with label `β = e_i - e_j` (GGG §2.3.5,
before `def:cyclicinterval`): `w → w t_β` of weight `0` if `ℓ(w t_β) = ℓ(w) + 1`, of weight
`β^∨` (GGG's `q_{ij}`) if `ℓ(w t_β) = ℓ(w) + 1 - 2 (j - i)`; `none` if there is no edge. -/
def qbgEdge (w : Perm n) (β : PosRoot n) : Option (Fin n → ℤ) :=
  if invCount (mulRefl w β) = invCount w + 1 then some 0
  else if invCount (mulRefl w β) + 2 * (β.1.2.val - β.1.1.val) = invCount w + 1
    then some (coroot β) else none

/-- `QPath x y m lam`: there is a directed path in the quantum Bruhat graph from `x` to `y`
with `m` edges and total weight `lam`. -/
inductive QPath : Perm n → Perm n → ℕ → (Fin n → ℤ) → Prop
  | nil (w : Perm n) : QPath w w 0 0
  | cons {w y : Perm n} {m : ℕ} {lam d : Fin n → ℤ} (β : PosRoot n) :
      qbgEdge w β = some d → QPath (mulRefl w β) y m lam → QPath w y (m + 1) (d + lam)

/-- `ℓ(u,v)`: the length of a shortest directed path from `u` to `v` in the quantum Bruhat
graph (GGG `def:tilted-bruhat-interval`). (Such a path exists by GGG
`lemma:shortest-length-equals-weight`; the proof here does not use that.) -/
noncomputable def qdist (u v : Perm n) : ℕ := sInf {m | ∃ lam, QPath u v m lam}

/-- `x ⪯ y` in the tilted Bruhat interval `[u,v]` (GGG `def:tilted-bruhat-interval`):
`ℓ(u,x) + ℓ(x,y) + ℓ(y,v) = ℓ(u,v)`. (It implies `x, y ∈ [u,v]`.) -/
def precIn (u v x y : Perm n) : Prop := qdist u x + qdist x y + qdist y v = qdist u v

/-- The `L`-increasing path from `u` with label set `S` (see `walk`) runs in the tilted Bruhat
interval graph of `[u,v]` (GGG, statement of Conj. 6.23): every edge `w → w t_β` it takes has
`w ≺ w t_β` in `[u,v]` (strictness is automatic, as `w t_β ≠ w`). -/
def inIntervalGraph (L : List (PosRoot n)) (S : Finset (PosRoot n)) (u v : Perm n) : Prop :=
  (L.foldl (fun (p : Perm n × Prop) β =>
    if β ∈ S then (mulRefl p.1 β, p.2 ∧ precIn u v p.1 (mulRefl p.1 β)) else p) (u, True)).2

/-- The sum of GGG Conj. 6.23 without the factor `q^{ℓ(u,v)/2}`: the sum of
`(q^{1/2} - q^{-1/2})^{ℓ(P)}` over the directed paths `P` from `u` to `v` in the tilted Bruhat
interval graph of `[u,v]` whose labels strictly increase for `L`, with `q^{1/2} = t`. -/
noncomputable def igSum {K : Type} [CommRing K] (t : Kˣ) (L : List (PosRoot n)) (u v : Perm n) :
    K :=
  open Classical in
  ∑ S : Finset (PosRoot n),
    if (walk L S u).1 = v ∧ inIntervalGraph L S u v then ((t : K) - ((t⁻¹ : Kˣ) : K)) ^ S.card
    else 0

/-- The right side of GGG Conj. 6.23, `q^{ℓ(u,v)/2} Σ_P (q^{1/2} - q^{-1/2})^{ℓ(P)}` with
`q^{1/2} = t`, as a family `(u, v, a) ↦ K` in the shape of GGG Prop. 6.19: it is set to `0`
when `u ≴_a v` (rule (2)). -/
noncomputable def pathFamily {K : Type} [CommRing K] (t : Kˣ) (L : List (PosRoot n))
    (u v : Perm n) (a : Fin n → Fin n) : K :=
  open Classical in
  if lessA a u v then (t : K) ^ qdist u v * igSum t L u v else 0

/-! ### Complete flags over a field and the open tilted Richardson variety (GGG Section 4) -/

/-- A candidate complete flag of `K^n`: subspaces `V 0, V 1, …, V n` of `K^n`; `V k` plays the
role of GGG's `F_k`. -/
abbrev Flags (K : Type) [Field K] (n : ℕ) : Type := Fin (n + 1) → Submodule K (Fin n → K)

/-- `V` is a complete flag: `V 0 ⊆ V 1 ⊆ ⋯ ⊆ V n` and `dim V k = k`. -/
def IsFlag {K : Type} [Field K] (V : Flags K n) : Prop :=
  Monotone V ∧ ∀ k : Fin (n + 1), Module.finrank K (V k) = k.val

/-- `rank_S(W)` of GGG Def. 4.1: the rank of the rows indexed by `S` of a matrix whose columns
span `W`, that is, the dimension of the image of `W` under the projection `K^n → K^S` onto the
coordinates in `S`. -/
noncomputable def rankOn {K : Type} [Field K] (S : Finset (Fin n))
    (W : Submodule K (Fin n → K)) : ℕ :=
  Module.finrank K (W.map (LinearMap.funLeft K K (fun s : {x // x ∈ S} => s.1)))

/-- The open tilted Richardson variety `T°_{u,v,a}` of GGG Def. 4.1, as the set of its points
over the field `K`: the complete flags `F` with
`rank_{[a_k, i)_c}(F_k) = #(u[k] ∩ [a_k, i)_c)` and `rank_{[i, a_k)_c}(F_k) = #(v[k] ∩ [i, a_k)_c)`
for all `i, k ∈ [n]`. Here `k : Fin n` stands for GGG's `k + 1`, so `F_k` is `V k.succ` and
`u[k]` is `pre u (k + 1)`. For `i = a_k` the interval is empty here and both conditions read
`0 = 0`; with the other reading (`[a, a)_c` the whole of `[n]`) they would read
`dim F_k = k`, which holds for every flag, so the set is the same either way. -/
def openTilted (K : Type) [Field K] (u v : Perm n) (a : Fin n → Fin n) : Set (Flags K n) :=
  {V | IsFlag V ∧ ∀ k i : Fin n,
      rankOn (cycIco (a k) i) (V k.succ) = (pre u (k.val + 1) ∩ cycIco (a k) i).card ∧
      rankOn (cycIco i (a k)) (V k.succ) = (pre v (k.val + 1) ∩ cycIco i (a k)).card}

/-- `u ≤_a v` (the first half of GGG `def:tilted-bruhat-order`): `u[k] ≤_{a_k} v[k]` for all
`k ∈ [n]`. It is the first component of `lessA`. -/
def leA (a : Fin n → Fin n) (u v : Perm n) : Prop :=
  ∀ k : Fin n, galeLe (a k) (pre u (k.val + 1)) (pre v (k.val + 1))


/-! ## Theorem B: the affine symmetric group (He-Yu's side)

Affine permutations of period `n` are bijections `f : ℤ → ℤ` with `f (i + n) = f i + n` and
`∑_{i=0}^{n-1} (f i - i) = 0` (Björner-Brenti, *Combinatorics of Coxeter Groups*, §8.3, with
the window shifted to `0, …, n-1`). Multiplication in `Equiv.Perm ℤ` is composition:
`(f * g) p = f (g p)`. -/

/-- affine permutation of period n: f (i + n) = f i + n, and one period sums like the identity -/
def IsAff (n : ℕ) (f : Equiv.Perm ℤ) : Prop :=
  (∀ i : ℤ, f (i + n) = f i + n) ∧ ∑ i ∈ Finset.range n, (f (i : ℤ) - (i : ℤ)) = 0

/-- length = number of inversions (Shi; Björner-Brenti Prop. 8.3.1): Σ_{0≤i<j<n} |⌊(f j − f i)/n⌋| -/
def affLen (n : ℕ) (f : Equiv.Perm ℤ) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    if i < j then ((f (j : ℤ) - f (i : ℤ)) / (n : ℤ)).natAbs else 0

/-- the function underlying `affSimple n i` for `2 ≤ n`: `p ↦ p + 1` if `p ≡ i`, `p ↦ p - 1` if
`p ≡ i + 1 (mod n)`, and `p` is fixed otherwise -/
def affSimpleFun (n : ℕ) (i p : ℤ) : ℤ :=
  if p % (n : ℤ) = i % (n : ℤ) then p + 1
  else if p % (n : ℤ) = (i + 1) % (n : ℤ) then p - 1 else p

theorem affSimpleFun_invol (n : ℕ) (hn : 2 ≤ n) (i p : ℤ) :
    affSimpleFun n i (affSimpleFun n i p) = p := by
  have hne : ∀ a : ℤ, ¬ (a + 1) % (n : ℤ) = a % (n : ℤ) := by
    intro a h
    have h1 : (n : ℤ) ∣ a - (a + 1) := Int.ModEq.dvd h
    have h2 : (n : ℤ) ∣ 1 := by
      have : a - (a + 1) = -1 := by ring
      rw [this] at h1; exact (Int.dvd_neg).1 h1
    have h3 := Int.le_of_dvd one_pos h2
    omega
  unfold affSimpleFun
  by_cases h1 : p % (n : ℤ) = i % (n : ℤ)
  · have h2 : (p + 1) % (n : ℤ) = (i + 1) % (n : ℤ) := Int.ModEq.add_right 1 h1
    have h3 : ¬ (p + 1) % (n : ℤ) = i % (n : ℤ) := by rw [h2]; exact hne i
    rw [ite_eq_left h1, ite_eq_right h3, ite_eq_left h2]
    ring
  · by_cases h2 : p % (n : ℤ) = (i + 1) % (n : ℤ)
    · have h3 : (p - 1) % (n : ℤ) = i % (n : ℤ) := by
        have := Int.ModEq.sub_right 1 h2
        rw [add_sub_cancel_right] at this
        exact this
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3]
      ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

/-- simple reflection s_i (i taken mod n): swaps i + kn and i + 1 + kn for every k; 1 if n < 2 -/
def affSimple (n : ℕ) (i : ℤ) : Equiv.Perm ℤ :=
  if hn : 2 ≤ n then
    { toFun := affSimpleFun n i
      invFun := affSimpleFun n i
      left_inv := fun p => affSimpleFun_invol n hn i p
      right_inv := fun p => affSimpleFun_invol n hn i p }
  else 1

/-- reflections = conjugates of simple reflections -/
def IsAffRefl (n : ℕ) (t : Equiv.Perm ℤ) : Prop :=
  ∃ g, IsAff n g ∧ ∃ i : ℤ, t = g * affSimple n i * g⁻¹

/-- one step of the Bruhat order: right multiplication by a reflection that raises the length -/
def affBruhatStep (n : ℕ) (u v : Equiv.Perm ℤ) : Prop :=
  ∃ t, IsAffRefl n t ∧ v = u * t ∧ affLen n u < affLen n v

/-- Bruhat order -/
def affBruhat (n : ℕ) : Equiv.Perm ℤ → Equiv.Perm ℤ → Prop :=
  Relation.ReflTransGen (affBruhatStep n)

/-- He-Yu's three rules for R-polynomials (their section 4.1), for the affine group -/
def HYRules (n : ℕ) (R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ) : Prop :=
  (∀ u v, IsAff n u → IsAff n v → ¬ affBruhat n u v → R u v = 0) ∧
  (∀ u, IsAff n u → R u u = 1) ∧
  (∀ u v (i : ℤ), IsAff n u → IsAff n v → affLen n (v * affSimple n i) < affLen n v →
    R u v = if affLen n (u * affSimple n i) < affLen n u
      then R (u * affSimple n i) (v * affSimple n i)
      else Polynomial.X * R (u * affSimple n i) (v * affSimple n i)
           + (Polynomial.X - 1) * R u (v * affSimple n i))

/-! ## Theorem B: He-Yu's affine realization

HY = He and Yu, *Affine realization of tilted Richardson varieties*, arXiv:2610.14991v1, cited by
TeX label and by line of `main10.tex` (the v1 source). Model: `G = SL_n`, `W_0 = S_n` (`Perm n`,
acting on positions `0, …, n-1`), `Q^∨ = {λ ∈ ℤ^n | Σ λ_i = 0}` in `e`-coordinates
`λ : Fin n → ℤ` (`⟨λ, e_i - e_j⟩ = λ_i - λ_j`). HY's `W_aff = Q^∨ ⋊ W_0` is the group of affine
permutations (`IsAff`), with `z ∈ W_0` the periodic lift `liftPerm n z` and HY's `t^λ` the map
`p ↦ p - n·λ_{p mod n}` (`hyT n λ`). With this identification HY's simple reflections
`s_1, …, s_{n-1}` and `s_0 = t^{-θ^∨} s_θ` (l. 947) are `affSimple n 0, …, affSimple n (n-1)`
(the last one is `s_0`), and HY's length formulas (2.1), (2.2) (l. 950, 956) are the inversion
count `affLen`; the opposite sign `p ↦ p + n·λ_{p mod n}` for `t^λ` would make `s_0` a
non-simple element. Weights of the quantum Bruhat graph (`QPath`) are in simple-coroot
coordinates (coordinate `m` is the coefficient of `α_{m+1}^∨ = e_m - e_{m+1}`, coordinate
`n - 1` is `0`); `corootEps` turns them into `e`-coordinates. -/


/-- The periodic lift of `z ∈ S_n` to an affine permutation: `q n + r ↦ q n + z(r)` for
`0 ≤ r < n` (`Int.divModEquiv n` is `p ↦ (p / n, p % n)`). The identity if `n = 0`. -/
def liftPerm (n : ℕ) (z : Perm n) : Equiv.Perm ℤ :=
  if h : n = 0 then 1 else
    haveI : NeZero n := ⟨h⟩
    (Int.divModEquiv n).trans (((Equiv.refl ℤ).prodCongr z).trans (Int.divModEquiv n).symm)

/-- The translation `p ↦ p + n·λ_{p mod n}`, i.e. `q n + r ↦ (q + λ_r) n + r` for `0 ≤ r < n`.
The identity if `n = 0`. -/
def liftTrans (n : ℕ) (lam : Fin n → ℤ) : Equiv.Perm ℤ :=
  if h : n = 0 then 1 else
    haveI : NeZero n := ⟨h⟩
    (Int.divModEquiv n).trans
      (({ toFun := fun p => (p.1 + lam p.2, p.2)
          invFun := fun p => (p.1 - lam p.2, p.2)
          left_inv := fun p => by simp
          right_inv := fun p => by simp } : ℤ × Fin n ≃ ℤ × Fin n).trans
        (Int.divModEquiv n).symm)

/-- HY's `t^λ` (`λ ∈ Q^∨` in `e`-coordinates): the affine permutation `p ↦ p - n·λ_{p mod n}`.
(Forced by HY's `s_0 = t^{-θ^∨} s_θ` being a simple reflection, l. 947; see the module doc.) -/
def hyT (n : ℕ) (lam : Fin n → ℤ) : Equiv.Perm ℤ := liftTrans n (-lam)

/-- HY's `wt(x, z) = wt_QBG(x, z)` (Lemma `lem:QBG` (1), l. 855-860): the weight of a shortest
path from `x` to `z` in the quantum Bruhat graph, in simple-coroot coordinates. HY define it
as the common weight of all shortest paths (Postnikov); here it is the weight of one chosen
shortest path, which is the same thing by that lemma. (A path exists, as the QBG is connected;
the value `0` in the other case never occurs.) -/
noncomputable def qwt (x z : Perm n) : Fin n → ℤ :=
  open Classical in
  if h : ∃ lam, QPath x z (qdist x z) lam then h.choose else 0

/-- A coweight in simple-coroot coordinates `c` (`Σ_m c_m α_{m+1}^∨`, `α_{m+1}^∨ = e_m - e_{m+1}`)
in `e`-coordinates: `λ_p = c_p - c_{p-1}` (`c_{-1} = 0`). For `c` with `c_{n-1} = 0` (every QBG
weight) the result has coordinate sum `0`. -/
def corootEps (c : Fin n → ℤ) : Fin n → ℤ :=
  fun p => c p - if h : 0 < p.val then c ⟨p.val - 1, by omega⟩ else 0

/-- HY's type I affine realization (`eq:psi`, l. 978-985; Definition `def:tilted-R-poly`,
l. 1507-1513): `w_{μ,x}(z) = z t^{-(μ + wt(x,z))} x^{-1}`, `μ` in `e`-coordinates. -/
noncomputable def hyEmb (n : ℕ) (μ : Fin n → ℤ) (x z : Perm n) : Equiv.Perm ℤ :=
  liftPerm n z * hyT n (-(μ + corootEps (qwt x z))) * (liftPerm n x)⁻¹

/-- HY's tilted Bruhat order (`def:tilted-Bruhat-order` (1), l. 895-900): `u ≤_x v` iff
`wt(x,u) + wt(u,v) = wt(x,v)`. -/
def tiltLe (x u v : Perm n) : Prop := qwt x u + qwt u v = qwt x v

/-- `μ ∈ Q^∨` (coordinate sum `0`, `e`-coordinates) is sufficiently dominant regular (HY §3.2,
l. 970): `⟨μ, α⟩ ≥ 3 ℓ(w_0) + 3` for every positive root `α = e_i - e_j` (`i < j`), where
`w_0` (`Fin.revPerm`, `i ↦ n - 1 - i`) is the longest element of `S_n`. -/
def SuffDomReg (n : ℕ) (μ : Fin n → ℤ) : Prop :=
  ∑ i, μ i = 0 ∧
    ∀ i j : Fin n, i < j → 3 * (invCount (Fin.revPerm : Perm n) : ℤ) + 3 ≤ μ i - μ j

end TiltedCore

open TiltedCore

/-- The core, with no hypothesis. For every `n`: (i) every pair has some `a` with `u ≲_a v`
(GGG `thm:lesssim-exist`); (ii) for every commutative ring `K`, unit `t` and reflection
ordering `L`, the path formula of GGG Conj. 6.23 (`pathFamily t L`) satisfies the rules
(1)-(4) of GGG Prop. 6.19, and every family satisfying them equals it. With GGG Prop. 6.19
(C7 of PROOF.md: the point count `R^tilt_{u,v}` is such a family, evaluated at any `a` with
`u ≲_a v`) this is Theorem A of PROOF.md, i.e. GGG Conj. 6.23. -/
def CoreClaim : Prop :=
  ∀ n : ℕ,
    (∀ u v : Perm n, ∃ a : Fin n → Fin n, lessA a u v) ∧
    ∀ (K : Type) [CommRing K] (t : Kˣ) (L : List (PosRoot n)), IsReflOrd L →
      GGGRules t (pathFamily t L) ∧
      ∀ R : Perm n → Perm n → (Fin n → Fin n) → K, GGGRules t R → R = pathFamily t L

/-- The point count (GGG Section 4, Prop. 6.18 and Conj. 6.23; C7 of PROOF.md). For every
`n`, every finite field `K` and all `u, v, a` with `u ≤_a v`:
* the set of `K`-points of `T°_{u,v,a}` is the same for every `a'` with `u ≤_{a'} v` (GGG's
  justification for writing `T°_{u,v}`);
* its number of points is the path formula of GGG Conj. 6.23 at `q = #K`, written with
  `t = q^{1/2}` as in `pathFamily`: `#T°_{u,v}(F_q) = q^{ℓ(u,v)/2} Σ_P (q^{1/2} - q^{-1/2})^{ℓ(P)}`,
  for every reflection ordering `L`. -/
def PointCountClaim : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [Fintype K] (u v : Perm n) (a : Fin n → Fin n),
    leA a u v →
    (∀ a' : Fin n → Fin n, leA a' u v → openTilted K u v a' = openTilted K u v a) ∧
    ∀ L : List (PosRoot n), IsReflOrd L → ∀ t : ℝˣ, (t : ℝ) ^ 2 = (Fintype.card K : ℝ) →
      (Nat.card (openTilted K u v a) : ℝ) = (t : ℝ) ^ qdist u v * igSum t L u v

/-- Theorem B (HY Conjecture 4.15, in the path-formula form of GGG's side). For every `n`,
every sufficiently dominant regular `μ`, all `u, v, x ∈ S_n` with `u ≤_x v`, and every family
`R` satisfying HY's three rules for `R`-polynomials of `W_aff` (`HYRules`, l. 1485-1500, "define
the affine `R`-polynomial in the same way"), HY's tilted `R`-polynomial
`R^{μ,x,tilt}_{u,v} = R̃_{w_{μ,x}(u), w_{μ,x}(v)}` (`def:tilted-R-poly`) at `q = t^2` equals
`q^{ℓ(u,v)/2} Σ_P (q^{1/2} - q^{-1/2})^{ℓ(P)}` (the right side of GGG Conj. 6.23, which is
`R^{tilt,GGG}_{u,v}` by `PointCountClaim`), for every reflection ordering `L`. -/
def TheoremBClaim : Prop :=
  ∀ (n : ℕ) (μ : Fin n → ℤ) (x u v : Perm n), SuffDomReg n μ → tiltLe x u v →
    ∀ R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ, HYRules n R →
      ∀ L : List (PosRoot n), IsReflOrd L → ∀ t : ℝˣ,
        Polynomial.aeval ((t : ℝ) ^ 2) (R (hyEmb n μ x u) (hyEmb n μ x v)) =
          (t : ℝ) ^ qdist u v * igSum t L u v

/-- HY's rules are satisfiable for every `n` (so `TheoremBClaim` is not vacuous). -/
def TheoremBExists : Prop := ∀ n : ℕ, ∃ R, HYRules n R

/-- Theorem B in the point-count form: with GGG's definition `R^{tilt,GGG}_{u,v}(q) =
#T°_{u,v}(F_q)` (GGG Prop. 6.18), HY's tilted `R`-polynomial evaluated at `q = #K` is the number
of `K`-points of GGG's open tilted Richardson variety `T°_{u,v,a}`, for every finite field `K`
and every `a` with `u ≤_a v`. -/
def TheoremBPoints : Prop :=
  ∀ (n : ℕ) (μ : Fin n → ℤ) (x u v : Perm n), SuffDomReg n μ → tiltLe x u v →
    ∀ R : Equiv.Perm ℤ → Equiv.Perm ℤ → Polynomial ℤ, HYRules n R →
      ∀ (K : Type) [Field K] [Fintype K] (a : Fin n → Fin n), leA a u v →
        (R (hyEmb n μ x u) (hyEmb n μ x v)).eval (Fintype.card K : ℤ) =
          (Nat.card (openTilted K u v a) : ℤ)

/-- `CoreClaim`; the invariance of the marked-path counts under a change of reflection
ordering, for every `n`; Lemma 3 of PROOF.md for every `n`; the point count
`PointCountClaim`, which is GGG Conj. 6.23 (Theorem A of PROOF.md); and Theorem B of PROOF.md
(HY Conjecture 4.15) in the path-formula form `TheoremBClaim`, with `TheoremBExists` (HY's
rules can be satisfied) and the point-count form `TheoremBPoints`. -/
def Claim : Prop :=
  CoreClaim ∧ (∀ n : ℕ, MarkedInv n) ∧ (∀ n : ℕ, Lemma3 n) ∧ PointCountClaim ∧
    TheoremBClaim ∧ TheoremBExists ∧ TheoremBPoints
