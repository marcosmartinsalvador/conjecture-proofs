import Mathlib

/-!
# Tilted R-polynomials: the path formula of GGG Conjecture 6.23

This file is the statement of the Lean check of Theorem A of
`conjectures/tilted_r_polynomial_comparison/PROOF.md` (GGG Conj. 6.23): its combinatorial
core (GGG's recurrences determine the path formula) and, since 2026-12-06, the point count.

Sources. GGG = J. Gao, S. Gao, Y. Gao, *Tilted Richardson varieties*, arXiv:2602.05326v2.
Definitions and results are cited by their TeX labels (and by the numbers PROOF.md uses):
`def:tilted-bruhat-interval` (Def. 2.16 in PROOF.md), `def:shifted-gale-order` (3.7),
`def:tilted-bruhat-order` (3.8), `def:ascdes`, `def:flatten` (3.27), `prop:r-poly-2`
(Prop. 6.19), the conjecture after `conj:tiltedKLconj` (Conj. 6.23). HY = He and Yu, arXiv:2610.14991v1 (Def. 4.4, the
tilted Bruhat graph).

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

What stays on paper: Theorem B of PROOF.md.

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

/-- `CoreClaim`; the invariance of the marked-path counts under a change of reflection
ordering, for every `n`; Lemma 3 of PROOF.md for every `n`; and the point count
`PointCountClaim`, which is GGG Conj. 6.23 (Theorem A of PROOF.md). -/
def Claim : Prop :=
  CoreClaim ∧ (∀ n : ℕ, MarkedInv n) ∧ (∀ n : ℕ, Lemma3 n) ∧ PointCountClaim
