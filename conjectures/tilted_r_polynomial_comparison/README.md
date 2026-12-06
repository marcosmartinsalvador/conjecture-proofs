# Tilted R-polynomials in type A: the two definitions agree, and the path formula holds

**Proved; the first of the two conjectures is checked in Lean in full.** A full
resolution of two conjectures as stated in their sources: the tilted R-polynomial of
Gao, Gao and Gao is given by their conjectured sum over increasing paths (Theorem A),
and it equals the tilted R-polynomial of He and Yu (Theorem B). Since 6 December 2026
Theorem A is proved in Lean from the definitions, with no hypothesis: over every finite
field, the number of points of the variety, defined by its rank conditions, is the path
formula. Theorem B is a written proof, reviewed twice, independently, and tested by
computer on small cases; it is not machine-checked, and it rests on a theorem of He and
Yu's preprint, which is not refereed. See [how it was checked](#how-it-was-checked).

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 5 December 2026: [doi:10.5281/zenodo.24858461](https://doi.org/10.5281/zenodo.24858461). It predates the point count in Lean (6 December 2026). This page is the current version.

| | |
|---|---|
| Kind | Full resolution (two conjectures) |
| Outcome | Proved (two conjectures): the first fully machine-checked; the second on paper, given a theorem that its source preprint states with proof |
| Sources | [J. Gao, S. Gao, Y. Gao, "Tilted Richardson Varieties", arXiv:2602.05326v2 (February 2026), Conjecture 6.23](https://arxiv.org/abs/2602.05326); [X. He, Q. Yu, "Affine realization of tilted Richardson varieties", arXiv:2610.14991v1 (10 October 2026), Conjecture 4.15](https://arxiv.org/abs/2610.14991) |
| Machine check | **Theorem A in full; Theorem B not** (since 2026-12-06). Lean checks Theorem A from the definitions: over every finite field the number of points of the open tilted Richardson variety is the path formula, for every reflection ordering. Theorem B (the comparison with He and Yu) is a proof on paper. See [how it was checked](#how-it-was-checked) |
| Review | Read line by line on 2026-11-29 by two sessions that did not write the proof, working separately; neither found a hole. The Lean statement was compared with the papers on 2026-12-04, and its point-count part with Gao, Gao and Gao's Definition 4.1 on 2026-12-06, by AI reviewers that wrote none of the Lean |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

For two permutations u ≤ v, the classical Kazhdan–Lusztig R-polynomial counts the points
of an open Richardson variety over a finite field. Dyer showed that it can also be computed
by counting paths in a graph: the paths from u to v whose labels increase.

Gao, Gao and Gao study *tilted* Richardson varieties, which exist for every pair of
permutations u, v, not only for u ≤ v. Counting their points gives a *tilted
R-polynomial*. They conjectured that Dyer's path formula still holds for it
(Conjecture 6.23).

He and Yu later defined a tilted R-polynomial in another way, through an affine Weyl
group, and conjectured that in type A it is the same polynomial as the one of Gao, Gao
and Gao (Conjecture 4.15).

Both conjectures are proved here. The proof is short once the theorems of the two
papers are granted: it shows that the path sum obeys the same four rules that pin
down the polynomial of Gao, Gao and Gao.

The two papers did the heavy part; the proof joins them by adapting Dyer's classical
argument. For Theorem A the Lean proof needs none of their theorems: it starts from the
definition of the variety by rank conditions and proves the four rules for its point
counts by linear algebra.

## The statements as printed

J. Gao, S. Gao, Y. Gao, "Tilted Richardson Varieties", arXiv:2602.05326v2, Conjecture
6.23:

> **Conjecture.** For a tilted Bruhat interval $`[u, v]`$, define the *tilted Bruhat
> interval graph* as the directed graph with vertex set $`[u, v]`$ and an edge
> $`w \xrightarrow{e_i - e_j} wt_{ij}`$ whenever $`w \prec wt_{ij}`$ in the poset $`[u, v]`$.
> [...] For any reflection ordering $`\gamma`$ of the set of positive roots $`\Phi^+`$, we
> have
> ```math
> R^{\mathrm{tilt}}_{u,v}(q)=q^{\frac{\ell(u,v)}{2}}\sum_{P:u\to v}\left(q^{\frac{1}{2}}-q^{-\frac{1}{2}}\right)^{\ell(P)},
> ```
> where the sum is over all directed paths $`P`$ from $`u`$ to $`v`$ in the tilted Bruhat
> interval graph whose sequence of edge labels is strictly increasing with respect to
> $`\gamma`$ and $`\ell(P)`$ denotes the number of edges in the path $`P`$.

X. He, Q. Yu, "Affine realization of tilted Richardson varieties", arXiv:2610.14991v1,
Conjecture 4.15:

> **Conjecture.** In type $`A`$, the tilted $`R`$-polynomial
> $`R_{u,v}^{\mathrm{tilt}}(\mathbf q)`$ coincides with the polynomial
> $`R_{u,v}^{\mathrm{tilt,GGG}}(\mathbf q)`$ of Gao--Gao--Gao [GGG26].

The "[...]" stands for one sentence that recalls an earlier corollary of the paper.
The numbers 6.23 and 4.15 were counted from the TeX sources of these versions. Both
papers were still at these versions on 2026-11-29.

## What is proved

The full proof is in [PROOF.md](PROOF.md). It proves two theorems.

- **Theorem A** is Conjecture 6.23 of Gao, Gao and Gao, as printed, for all
  permutations u, v and every reflection ordering.
- **Theorem B** is Conjecture 4.15 of He and Yu, as printed, for all permutations u, v.

**What the written proof rests on.** The written proof adds no assumption of its own,
but it uses statements from the literature without proving them again. Seven of the ten
come from the two source preprints. The Lean proof of Theorem A (since 6 December 2026)
uses none of them; Theorem B, which is on paper only, still needs C10, together with
Lemma 3 and Theorem A, which are in Lean.

| | Statement used | Refereed? | Tested here by computer | Its proof read here? |
|---|---|---|---|---|
| C1 | Postnikov 2005, Lemma 1 | yes | n ≤ 5 | no; the last of its three clauses is elementary and is shown in the text |
| C2 to C6 | Gao, Gao and Gao: Theorems 3.3, 3.12, 3.13, 3.18, 3.23, Lemmas 3.9, 3.31, Corollaries 3.11, 3.14, 3.19 | **no** | n ≤ 5 | yes, in the second review; Theorem 3.3 only in outline |
| C7 | Gao, Gao and Gao: Propositions 6.18 and 6.19 | **no** | by counting points, n ≤ 5 | yes, in the second review, but not the classical facts it starts from |
| C8 | Björner 1984 | yes | n ≤ 4 | no |
| C9 | Brenti, Fomin and Postnikov 1999, Theorem 3.1 with Proposition 2.5 (Theorem 3.3 and Proposition 2.4 in the arXiv version) | yes | n ≤ 4 | no |
| C10 | He and Yu: Theorem 4.8, for the one reflection order of its proof (Theorem B only) | **no** | from their definition, n ≤ 6 | its steps, in the second review; not the proposition of theirs and the formula of Dyer that it uses |

A mistake in C10 would be a mistake in Theorem B. A mistake in one of the others would
be a mistake in the written proof of Theorem A, but not in its Lean proof. The first
review did not read their proofs. The second review read the ones marked above and
raised no objection. That is two readings by AI sessions, not a referee's report.

In the written proof C7 carries the most weight: it is the one statement that connects
the variety to the rules the proof works with, and its proof in the source is one line
resting on an earlier decomposition. The second review rebuilt the argument behind it
from earlier statements of the same paper, by counting the points in the fibres of the
map that forgets one space of a flag, and found it sound. It did not check the classical
facts that those earlier statements start from (Proposition 4.6 and Theorem 4.7 of the
paper). Since 6 December 2026 this matters for the written proof only: the Lean proof
shows that the point counts obey the four rules by its own argument, from the rank
conditions that define the variety.

**What is not proved.** The combinatorial invariance conjecture for tilted intervals
(Conjecture 6.22 of Gao, Gao and Gao), He and Yu's comparison of the varieties
themselves, the other conjectures of the two papers, and anything outside type A.

### What the Lean claim says

[`Statement.lean`](Statement.lean) (366 lines, it imports only Mathlib) states Theorem A
in Lean, together with the combinatorial facts its proof goes through. `Claim` has no
hypothesis and has four parts:

```
def Claim : Prop :=
  CoreClaim ∧ (∀ n : ℕ, MarkedInv n) ∧ (∀ n : ℕ, Lemma3 n) ∧ PointCountClaim
```

The fourth part is Conjecture 6.23 itself. These are its definitions, as they stand in
the file (comments left out):

```
def IsFlag {K : Type} [Field K] (V : Flags K n) : Prop :=
  Monotone V ∧ ∀ k : Fin (n + 1), Module.finrank K (V k) = k.val

noncomputable def rankOn {K : Type} [Field K] (S : Finset (Fin n))
    (W : Submodule K (Fin n → K)) : ℕ :=
  Module.finrank K (W.map (LinearMap.funLeft K K (fun s : {x // x ∈ S} => s.1)))

def openTilted (K : Type) [Field K] (u v : Perm n) (a : Fin n → Fin n) : Set (Flags K n) :=
  {V | IsFlag V ∧ ∀ k i : Fin n,
      rankOn (cycIco (a k) i) (V k.succ) = (pre u (k.val + 1) ∩ cycIco (a k) i).card ∧
      rankOn (cycIco i (a k)) (V k.succ) = (pre v (k.val + 1) ∩ cycIco i (a k)).card}

def leA (a : Fin n → Fin n) (u v : Perm n) : Prop :=
  ∀ k : Fin n, galeLe (a k) (pre u (k.val + 1)) (pre v (k.val + 1))

def PointCountClaim : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [Fintype K] (u v : Perm n) (a : Fin n → Fin n),
    leA a u v →
    (∀ a' : Fin n → Fin n, leA a' u v → openTilted K u v a' = openTilted K u v a) ∧
    ∀ L : List (PosRoot n), IsReflOrd L → ∀ t : ℝˣ, (t : ℝ) ^ 2 = (Fintype.card K : ℝ) →
      (Nat.card (openTilted K u v a) : ℝ) = (t : ℝ) ^ qdist u v * igSum t L u v
```

In words:

- `Flags K n` is a sequence of subspaces V 0, ..., V n of K^n, and `IsFlag V` says that
  it is a complete flag: increasing, with V k of dimension k.
- `rankOn S W` is the dimension of the image of W under the projection onto the
  coordinates in S: the rank of the rows indexed by S of a matrix whose columns span W.
- `openTilted K u v a` is the set of complete flags that satisfy the rank conditions of
  Gao, Gao and Gao's Definition 4.1: for all k and i, the rank of the k-th space on the
  cyclic interval [a_k, i) is the number of values among the first k of u that lie in
  that interval, and on [i, a_k) the same with v. These are the points over K of their
  open tilted Richardson variety.
- `leA a u v` is u ≤_**a** v: u[k] ≤ v[k] in the shifted Gale order of a_k, for every k
  (the first half of their tilted Bruhat order).
- `PointCountClaim`: for every n, every finite field K, all permutations u, v and every
  **a** with u ≤_**a** v, the set `openTilted K u v a` is the same for every such **a**,
  and for every reflection ordering L and every real t with t² = #K its number of
  elements is t^ℓ(u,v) · Σ_P (t − 1/t)^ℓ(P), the right-hand side of Conjecture 6.23 at
  q = #K. The sum `igSum` is over the label sets of L-increasing paths from u to v whose
  every edge w → w t_β has w ≺ w t_β in the tilted interval [u, v]; ℓ(u, v) (`qdist`) is
  the length of a shortest path from u to v in the quantum Bruhat graph.

Gao, Gao and Gao define the variety over the complex numbers and speak of its number of
points over F_q without writing the definition over F_q out; the Lean statement uses the
same rank conditions over an arbitrary finite field.

The other three parts are the combinatorial core, proved on the way:

1. **`CoreClaim`**: for every n,
   - every pair of permutations u, v of {1, ..., n} has a sequence **a** with
     u ≲_**a** v (Gao, Gao and Gao, Theorem 3.12; `lessA a u v` is their tilted Bruhat
     order, Definition 3.8, built from their shifted Gale order, Definition 3.7);
   - for every commutative ring K, every unit t of K (it plays q^{1/2}, so q = t²) and
     every reflection ordering L, the family `pathFamily t L` satisfies the four rules
     `GGGRules` of Proposition 6.19 of Gao, Gao and Gao, and every family that satisfies
     the four rules is equal to it. `pathFamily t L u v a` is the right-hand side of
     Conjecture 6.23, q^{ℓ(u,v)/2} Σ_P (q^{1/2} − q^{−1/2})^{ℓ(P)}, when u ≲_**a** v, and 0
     otherwise.
   - The four rules, with q = t²: (1) R(u, u, **a**) = 1; (2) R(u, v, **a**) = 0 if u is
     not ≲_**a** v; (3) if u ≲_**a** v and k is an **a**-descent of v, then
     R(u, v, **a**) = R(us_k, vs_k, **a**) when k is an **a**-descent of u, and
     R(u, v, **a**) = q R(us_k, vs_k, **a**) + (q − 1) R(u, vs_k, **a**) when k is an
     **a**-ascent of u; (4) if u ≲_**a** v and v has no **a**-descent, then
     R(u, v, **a**) = R(u, v, flatten(**a**)).
2. **`MarkedInv n`** for every n: the number of L-increasing *marked* paths from x to y
   with r edges and weight λ is the same for every reflection ordering L. A marked path
   carries an integer mark on each edge, at least 0 on an edge of weight 0 and at least 1
   otherwise. This is Claim 1 in the proof of Lemma 3 of [PROOF.md](PROOF.md), the type A
   case, coefficient by coefficient, of Theorem 3.1 of Brenti, Fomin and Postnikov
   (1999).
3. **`Lemma3 n`** for every n: Lemma 3 of [PROOF.md](PROOF.md), in the form its proof
   gives: for two reflection orderings and any weight λ at most the weight of every path
   from x to y, the numbers of increasing paths from x to y of weight λ with r edges
   agree.

The model in the Lean file: permutations of `Fin n` (everything is indexed from 0, and the
file says how each index maps to the papers' 1-indexed notation); a positive root
e_i − e_j (i < j) is a pair of positions; a reflection ordering is a list of all positive
roots, each once, in which e_i − e_k lies between e_i − e_j and e_j − e_k for all
i < j < k; the edge w → w t_β of the tilted Bruhat graph has weight 0 if w_i < w_j and the
coroot β^∨ otherwise (He and Yu, Definition 4.4).

Choices made in reading the source, all noted in the file:

- The points of the variety over F_q are modelled directly as the complete flags of K^n
  that satisfy the rank conditions of Definition 4.1, since Mathlib has no flag varieties.
  For i = a_k the cyclic interval [a_k, i) is taken to be empty; with the other reading
  (the whole of {1, ..., n}) the condition says dim V_k = k, which every flag satisfies,
  so the set is the same.
- `PointCountClaim` asks for u ≤_**a** v, the first half of the tilted Bruhat order,
  which is the order Gao, Gao and Gao use when they show that the variety does not
  depend on **a**. Every pair u, v has such an **a** (by the first item of `CoreClaim`),
  so the claim covers all pairs, as the conjecture does. The square root of q is any
  real t with t² = q, so both square roots are covered.
- Rule (3) is stated for every **a**-descent k of v, as Gao, Gao and Gao word it. One
  such k suffices mathematically ([PROOF.md](PROOF.md), section 4).
- flatten(**a**) = **a** when **a** has no jump, where Gao, Gao and Gao leave it
  undefined; rule (4) is then trivial there, and no case of their rule is lost.
- ℓ(u, v) is defined as the least length of a quantum Bruhat graph path from u to v (an
  infimum). That is the true distance, since the quantum Bruhat graph is strongly
  connected.
- The rings and fields range over Lean's `Type`, the usual universe.

**`Claim` contains Conjecture 6.23 as printed**, for every finite field: Gao, Gao and Gao
define the tilted R-polynomial as the number of points of the variety over F_q
(Proposition 6.18), and `PointCountClaim` says that this number is the path formula for
every reflection ordering. No theorem of their preprint is assumed.

## Idea of the proof

1. Paths are taken in a graph on all permutations, where each edge has a weight. A path
   from u to v has at least a certain least weight, and the paths of least weight are
   exactly the paths of the conjecture (Lemma 2).
2. The sum over increasing paths of least weight does not depend on the reflection
   ordering (Lemma 3). This is derived from a published theorem of Brenti, Fomin and
   Postnikov. For paths of every weight it would be false. (The Lean proof does not use
   their theorem: it proves the type A case it needs directly. Any two reflection
   orderings are joined by two kinds of moves, swapping two adjacent roots with four
   different indices and reversing an adjacent triple ij, ik, jk, and each move keeps the
   counts of marked paths, by an explicit matching.)
3. Dyer's trick, with weights: compare an ordering that has a simple root last with a
   second ordering that has the same root first. This gives a recurrence for the path
   sum when u and v are both multiplied by a simple reflection (Proposition 8, three
   cases).
4. That recurrence is the one Gao, Gao and Gao prove for their polynomial. Their four
   rules have only one solution, so the path sum is their polynomial. This is
   Theorem A. (The Lean proof does not take the four rules for the point counts from
   their paper; it proves them, with a shorter argument than theirs, by linear algebra
   over the finite field. Order the coordinates cyclically, starting at a_k, and record
   for each nonzero vector of a subspace its last nonzero coordinate in that order
   (and in the reverse order): these positions determine the ranks in the definition.
   So, when u ≲_**a** v, the variety is the intersection of two cells given by greedy
   pivots, one for v and one for u. The flags that differ from a given flag only in
   its k-th space form a line of q + 1 flags, and each such line has exactly one flag
   in one cell of each relevant pair of cells; a counting lemma then gives rule (3).)
5. He and Yu prove a path formula for their own polynomial, for one reflection
   ordering. By step 2 it is the same sum. This is Theorem B.

## How it was checked

**Theorem A is machine-checked; Theorem B, and so the result as a whole, is not.**
Theorem B is a statement about an affine Kazhdan–Lusztig R-polynomial, defined through
an affine Weyl group in a 2026 preprint, and reached through a theorem of that
preprint; Mathlib has no affine Weyl groups and no affine R-polynomials, so stating it
in Lean would first need that preprint's setting formalised.

### The part checked in Lean: all of Theorem A (since 6 December 2026)

**Machine-checked, with no hypothesis:** Conjecture 6.23 of Gao, Gao and Gao, from the
definitions: for every finite field K, all permutations u, v and every **a** with
u ≤_**a** v, the set of complete flags of K^n cut out by the rank conditions of their
Definition 4.1 does not depend on **a**, and its number of points is the path formula,
for every reflection ordering. On the way: every pair u, v has some **a** with
u ≲_**a** v; for every commutative ring, unit t and reflection ordering, the path
formula satisfies the four rules of Gao, Gao and Gao's Proposition 6.19 and is the only
family that does; the numbers of increasing marked paths do not depend on the
reflection ordering (the type A case of a 1999 theorem of Brenti, Fomin and Postnikov,
proved here directly); and Lemma 3 of [PROOF.md](PROOF.md). This is `Claim` in
[`Statement.lean`](Statement.lean); see [what the Lean claim says](#what-the-lean-claim-says).

**Not machine-checked:** all of Theorem B (the comparison with He and Yu's definition).
Its written proof uses Theorem A and Lemma 3, which are in Lean, and He and Yu's
Theorem 4.8 (C10 in [PROOF.md](PROOF.md)), which is not.

The Lean files define the objects they need (permutations, reflection orderings, the
tilted Bruhat graph and its weights, the quantum Bruhat graph, Gao, Gao and Gao's tilted
Bruhat order, descents and flattening, complete flags over a field and the rank
conditions) and prove for themselves everything they use. So the Lean proof of
Theorem A uses no theorem of either preprint and none of the cited statements C1 to C9.
For the combinatorial core it follows [PROOF.md](PROOF.md), with one change of tool: it
works throughout with Gao, Gao and Gao's explicit depth vector in place of the least
weight of a path, and shows at the end that the two agree. For the point count (C7 in
[PROOF.md](PROOF.md)) it does not follow Gao, Gao and Gao's route through Plücker
coordinates and canonical matrices, but the shorter argument sketched under
[idea of the proof](#idea-of-the-proof). No gap was found in the written proof while
formalising it.

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run on 6 December 2026
(`tools/check_lean.sh tilted_r_polynomial_comparison --trusted-ref main`, with the
sandbox required), printed:

```
ACCEPTED  slug=tilted_r_polynomial_comparison  result : Claim  (Claim as defined in conjectures/tilted_r_polynomial_comparison/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 058fa52f2789e1c7   proof sha256: 77a079709a847543   files:Statement Basic GaleSort Gale Paths Order Descents Inversions Weights ReflOrd Recurrence Flatten Induct Exist TopCoeff QBG Interval Main Marked Moves Connect Comm Block BraidLocal MarkedInvProof PtDefs PtKeys PtSupport PtTilted PtCells PtLineCard PtLine PtCount PtRule3 PtMain Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

This output says that Lean's kernel accepts `result : Claim` with the three standard
axioms only. It was obtained in the repository where the work was done; the checker
there is the same file as here (the same fingerprint). Whether `Claim` says what the
papers say is a judgement made by reading [`Statement.lean`](Statement.lean) against
them (the last line of the output refers to that review, which is not in this
repository; what it found is summarised here). The previous check, of 4 December 2026,
covered the combinatorial core only (26 files; statement sha256 `0ae9dd963f7990a8`,
proof sha256 `d3b5f70bba87c555`).

**Who compared the statement.** The Lean statement was compared with the papers by AI
reviewers that wrote none of the Lean. On 4 December 2026 one compared every definition
of the combinatorial core with the TeX of Gao, Gao and Gao (arXiv:2602.05326v2), He and
Yu (arXiv:2610.14991v1) and Schremmer (arXiv:2306.05933v2), and tested the definitions
with programs written from the Lean text (n ≤ 4 in full, n = 5 on a sample), with no
failure. It found no error; its remarks are the reading choices listed under
[what the Lean claim says](#what-the-lean-claim-says). That check was made on an earlier
version of the claim, in which `MarkedInv` was a hypothesis. Later the same day
`MarkedInv` was proved and the hypothesis removed; two sessions (the one that wrote this
change and the one that applied it, each with its own script) compared the new
`Statement.lean` with the checked one, declaration by declaration, and found that only
`CoreClaim` and `Claim` changed, by dropping the hypotheses. On 6 December 2026 the
point-count part (`IsFlag`, `rankOn`, `openTilted`, `leA`, `PointCountClaim`) was
compared with the paper's Definition 4.1 by an AI reviewer that did not write the proof.
It found no discrepancy, and its programs, written from the paper and separately from
the Lean text, agree on which flags belong to the variety over the fields with 2 and 3
elements (n ≤ 4). Nobody has compared the Lean proof of `MarkedInv` with the proof of
Brenti, Fomin and Postnikov, or the Lean proof of the point count with Gao, Gao and
Gao's: both are different, direct proofs, and the checker is what vouches for them. The
Lean proofs themselves were not read in review; the kernel checked them. Authors and
checkers are the same family of AI models; no mathematician has read any of this.

### Besides the Lean check

What stands in for a machine check for Theorem B is weaker, and is this. (These
reviews and programs date from before the Lean check and covered the written proofs of
both theorems.)

1. **Two reviews.** Two sessions that wrote none of the proof, working one after the
   other, each compared both theorems with the TeX of the two papers, read every lemma
   and every case trying to break it, and found no hole. The second wrote its report
   before it opened the first one's; it knew only that the first had found no hole.
   The first asked for four small clarifications, which are in the text. The second
   read the proofs in the source behind the statements taken from Gao, Gao and Gao,
   and found that two numbers under which the proof cited that paper were wrong
   (Definition 2.20 for 2.16, Lemma 2.16 for 2.12). Both are corrected. No statement
   and no step of the proof changed.
2. **Programs written three times.** One set was written with the proof
   ([scripts/](scripts/)). A second set was written during the first review, from the
   definitions in the papers, before the first set was opened
   ([scripts/independent/](scripts/independent/)). A third set was written during the
   second review and shares no code with the other two
   ([scripts/second_review/](scripts/second_review/)). None finds a failure.
3. **Two tests that start from the definitions**, so they do not depend on the cited
   theorems:
   - *Counting points.* Every flag over a finite field is listed and the points of the
     tilted Richardson variety are counted from its defining rank conditions, then
     compared with the path formula: n = 2, 3, 4 over fields with 2, 3, 5 and 7
     elements (2 and 3 for n = 2), every case; n = 5 over the field with 2 elements,
     with two choices of the auxiliary sequence for each pair. No difference. The
     third set of programs counts again in its own way: n = 3 and 4 over the same
     four fields and n = 5 over the field with 2 elements, for several reflection
     orderings. No difference.
   - *The affine side.* He and Yu's polynomial is computed from their definition, as a
     Kazhdan–Lusztig R-polynomial of an affine Weyl group, and compared with the path
     formula: every pair for n ≤ 4, 1,500 random pairs for n = 5, 150 for n = 6. No
     difference. The third set does the same with its own code: the one example He
     and Yu computed themselves, every pair for n = 3 and 4, and 400 random pairs for
     n = 5. No difference.
4. **The statement itself** (the path sum against the four rules): every pair of
   permutations for n ≤ 6 (518,400 pairs at n = 6) and 60,480 pairs at n = 7. No
   difference.
5. **Every step of the proof**, lemma by lemma and case by case, for n = 3 and 4 in
   full and for samples at n = 5. No failure.
6. **The tests can fail.** Four deliberate errors (a wrong kind of ordering, paths of
   every weight, inverse permutations on one side, two cases of a rule exchanged) are
   all caught.

Computations are evidence, not proof, and nobody outside this project has read the
written part yet.

## Is it new?

**Fairly sure, not more.** No proof or disproof of either conjecture was found, in
whole or in part.

Searched on 2026-11-29, five times: three times by separate sessions (about 19:35 to
20:00, 20:03 to 20:09 and 20:35 to 20:47 UTC), and twice more with one fixed list of
queries before this page was published (21:17 to 21:22 and 22:14 to 22:20 UTC). The
second review did not search. Where: arXiv (the phrases "tilted Richardson", "tilted
Bruhat", "tilted R-polynomial", "tilted Kazhdan", "quantum Bruhat graph", "double
Bruhat graph", and the newest papers of the five authors); who cites the two papers
(only He and Yu cite Gao, Gao and Gao; nobody cites He and Yu); GitHub code, issues
and pull requests, with both arXiv numbers; public collections of
machine-found proofs (`lefttosolve2/open-math-agents`, `openai/math`,
`vincentkoc/solved-conjectures`, `s66lem/conjectures`); the registries and preprint
servers that groups working with AI use (aiXiv, Hexagon, Zenodo, `isitsolved.com`,
Palomar, the Luminary archive); MathOverflow; and the web. What "new" means here:
[docs/prior-art.md](../../docs/prior-art.md).

Searched again on 2026-12-04, 22:54 to 23:04 UTC, before the Lean files were added to
this page. Nothing new on either conjecture. Both papers are still at the versions above
(2602.05326v2, 2610.14991v1). Where: arXiv (the versions of both papers; the same
phrases; the newest papers of the five authors and of Schremmer); who cites the two
papers, in OpenAlex and Semantic Scholar (still only He and Yu cite Gao, Gao and Gao;
nobody cites He and Yu); OpenAlex phrase searches, which also reach Zenodo; GitHub code
search for both arXiv numbers (pages 1 to 3) and for the phrases, and issue and pull
request search for both numbers; the collections above and several more
(`the-omega-institute/trureturing`, `KenWuqianghao/kenwu-lab`,
`ericequalsfive/conjecture-resolutions`, `icyklop/ai-math-catalogue` and others); aiXiv
(its whole corpus), Hexagon, Zenodo, `isitsolved.com`, Palomar, the Luminary archive;
MathOverflow and Math Stack Exchange; and the web. The only new hits were a retrieval
benchmark that uses He and Yu's paper as a test document and an unrelated Zenodo record
on affine Richardson varieties. Not read: the files on one author's homepage (access
refused) and one registry's data file (`vibemathed.com`, which returned nothing).

Searched again on 2026-12-06, about 15:45 to 16:05 UTC, before the point count was
added to this page. Nothing new on either conjecture: no proof, disproof, partial answer,
announcement or formalisation by anyone else. Both papers are still at the versions above.
Where: arXiv (the version histories of both papers; the same phrases and several more,
such as "increasing paths" with Bruhat, and "R-polynomial" with "affine Weyl" or
"reflection order"; the newest papers of the five authors and of Schremmer); who cites
the two papers, in OpenAlex, Semantic Scholar and zbMATH Open (zbMATH Open lists no work
citing either); OpenAlex and zbMATH Open phrase searches; the web; GitHub code search for
both arXiv numbers and the phrases, including Lean code, and issue and pull request
search; the collections of machine-found proofs above and `google-deepmind/formal-conjectures`;
aiXiv (its whole corpus), Hexagon, Zenodo, `isitsolved.com`, Palomar, the Luminary
archive and `vibemathed.com` (its whole dataset); MathOverflow and Math Stack Exchange.
The only new hit is this result's own Zenodo archive, which now appears as a work citing
both papers. Not read: the files on one author's homepage (access refused, as on
4 December).

Reasons for doubt:

- The method is a standard one. The authors, or any specialist, could have a proof
  written and not yet posted.
- Several groups now work through the conjectures of recent papers with AI and post
  what they find within days. The newer of the two conjectures was seven weeks old.

Not searched: MathSciNet. zbMATH Open was searched on 5 and 6 December 2026, and the
works that Google Scholar lists as citing the source paper were read on 5 December
2026 (see [HISTORY.md](../../HISTORY.md)).

## Files

- [PROOF.md](PROOF.md): the proof, with the list of what it uses from the literature.
- [`Statement.lean`](Statement.lean): the definitions, `CoreClaim`, `PointCountClaim`
  and `Claim` (see [what the Lean claim says](#what-the-lean-claim-says)).
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, assembled from 34 helper files:
  - [`Basic.lean`](Basic.lean): simple reflections acting on positions, roots and
    coweights;
  - [`GaleSort.lean`](GaleSort.lean), [`Gale.lean`](Gale.lean): the shifted Gale order,
    lattice paths and the depth vector; Lemma 3.9 of Gao, Gao and Gao; Lemma 1;
  - [`Order.lean`](Order.lean), [`Exist.lean`](Exist.lean): the order ≲_**a** is a
    partial order, its interval criterion, and every pair has some **a** (Gao, Gao and
    Gao, Corollary 3.11, Theorems 3.12 and 3.13);
  - [`Descents.lean`](Descents.lean): **a**-descents, Lemma 7 and the lifting property
    (Theorem 3.23 of Gao, Gao and Gao);
  - [`Inversions.lean`](Inversions.lean): inversions under a transposition; the edges of
    the quantum Bruhat graph;
  - [`Weights.lean`](Weights.lean): weights and lengths under s_k (Lemma 6);
  - [`Flatten.lean`](Flatten.lean): flattening (Lemma 3.31 of Gao, Gao and Gao);
  - [`ReflOrd.lean`](ReflOrd.lean): Lemma 4 (an ordering with a given simple root last),
    proved directly;
  - [`Paths.lean`](Paths.lean): path sums, the least weight, the splitting Lemma 5;
  - [`Recurrence.lean`](Recurrence.lean): Proposition 8, the recurrence (cases D, A1, A2);
  - [`TopCoeff.lean`](TopCoeff.lean), [`QBG.lean`](QBG.lean),
    [`Interval.lean`](Interval.lean): quantum Bruhat graph paths against least-weight
    paths, ℓ(u, v), the tilted interval, and Lemma 2;
  - [`Induct.lean`](Induct.lean), [`Main.lean`](Main.lean): the induction behind the
    four rules and the assembly of `CoreClaim` from Lemma 3 (`main_of_lemma3`);
  - [`Marked.lean`](Marked.lean): Lemma 3 from `MarkedInv` (Claim 2 of its proof);
  - [`Moves.lean`](Moves.lean), [`Connect.lean`](Connect.lean),
    [`Comm.lean`](Comm.lean), [`BraidLocal.lean`](BraidLocal.lean),
    [`Block.lean`](Block.lean), [`MarkedInvProof.lean`](MarkedInvProof.lean): `MarkedInv`
    for every n, by moves between reflection orderings and matchings of marked paths;
  - the point count (`PointCountClaim`), in ten files:
    - [`PtDefs.lean`](PtDefs.lean): the definitions the proof uses: the last nonzero
      coordinate of a vector for a given order of the coordinates, the set of these
      positions for a subspace, and the cells of flags given by greedy pivots;
    - [`PtSupport.lean`](PtSupport.lean): a subspace has as many such positions as its
      dimension; how they give the ranks on an initial segment of the order;
    - [`PtKeys.lean`](PtKeys.lean): combinatorics of the cyclic orders and of the shifted
      Gale order on counts (Lemma 3.10 of Gao, Gao and Gao);
    - [`PtTilted.lean`](PtTilted.lean): the rank conditions read through these
      positions; the variety does not depend on **a** (their Corollary 4.10); the case
      u = v has exactly one point;
    - [`PtCells.lean`](PtCells.lean): the cells are disjoint, and when u ≲_**a** v the
      variety is the intersection of a cell for v and a cell for u;
    - [`PtLine.lean`](PtLine.lean): if a flag lies in the cell of w or of w s_i (with
      w(i) before w(i+1) in the order of that step), every flag that differs from it
      only in the (i+1)-th space lies in one of these two cells, and exactly one of
      them lies in the cell of w;
    - [`PtLineCard.lean`](PtLineCard.lean): there are q + 1 such flags;
    - [`PtCount.lean`](PtCount.lean): a counting lemma for classes of q + 1 elements,
      with no linear algebra;
    - [`PtRule3.lean`](PtRule3.lean): rule (3) for the cell counts, in the descent and
      the ascent case;
    - [`PtMain.lean`](PtMain.lean): the point counts satisfy the four rules, and so, by
      `CoreClaim`, equal the path formula (`pointCount_holds`).
- [scripts/](scripts/): the first set of programs; their outputs are in
  [scripts/README.md](scripts/README.md).
- [scripts/independent/](scripts/independent/): the second set, written separately;
  their outputs are in [logs/independent/](logs/independent/).
- [scripts/second_review/](scripts/second_review/): the third set, written during the
  second review; their outputs are in [logs/second_review/](logs/second_review/).
- `result.json`: the entry for the front page.

The 36 Lean files are byte for byte the files that were checked. Their comments refer to
[PROOF.md](PROOF.md) and its numbering, and to working notes that are not in this
repository (a file map, and a plan with proof sketches for the `Pt*` files); the comments
are not part of what Lean checks. The programs were written
before the Lean files and test the written proof.
