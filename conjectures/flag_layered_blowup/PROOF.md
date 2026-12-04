# Flag layered families: the proof on paper

**What this file is.** A proof on paper of the general statements behind this result.
It was written by one AI session and read line by line by a second session that did not
write it. No mathematician has refereed it. Since 4 December 2026 its statements are
also machine-checked, all in this folder under one `Claim` (see the last section). Not
machine-checked: the theorem of 2010 cited in Corollary 6, on which one consequence (no
linear bound uniform in r) rests; and two explicit counts that are steps of this proof
(Proposition 2 and the first sentence of Theorem 3), which the Lean proofs replace by
constructions of their own.

**Whose results these are.** The conjecture of Benedetti and Menara (arXiv:2611.08071,
Conjecture 7.1) is false, and the disproof is not from here: first a note by IRSI
(irsi.ai, dated 8 November 2026, one family of triples with 29 layers on 30 points,
written proof), then a Lean proof of a counterexample of that size by the GitHub user
`rterzini` (pull request 112799 of `lefttosolve2/open-math-agents`, Left to Solve,
29 November 2026, 19:08 UTC). The work here started from reading the latter. The upper
bound in Theorem 4 is not from here either: it is Salem Levinstein's (`s66lem/conjectures`,
folder `results/benedetti-menara-flag-layered/`, 25 November 2026, Zenodo record
24536099). What is claimed here is the **lower bound**: Theorem 1, Theorem 3 and
Corollaries 5 and 6. Proposition 2 gives a construction for a bound of a known kind and is
not claimed as new.

## Definitions

All sets are finite. A **1-layered family of r-sets** is a set 𝓕 of r-element sets with
a map λ from 𝓕 onto {0, 1, …, N} such that for every nonempty set S the set

    λ[S] = { λ(F) : F ∈ 𝓕, S ⊆ F }

is an interval of integers (possibly empty). L_t = λ⁻¹(t) is the t-th **layer**; there
are N + 1 layers, all nonempty. The **vertices** of 𝓕 are the elements of its members.
Two different vertices are **adjacent** if some member contains both. 𝓕 is **flag** if
no member F has a vertex w ∉ F adjacent to every vertex of F. This is the definition of
arXiv:2611.08071, Sections 2 and 7: no member lies in a clique with one vertex more.

**Which "flag".** A stronger condition would be that the graph of adjacent pairs has no
clique of r + 1 vertices at all. For the families below the two conditions differ: the
published counterexample and the families of Theorem 3 contain cliques of four vertices
made of copies only (four copies of pairwise adjacent base vertices), with no member
inside them. Nothing in this file says anything about the conjecture under the stronger
condition.

F(m, r) is the largest number of layers of a 1-layered family of r-sets with at most m
vertices, and Φ(m, r) the same for flag families. Both are nondecreasing in m. The
conjecture said Φ(m, r) ≤ m − r + 1.

For r = 2 a 1-layered family is a graph without isolated vertices whose edges are
coloured with 0, …, N, every colour used, so that the colours at each vertex form an
interval; it is flag exactly when the graph has no triangle.

## Theorem 1 (blow-up)

*Let q ≥ 1 and let 𝓗 be a 1-layered family of q-sets with n vertices, f members and t
layers. 𝓗 need not be flag. For every s ≥ 1 there is a flag 1-layered family of
(q+1)-sets with exactly ns + f vertices and exactly s(t + q − 1) − q + 1 layers.*

**Construction.** Let λ be the layer map of 𝓗. The new vertices are the pairs (v, i)
with v a vertex of 𝓗 and 0 ≤ i ≤ s − 1 (the *copies* of v), and one *label* x_E for
each member E of 𝓗; that is ns + f vertices. For E ∈ 𝓗 and a function i : E → {0, …,
s − 1} put

    M(E, i) = { (v, i(v)) : v ∈ E } ∪ { x_E },      Λ(M(E, i)) = s·λ(E) + Σ_{v ∈ E} i(v).

𝓕 is the set of all M(E, i). Each has q + 1 elements, and M(E, i) determines E (by its
label) and i, so Λ is well defined. Every new vertex lies in a member.

**The layers are 0, …, s(t − 1) + q(s − 1).** For fixed E the sum Σ i(v) takes every
value from 0 to q(s − 1), so the members with label x_E fill the layers s·λ(E), …,
s·λ(E) + q(s − 1). λ(E) takes every value 0, …, t − 1, and consecutive blocks of layers
overlap or touch because q(s − 1) ≥ s − 1. So Λ is onto {0, …, s(t − 1) + q(s − 1)},
which has s(t + q − 1) − q + 1 elements.

**Intervals.** Let S be a nonempty set contained in some member M(E₀, i₀). S contains at
most one label, and its other elements are copies (v, j_v) of *different* vertices v of
E₀. Let σ be the set of these v, k = |σ| and c = Σ_{v ∈ σ} j_v. For a member E ⊇ σ of
𝓗, the members M(E, i) containing all the copies in S are those with i(v) = j_v on σ;
the remaining q − k values are free, so their layers are exactly

    J(E) = [ s·λ(E) + c ,  s·λ(E) + c + (q − k)(s − 1) ].

- If S contains a label, it is x_{E₀}, the members containing S are those M(E₀, i)
  above, and Λ[S] = J(E₀) is an interval.
- If S contains no label, then σ ≠ ∅ and Λ[S] is the union of the J(E) over all members
  E ⊇ σ of 𝓗. The set A = λ[σ] is an interval because 𝓗 is 1-layered. If k = q then
  σ = E₀ is the only member containing σ and Λ[S] = J(E₀). If k < q, then for a and
  a + 1 in A the interval starting at s·a + c ends at s·a + c + (q − k)(s − 1) ≥
  s·(a + 1) + c − 1, so it touches or overlaps the one starting at s·(a + 1) + c; hence
  the union over the interval A is an interval.

**Flag.** The label x_E lies only in members M(E, i), so its neighbours are copies of
vertices of E. Two copies (v, i), (v, j) of the same vertex are never adjacent, because
a member contains one copy of each of its base vertices. Suppose w ∉ M(E, i) is
adjacent to every vertex of M(E, i). Being adjacent to x_E, it is a copy (v, j) with
v ∈ E and j ≠ i(v). But then it is not adjacent to (v, i(v)) ∈ M(E, i). ∎

**Remarks.** (a) The published counterexample (r = 3, m = 30, 29 layers) is the case
𝓗 = the complete graph K_4 with layers {01}, {02, 13}, {03, 12}, {23} and s = 6:
4·6 + 6 = 30 vertices and 6·5 − 1 = 29 layers. General s gives 5s − 1 layers on 4s + 6
vertices. (b) The excess over the conjectured bound is
s(t + q − 1) − q + 1 − (ns + f − q) = s(t + q − 1 − n) − f + 1, so every base with more
than n − q + 1 layers gives counterexamples for large s.

## Proposition 2 (a graph with about 2n layers)

*For all integers B ≥ 2 and T ≥ 1 there is a 1-layered family of 2-sets with exactly T
layers, n ≤ T/2 + T/(2B) + 2B vertices and f ≤ (2B − 1)·n members.*

Bounds of this kind (2n − O(√n) layers) are attributed to the polymath 3 project in
Santos's survey (arXiv:1307.5900, Section 3) without a construction, so one is given.

**Construction.** Put w = 2B − 1. Take vertices r_i (*regular*) and h_k (*hubs*) for all
integers i, k, and coloured edges

1. r_i r_j with 0 < j − i ≤ w, colour i + j;
2. h_k r_i with kB ≤ i ≤ kB + B − 1, colour 2i;
3. h_k r_{i+B} with kB ≤ i ≤ kB + B − 2, colour 2i + 1.

Two vertices are joined by at most one edge: in 2 the index of the regular vertex is in
[kB, kB + B − 1] and in 3 it is in [kB + B, kB + 2B − 2].

*Colours at r_i.* Edges 1 give i + j for 0 < |i − j| ≤ w, that is [2i − w, 2i + w]
without 2i. Edge 2 (with k = ⌊i/B⌋) gives 2i. An edge 3 at r_i, if there is one, has
colour 2(i − B) + 1 = 2i − w. So the colours at r_i are exactly [2i − w, 2i + w].

*Colours at h_k.* The even numbers 2kB, …, 2kB + 2B − 2 from 2 and the odd numbers
between them from 3: exactly [2kB, 2kB + 2B − 2].

Every integer is a colour: 2i + 1 = i + (i + 1) and 2i = (i − 1) + (i + 1) (w ≥ 3).

Now keep only the edges with colour in [0, T − 1], and the vertices on them. Each
vertex keeps the colours of an interval, each colour 0, …, T − 1 is used, and a 2-set
is in one layer; so this is a 1-layered family of 2-sets with T layers.

*Count.* r_i survives iff [2i − w, 2i + w] meets [0, T − 1], iff −(B − 1) ≤ i ≤
⌊T/2⌋ + B − 1: at most T/2 + 2B − 1 regular vertices. h_k survives iff 0 ≤ k ≤
⌊(T − 1)/(2B)⌋: at most (T − 1)/(2B) + 1 hubs. So n ≤ T/2 + T/(2B) + 2B. Every edge 1
is counted at its endpoint of smaller index, which has at most w of them, and every hub
has at most w edges; so f ≤ w·n. ∎

## Theorem 3 (triples: lower bound)

*For all integers B ≥ 2, T ≥ 1, s ≥ 1 there is a flag 1-layered family of 3-sets with
exactly s(T + 1) − 1 layers and at most (T/2 + T/(2B) + 2B)(s + 2B − 1) vertices.
Consequently Φ(m, 3) ≥ 2m − O(m^{3/4}).*

**Proof.** Apply Theorem 1 with q = 2 to the family of Proposition 2: s(T + 1) − 1
layers and ns + f ≤ n(s + 2B − 1) vertices.

For the consequence let m be large, B = ⌈m^{1/4}⌉, s = B², and let T be the largest
integer with g(T) := (T/2 + T/(2B) + 2B)(B² + 2B − 1) ≤ m; T ≥ 1 because g(1) ≤ 3B³ ≤ m
for large m. Then g(T + 1) > m gives

    (T + 1)·(1/2)(1 + 1/B)(B² + 2B) > m − 2B(B² + 2B),

and, using 1/((1 + 1/B)(1 + 2/B)) ≥ 1 − 3/B,

    Φ(m, 3) ≥ B²(T + 1) − 1 ≥ 2(m − 2B³ − 4B²)(1 − 3/B) − 1 ≥ 2m − 6m/B − 4B³ − 8B² − 1,

which is 2m − O(m^{3/4}). ∎

For a feeling of the sizes: B = 4, T = 151, s = 55 gives 8,359 layers on 6,216 vertices
(ratio 1.34; the conjecture allows 6,214), and B = 40, T = 3200, s = 1600 gives
5,121,599 layers on 2,879,960 vertices (ratio 1.78).

## Theorem 4 (triples: upper bound; known, not from here)

*Φ(m, 3) ≤ 2m − 4 for every m ≥ 3; Levinstein's count gives 2m − 5. With Theorem 3,
Φ(m, 3) = 2m − o(m).*

**This bound is Levinstein's.** `s66lem/conjectures`,
`results/benedetti-menara-flag-layered/PROOF.md`, Section 4 (25 November 2026; Zenodo
record 24536099) states that every flag 1-layered family of r-sets on m vertices has at
most 2^{r−2}(m − r) + 1 layers, half of the paper's Theorem 2.1; for r = 3 that is
2m − 5. That note words "flag" in the stronger way (no clique of r + 1 vertices at all).
Its argument rests on links and ranges of layers staying flag, which also holds for the
paper's weaker property (the paper says so, and Step 1 below checks it for triples), and
on the case r = 2, where the two wordings agree. The case r = 2 is the conjecture for
graphs. That note proves it and gives a Lean file for it (read here, not run), and it
was already a published theorem:

> **Theorem (Hudák, Kardoš, Madaras, Vrbjarová, *On improper interval edge colourings*,
> Czechoslovak Math. J. 66 (2016), 1119–1128, Theorem 2.5).** In an improper interval
> colouring of a connected triangle-free graph on n vertices (colours 1, …, k all used,
> the colours at each vertex form an interval) one has k ≤ n − 1.

So that the bound used on this page does not depend on how "flag" is worded, the same
argument is written out here from the paper's definition, with the slightly weaker
count 2m − 4. **It is a check, not a new result.**

*Step 0: Φ(n, 2) ≤ n − 1.* Let 𝓖 be a flag 1-layered family of 2-sets with n vertices:
a triangle-free graph with an interval colouring. On each connected component the set
of colours is an interval (the intervals of adjacent vertices share a colour), so the
theorem applies to it: a component with n_j vertices uses at most n_j − 1 colours.
Summing, the number of colours is at most n − 1.

*Step 1: ranges of links are flag.* Let 𝓕 be a flag 1-layered family of 3-sets, v a
vertex, and R an interval of layers each of which has a member containing v. Then
𝓖 = { F ∖ {v} : v ∈ F ∈ 𝓕, λ(F) ∈ R }, layered by λ, is a 1-layered family of 2-sets
(λ[S ∪ {v}] ∩ R is an interval) with |R| layers. It is flag: if u, u′, w were a triangle
in it with {u, u′, v} ∈ 𝓕, then w would be adjacent in 𝓕 to u, u′ and v.

*Step 2: blocks* (the argument of Larman and Barnette, as in arXiv:2611.08071, proof of
Theorem 2.1). Let 𝓕 have layers L_0, …, L_N and m vertices. Put s_1 = 0; while
s_i ≤ N let l_i ≥ s_i be the largest index such that L_{l_i} and L_{s_i} share a
vertex, pick such a vertex v_i, and put s_{i+1} = l_i + 1. The i-th block is the range
[s_i, l_i]; let k be the number of blocks and n_i the number of vertices used by the
members of the i-th block. By the interval property v_i lies in a member of every layer
of its block. By Step 1 the link of v_i in the block is a flag family of 2-sets with
l_i − s_i + 1 layers on at most n_i − 1 vertices, so by Step 0

    l_i − s_i + 1 ≤ n_i − 2.

Blocks i and j with j ≥ i + 2 share no vertex: a vertex in a layer ≤ l_i and in a layer
≥ s_{i+2} = l_{i+1} + 1 would lie in L_{s_{i+1}} and in L_{l_{i+1}+1}, against the
choice of l_{i+1}. So the odd blocks use at most m vertices in total, and so do the
even blocks. If k = 1, N + 1 ≤ m − 2 ≤ 2m − 4. If k ≥ 2,

    N + 1 = Σ_i (l_i − s_i + 1) ≤ Σ_i n_i − 2k ≤ 2m − 2k ≤ 2m − 4. ∎

## Corollary 5 (every r ≥ 3)

*Φ(m + 1, r + 1) ≥ Φ(m, r). Hence for every fixed r ≥ 3, Φ(m, r) ≥ 2m − O(m^{3/4}), and
the conjecture fails for every r ≥ 3.*

**Proof.** Add one new vertex z to every member of a flag 1-layered family 𝓕 of r-sets
and keep the layers. For S ∌ z the layers containing S are unchanged; for S = S′ ∪ {z}
they are those of S′, or all layers if S′ = ∅. If w ∉ F ∪ {z} is adjacent to all of
F ∪ {z} in the new family, it is adjacent to all of F in 𝓕. So the new family is flag
and 1-layered, with the same number of layers and one more vertex. Then
Φ(m, r) ≥ Φ(m − r + 3, 3). ∎

## Corollary 6 (no linear bound uniform in r)

*For every 1-layered family 𝓗 of q-sets with n vertices and t layers,*

    liminf_{m → ∞} Φ(m, q + 1)/m ≥ (t + q − 1)/n.

*In particular liminf Φ(m, q + 1)/m ≥ sup_n F(n, q)/n: per vertex, flag families of
(q+1)-sets are at least as long as arbitrary families of q-sets.*

**Proof.** In Theorem 1 take s = ⌊(m − f)/n⌋. ∎

Eisenbrand, Hähnle, Razborov and Rothvoß (Math. Oper. Res. 35 (2010) 786–794; quoted as
H_clc(4d, d) ≥ Ω(d²/log d) in Santos's survey, Section 3, where "connected layer
families" are the 1-layered families of sets) construct families of d-sets on 4d
vertices with at least c·d²/log d layers. With Corollary 6, liminf Φ(m, d + 1)/m ≥
c′·d/log d. **This last statement rests on that cited theorem, which was read here only
as the survey quotes it and was not checked.** Everything else above is proved here,
except the theorem of 2016 quoted in Theorem 4.

## Scripts (plain Python 3, no packages)

`scripts/families.py` has a checker `check(layers, flag)` that tests the definitions
directly (all subsets of all members; common neighbours for flagness) and the
constructions `blowup` (Theorem 1), `graph_family` (Proposition 2), `cone`
(Corollary 5). Run the scripts from inside `scripts/`.

| Script | What it checks | Result | Time |
|---|---|---|---|
| `families.py` | K_4 base, and its blow-up with s = 6 is the published example | ok | under 1 s |
| `test_graph_family.py` | Proposition 2 for B = 2..8 and 44 values of T each: 1-layered, T layers, both counts | ALL OK (`logs/graph_family.log`) | 1 s |
| `test_blowup.py` | Theorem 1 on 16 named bases (ranks 1, 2, 3; cones; graph families) with s = 1, 2, 3, 4, 6, 7 and on 60 random 1-layered bases with s = 2, 3: flag, 1-layered, vertex and layer counts; two controls that must be rejected | ALL OK (`logs/test_blowup.log`) | 2 s |
| `test_blowup.py big` | Theorem 3 for (B, T, s) = (3, 71, 29): 2,087 layers on 1,745 vertices; and (4, 151, 55): 8,359 layers on 6,216 vertices, 1,999,525 members | ok (`logs/test_blowup_big.log`) | 90 s, a few GB of memory |
| `bounds.py` | a simpler inequality than the one in the proof of Theorem 3 (layers ≥ (2 − 10/B)·m with T = 2B², s = B²), for B = 2..40 on the true sizes | ALL OK (`logs/bounds.log`) | 2 s |
| `independent_check.py` | written separately for the review of this proof, without the other scripts: Proposition 2 for 270 pairs (B, T); twelve blow-ups of those graphs, with the block inequalities of Theorem 4; Theorem 1 on 145 blow-ups of 37 bases of ranks 1 to 4, most of them random and not flag; the published example and its cones; the arithmetic of Theorem 3 on the true sizes for m up to 10⁷. It first rejects three deliberately wrong families | ALL OK (`logs/independent_check.log`) | 8 s |

Scripts test cases; they prove nothing. Not tested by script: the cited theorem in
Corollary 6.

## What is in Lean and what is not

Everything below is in this folder; the checker's output is on
[this result's page](README.md#machine-check). `Statement.lean` defines one `Claim`, the
conjunction of six statements:

- `TripleClaim`: for every k ≥ 1 there are m, N and a flag 1-layered family of 3-subsets
  of `Fin m` with N layers and 2·k·m < k·N + m, that is, N > (2 − 1/k)·m. Proof:
  `Triple.lean`. It follows this file: `blow_good` is Theorem 1 for q = 2 (for a graph
  whose layers are indexed by all integers), `graph` is the graph of Proposition 2,
  `pullback` cuts out the layers 0, …, N − 1 and moves them to `Fin m`, and `family`
  gives, for B ≥ 2 and s ≥ 1, a family with s·2BK layers on (BK + 2B + K)(s + 2B − 1)
  vertices; `triple_result` takes B = K = 10k and s = 100k². (The window is cut in the
  blow-up, not in the graph, so the counts differ slightly from Theorem 3.)
- `BlowupClaim`: Theorem 1 for every q ≥ 1 (on a set of ns + f points, so at most that
  many vertices; the corollaries need no more). Files `BlowDefs.lean` to `BlowupFin.lean`.
- `TransferClaim`: the inequality of Corollary 6. File `Transfer.lean`.
- `UnboundedRatio ↔ NoUniformLinearBound`: "no linear bound uniform in r" holds if and only
  if 1-layered families have unboundedly many layers per vertex. File `Transfer.lean`.
- `RateClaim` and `FailsEveryR`: the rate 2m − O(m^{3/4}) for every m and every r ≥ 3, and
  more than (2 − 1/k)·m layers for every r ≥ 3 and k ≥ 1 (Theorem 3 and Corollary 5).
  Files `Cone.lean`, `RateThree.lean`, `RateAll.lean`.

**Not in Lean:** the theorem of Eisenbrand, Hähnle, Razborov and Rothvoß cited in
Corollary 6 (so "no linear bound uniform in r" rests on that citation); the explicit
counts of Proposition 2 and of the first sentence of Theorem 3 (the Lean proofs use their
own constructions; the rates are checked). Theorem 4 is someone else's result; only the
check with the constant 2m − 4 is written out here.
