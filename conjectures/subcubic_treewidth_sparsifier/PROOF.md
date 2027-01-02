# No constant-factor treewidth or pathwidth sparsifiers of bounded degree

**Theorem.** For every `Δ` and every `C` there is a finite graph `G` such that every subgraph `H` of `G` with
maximum degree at most `Δ` has `C · pw(H) < tw(G)`. So also `C · tw(H) < tw(G)` and `C · pw(H) < pw(G)`.
In numbers: there are graphs `G` of arbitrarily large treewidth `k` in which every such `H` has
`pw(H) ≤ 192 Δ k / √(log₂ k)`.

This is the proof that is checked in Lean, in words. The file with each part is named in brackets.

## The graph [`Proof.lean`, `near`]

Let `s ≥ 3`, `d = s²`, `r = 6s`, `n = 2^d`. The graph `G = G_s` has the `n` vectors of `{0,1}^d` as vertices; two
different vectors are joined when they differ in at most `r` coordinates.

## 1. Sparse subgraphs have small pathwidth [`PathDec.lean`]

Let `H` be a subgraph of `G` with maximum degree at most `Δ`. For a subcube `Q` with `m` free coordinates let `p(Q)` be
the least possible largest bag in a path decomposition of `H[Q]`. Claim: `p(Q) ≤ 1 + Σ_{j=1}^m rΔ 2^{j-1}/j`.

Induction on `m`; `m = 0` is one vertex. Let `m ≥ 1`. For a free coordinate `i` and a value `b` let `S(i,b)` be the
set of the vectors `x` in `Q` with `x_i = b` that have a neighbour `y` in `H[Q]` with `y_i ≠ b`. A vector `x` has at most `Δ`
neighbours, and each differs from it in at most `r` coordinates, so `x` is in at most `rΔ` of these sets. So the sizes
of the `2m` sets add up to at most `rΔ 2^m`, and one of them, `S(i,b)`, has at most `rΔ 2^{m-1}/m` elements. Cut `Q` along `i`
into two subcubes `Q_0`, `Q_1`. Every edge of `H` between them has an end in `S(i,b)`. Put the path decompositions of `H[Q_0]`
and `H[Q_1]` one after the other and add `S(i,b)` to all bags. This is a path decomposition of `H[Q]`. ∎

`Σ_{j=1}^d 2^{j-1}/j ≤ 2^{d+1}/d` (induction on `d`), so `pw(H) ≤ 2rΔ 2^d/d = 12 Δ n / s`.

## 2. Two big sets of vectors are not far apart [`Cube.lean`]

**Lemma.** Let `t > 1` be real, and let `A, B ⊆ {0,1}^d` be such that `a` and `b` differ in at least `D` coordinates
for all `a ∈ A`, `b ∈ B`. Then `|A| |B| t^D ≤ ((1+t)²/t)^d`.

*Proof.* Induction on `d`. For `d = 0` both sets have at most one element, and `D = 0` if neither is empty. Let
`M = ((1+t)²/t)^{d-1} t^{-D}`, and split `A`, `B` by the first coordinate into `A_0, A_1, B_0, B_1`. By induction
`|A_i||B_i| ≤ M`, and `|A_i||B_{1-i}| ≤ tM`, as the remaining parts of these vectors differ in at least `D - 1` coordinates. Put
`u = |A_0||B_1|`, `v = |A_1||B_0|`. Then `uv = |A_0||B_0| · |A_1||B_1| ≤ M²` and `u, v ≤ tM`. From `(tM - u)(tM - v) ≥ 0` we get
`u + v ≤ (t + 1/t) M`. Hence `|A||B| ≤ (2 + t + 1/t) M = ((1+t)²/t) M`. ∎

Take `t = 1 + 1/s` and `D = 6s`. Then `(1+t)²/t ≤ 4(1 + 1/s²)`, so the right side is at most `4^d e`, and
`t^{6s} ≥ 2^6`. So two disjoint sets `A`, `B` with no edge of `G` between them satisfy `|A||B| ≤ e n²/64 < n²/16`.

## 3. The whole graph has large treewidth [`Tree.lean`, `Balance.lean`]

Suppose `G` has a tree decomposition in which all bags have fewer than `n/8` vertices. Choose a root. The nodes whose bags
contain a vertex `v` form a subtree; let `top(v)` be its node next to the root, and for a node `i` let `D(i)` be the set of the
`v` with `top(v) = i` or `top(v)` below `i`. Let `i` be a node as deep as possible with `|D(i)| ≥ n/2`; the root has this property, so `i` exists.

Remove the bag of `i`. The other vertices fall into classes: one class for each child `c` of `i`, the vertices of `D(c)`, and one
class for the vertices not in `D(i)`. There is no edge between different classes: two adjacent vertices share a bag, and if the
subtree of one of them lies below the child `c`, the subtree of the other lies there too or goes through `i`. Each class has at most `n/2` vertices,
and together they have more than `7n/8`.

Add classes one at a time until the total is at least `n/4`. If the last class alone has at least `n/4` vertices, take it alone. Either
way we have a group of classes with at least `n/4` and at most `n/2` vertices, and the other classes have more than `3n/8`. So there are two sets with
no edge between them and `|A||B| ≥ 3n²/32 > n²/16`, which contradicts part 2. So some bag has at least `n/8` vertices, and `tw(G) ≥ n/8 - 1`.

## Together [`Widths.lean`, `Proof.lean`]

`n ≤ 8 (tw(G) + 1) ≤ 16 tw(G)`, so `s · pw(H) ≤ 12 Δ n ≤ 192 Δ tw(G)`, and `s` is as large as we like. As `tw(H) ≤ pw(H)` and
`tw(G) ≤ pw(G)`, no constant works for treewidth, and none for pathwidth. As `tw(G) ≤ n = 2^{s²}`, we have `√(log₂ tw(G)) ≤ s`, which gives the bound
in numbers. ∎

## Remarks (not in Lean)

- The ordinary hypercube works too: its treewidth is of order `n/√d` (Chandran and Kavitha 2006), and part 1 with `r = 1` gives
  `pw(H) = O(Δ n/d)`. The graph above is used because its lower bound is short.
- If a graph of maximum degree 3 is a minor of `G`, then `G` has a subgraph of maximum degree 3 with at least the same treewidth (a
  subdivision of that graph). So minors of maximum degree 3 do not keep a constant fraction either.
- Known in the other direction (Chekuri and Chuzhoy 2015): a subcubic subgraph with treewidth `k / polylog k` always exists.
- Not settled here: whether there are always minors with `poly(k)` vertices, and **no** bound on the degree, that keep a constant fraction
  (asked by Chekuri and Chuzhoy).
