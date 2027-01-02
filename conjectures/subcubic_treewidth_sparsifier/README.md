# No linear treewidth or pathwidth sparsifiers of bounded degree

**Theorem.** For every Δ and every c > 0 there is a finite graph G such that every subgraph H of G with maximum degree at most Δ has tw(H) < tw(G)/c. The same is true for pathwidth in place of treewidth.

So the answer to a question on Antoine Amarilli's list of open questions (2017), which asks this for Δ = 3, is no for treewidth and for pathwidth. **The whole theorem is checked in Lean, with no hypotheses.** Chekuri and Chuzhoy (2015) proved that a subgraph of maximum degree 3 with treewidth at least tw(G)/polylog(tw(G)) always exists; here are graphs where the loss is at least of order √(log tw(G)). The exact loss stays open. Proved with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [written proof](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [machine check](#machine-check)

**How to cite.** Marcos Martín Salvador, "No linear treewidth or pathwidth sparsifiers of bounded degree", conjecture-proofs, 2 January 2027, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/subcubic_treewidth_sparsifier>.

| | |
|---|---|
| Kind | Full resolution (answered: no) |
| Outcome | Answered: no |
| Source | [A. Amarilli, "List of open questions"](https://a3nm.net/work/research/questions/#linear-treewidth-and-pathwidth-sparsifiers), section "Linear treewidth and pathwidth sparsifiers" (last seen open: 2017) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 1,100 lines of Lean in 7 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by another instance of Claude, which did not write it (2 January 2027) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

The *treewidth* of a network measures how tangled it is: a tree has treewidth 1, a square grid with k rows has treewidth k, and n points that are all joined to each other have treewidth n − 1. Many problems that are hard in general are easy on networks of small treewidth.

Take a very tangled network and remove lines until every point has at most three. How much of the tangle can be kept? Chekuri and Chuzhoy showed that one can keep almost all of it, up to a factor that grows very slowly with the size of the tangle. Is a fixed share always possible, say one hundredth? This is the question. The answer is no, and it stays no if four, five, or any other fixed number of lines per point is allowed.

**What is not proved.** How much is lost in the worst case. Between the factor √(log k) here and the power of log k of Chekuri and Chuzhoy the truth is open. The constants here are large: for Δ = 3 the last bound below says something only for graphs of enormous size.
They also ask another question, which stays open: is there always a *minor* (lines may be contracted too) with a polynomial number of vertices in k, and no bound on the degrees, that keeps a constant fraction?

## The statement as printed

Amarilli's list, section "Linear treewidth and pathwidth sparsifiers":

> Does there exist a constant c such that every graph G contains a subgraph G′ which is subcubic (i.e., all vertices have degree at most 3) and such that tw(G′) ≥ tw(G)/c, where tw denotes the treewidth? Same question for pathwidth.

Both are answered no.

## What is proved

[`Statement.lean`](Statement.lean) defines treewidth and pathwidth in the usual way, by tree decompositions and path decompositions, and states for every Δ:

- **`¬ TreewidthQuestion Δ`**: there is no real number c such that every finite nonempty graph G has a subgraph H with at most Δ neighbours at every vertex and tw(G) ≤ c · tw(H). For Δ = 3 this is the first question. H may be any subgraph; it need not contain all vertices.
- **`¬ PathwidthQuestion Δ`**: the same for pathwidth.
- **`Loss Δ`**: there are finite graphs G of arbitrarily large treewidth k such that every subgraph H with at most Δ neighbours at every vertex has pw(H) ≤ 192 Δ k / √(log₂ k). As tw(H) ≤ pw(H), this bounds the treewidth of H too.

As a test of the definitions, [`Widths.lean`](Widths.lean) proves that the complete graph with n + 1 vertices has treewidth n and pathwidth n.

## Idea of the proof

[`PROOF.md`](PROOF.md) has all details on one page.

**The graph.** Take all 0-1 vectors of length d = s², and join two of them if they differ in at most 6s places. Let n = 2^d be their number.

**1. Sparse subgraphs fall apart.** Let H be a subgraph with at most Δ neighbours at every vertex. Each of its at most Δn/2 edges changes at most 6s of the d coordinates. So some coordinate is changed by few edges, at most 3sΔn/d. Cut the cube in two halves there, and do the same in each half, and so on. Put the path decompositions of the two halves one after the other, and add to all bags one end of each edge between them.
The sizes add up to O(sΔn/d) = O(Δn/s), as the cuts of smaller and smaller cubes get smaller quickly.

**2. The whole graph does not.** If A and B are sets of vectors such that each vector of A differs from each of B in at least D places, then |A| |B| t^D ≤ ((1+t)²/t)^d for every t > 1. This is an induction on d. With t = 1 + 1/s it says that two sets without edges between them satisfy |A| |B| < n²/16. But in every tree decomposition of a graph, some bag cuts the rest into two sets without edges between them, and if all bags have fewer than n/8 vertices both sets can be made large, such that |A| |B| > n²/16.
So some bag has at least n/8 vertices.

So tw(G) is at least n/8 − 1, and pw(H) is at most 12Δn/s, where s is as large as we like.

## Machine check

**The whole theorem is checked in Lean, with no hypotheses.** The checker ([`tools/check_lean.sh`](../../tools/check_lean.sh)) was run on 2 January 2027, in the repository where the work was done, on the Lean files that are copied here unchanged, and printed:

```
ACCEPTED  slug=subcubic_treewidth_sparsifier  result : Claim  (Claim as defined in conjectures/subcubic_treewidth_sparsifier/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: e338adfa2506faa9   proof sha256: df791ac6b06faca2   files:Statement Tree Widths Balance Cube PathDec Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 9885a208779c78e5 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

(`REVIEW.md` in the last line is the review file of the repository where the work was done.) The output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement, made by reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves |
|---|---|
| [`PathDec.lean`](PathDec.lean) | step 1: a path decomposition by cutting the cube |
| [`Cube.lean`](Cube.lean) | step 2: two big sets of vectors are not far apart |
| [`Tree.lean`](Tree.lean), [`Balance.lean`](Balance.lean) | step 2: small bags give two big sets without edges between them |
| [`Widths.lean`](Widths.lean) | tw ≤ pw, and the widths of complete graphs |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` |

## Is it new?

**Fairly sure.** Searched twice on 2 January 2027: arXiv and other literature databases, the web, GitHub, and the public catalogues of results found by machines. The titles of the last two years were read, and the papers that could matter were opened. None answers the question.

What was known:

- a subgraph of maximum degree 3 with treewidth at least k/polylog(k) always exists (C. Chekuri and J. Chuzhoy, [Degree-3 treewidth sparsifiers](https://arxiv.org/abs/1410.1016), SODA 2015);
- the hypercube with 2^d vertices has treewidth of order 2^d/√d (Chandran and Kavitha 2006), and it does not have a 3-regular *expander* with more than a constant times 2^d/d edges as a minor (Hogan, Michel, Scott, Tamitegama, Tan and Tsarev, [Tight bounds for hypercube minor-universality](https://arxiv.org/abs/2502.06629), 2025). Together this rules out sparsifiers that are expanders. That paper also counts how often edges cross each coordinate, as step 1 does. The same case follows from a theorem of Rosenthal on a parameter close to treewidth ([Beating treewidth for average-case subgraph isomorphism](https://arxiv.org/abs/1902.06380), 2019). New here is that it holds for every subgraph of bounded degree.

Zenodo's own search did not answer, so its records were searched through DataCite. The discussion of the question on a public forum (2017) could not be opened with the tools used. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean) and the five other Lean files in the table above.
- [`PROOF.md`](PROOF.md): the written proof, in the order of the Lean files.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
