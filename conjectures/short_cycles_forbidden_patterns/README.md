# Razborov's theorem on short directed cycles, for every length

**Theorem.** Let l ≥ 3 and let D be a digraph on n vertices with no directed cycle of length at most l. If D has no induced in-pendant, no induced out-pendant and no induced quasi-k-cycle for 4 ≤ k ≤ l + 1, then some vertex of D has out-degree at most (n − 1)/l.
The same holds with *in-fan* in place of *out-pendant*, and with *squared path* in place of *out-pendant*. The bound is attained.

The patterns are listed [below](#overview).

**The whole theorem is checked in Lean.** Caccetta and Häggkvist (1978) conjecture the same bound for every digraph; that stays open. The case l = 3 with the out-pendant is a theorem of Razborov (2012). For l ≥ 4 Bai (2014) had to exclude one more pattern, the double 3-path, and asked whether it can be removed. It can.
The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) (two pages) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Razborov's theorem on short directed cycles, for every length", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/short_cycles_forbidden_patterns>.

| | |
|---|---|
| Kind | Partial result on the conjecture of Caccetta and Häggkvist; it answers the question of Bai about his Theorem 3.2 |
| Outcome | Proved when a few small patterns are missing |
| Source | [Y. Bai, *Arc colorings and cycles in digraphs*, thesis, Université Paris-Sud, 2014](https://theses.hal.science/tel-01674173), Theorem 3.2 and Section 7.2; [A. A. Razborov, "On the Caccetta–Häggkvist conjecture with forbidden subgraphs", arXiv:1107.2247](https://arxiv.org/abs/1107.2247), Theorem 3.1 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 870 lines of Lean in 6 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A digraph is a set of points with one-way arcs. If many arcs leave every point, there must be a short round trip. Caccetta and Häggkvist conjectured in 1978 how short: with n points and more than (n − 1)/l arcs out of each, there is a directed cycle of length at most l. Even l = 3 is open.

One way in is to leave out some small patterns. A digraph *has an induced pattern* if some of its points carry exactly the arcs of the pattern and no others.

| Pattern | Arcs | |
|---|---|---|
| in-pendant | a → b → c, a → c, p → b | always excluded here |
| quasi-k-cycle | a path 1 → 2 → ... → k and the arc 1 → k | always excluded here, 4 ≤ k ≤ l + 1 |
| out-pendant | a → b → c, a → c, b → p | one of these three |
| in-fan | a → b → c, and a → d, b → d, c → d | is excluded, |
| squared path | a → b → c → d, a → c, b → d | whichever you like |

Razborov observed that in-pendant, out-pendant and quasi-4-cycle are missing in all the known digraphs that attain the bound for l = 3, and proved the conjecture for l = 3 when they are missing. So these are natural patterns to exclude, and not a way to avoid the hard examples.

**What the theorem contains.**

- *Out-pendant missing, l = 3:* Razborov's theorem. His proof uses flag algebras; the proof here is a direct count.
- *Out-pendant missing, l ≥ 4:* Bai's Theorem 3.2, without the double 3-path (a → b → d, a → c → d).
- *In-fan missing:* the case in which the in-neighbours of each vertex are pairwise joined, called in-tournaments (Lichiardopol 2013), because in-pendant, quasi-k-cycle and in-fan all contain two unjoined points with an arc to the same point.

**What is not proved.** The conjecture for all digraphs, and the theorem with only in-pendant and quasi-cycles excluded. One step of the proof fails in small examples that contain out-pendant, in-fan and squared path at once.
Bai has a second theorem, in which the patterns are excluded as subdigraphs, induced or not, and asks there too whether one can be removed (his F₄). That is not covered by the Lean statement and not claimed here.

## The statement as printed

Bai (2014), Conjecture 1.4 (Caccetta and Häggkvist):

> Every digraph on n vertices without cycles of lengths at most l contains a vertex with outdegree at most (n−1)/l.

and Section 7.2, after his Theorem 3.2:

> It is natural to ask if less forbidden subdigraphs suffice for Conjecture 1.4. In particular, it seems that the forbidden subdigraph double-3-path in Theorem 3.2 (resp. F4 in Theorem 3.4) could be removed.

His Theorem 3.2 is the conjecture for digraphs that contain none of in-pendant, out-pendant, quasi-k-cycle (4 ≤ k ≤ l + 1) and double 3-path as an induced subdigraph.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: for every finite nonempty type V, every digraph on V and every l ≥ 3, if there is no directed cycle of length 1, ..., l, no induced in-pendant, no induced quasi-k-cycle for 4 ≤ k ≤ l + 1, and one of out-pendant, in-fan and squared path is not induced, then l · outdegree(x) < |V| for some x.

Choices made in reading the source:

- The source speaks of oriented graphs, with no loops and no two opposite arcs. In Lean these are excluded as directed cycles of length 1 and 2.
- For whole numbers, outdegree(x) ≤ (n − 1)/l is the same as l · outdegree(x) < n.
- An induced pattern is an injective map from the points of the pattern that keeps arcs and non-arcs.

[`Checks.lean`](Checks.lean) proves three more facts. The extension of Razborov's theorem to every l follows from `Claim`. So does the theorem on in-tournaments. And the ring of l·r + 1 points with arcs from each point to the next r points satisfies every hypothesis and has all out-degrees at least (n − 1)/l, so the bound cannot be improved.

## Idea of the proof

Suppose every out-degree is at least n/l, and use induction on n.

**A chain of small closed sets.** Start at a point y₀ and put K₀ = {y₀}. Given K_p and a point y_p in it, let B_p be the set of out-neighbours of y_p outside K_p. Take K_{p+1} to be a smallest nonempty part of B_p that no arc leaves inside B_p.
By induction K_{p+1} contains a point y_{p+1} with few out-neighbours in K_{p+1}, at most (|K_{p+1}| − 1)/l. So B_{p+1} is large.

**Closing up.** K_{p+1} is smallest, so a nonempty part of it that is closed under arcs is all of it. Each excluded pattern turns into such a closed part. For example, if a point z outside sends an arc to s in K and s → t in K, then z → t as well, or else an in-pendant appears. In this way arcs to one point of K become arcs to every point of K.

**The sets are disjoint.** A common point of B_i and B_{i+m}, m < l, would give a path y_i → ... → y_{i+m} → t and the arc y_i → t with no other arcs: a quasi-cycle. In the same way K_{i+1} and B_{i+l} are disjoint; this is the only place where the third pattern is needed, and any of the three will do.

**The count.** Take i so that K_{i+1} is as large as possible. The disjoint sets K_{i+1}, B_{i+1}, ..., B_{i+l} have at least n + 1 points together, a contradiction.

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh short_cycles_forbidden_patterns --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=short_cycles_forbidden_patterns  result : Claim  (Claim as defined in conjectures/short_cycles_forbidden_patterns/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: c86e25a275735ef2   proof sha256: 1db37e2db75eeb1e   files:Statement Chain Count Bridge Checks Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output
says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by
reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves |
|---|---|
| [`Chain.lean`](Chain.lean) | the chain, closing up, and that the sets are disjoint |
| [`Count.lean`](Count.lean) | smallest closed sets exist, the count, and the induction on n |
| [`Bridge.lean`](Bridge.lean) | from directed cycles and induced patterns to the form used in the proof |
| [`Checks.lean`](Checks.lean) | two special cases, and the ring that attains the bound |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` |

## Is it new?

**Fairly sure.** Nobody was found with the theorem, or with an answer to Bai's question.

**What was searched**, on 24 December 2026, before the Lean proof and after it: arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo and Hexagon, by the names of the conjecture and of the patterns; the 36 papers that OpenAlex lists as citing Razborov's;
GitHub; the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md); and general web searches.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| l = 3 without in-pendant, out-pendant and quasi-4-cycle | A. A. Razborov, [J. Graph Theory 74 (2013), 236–248](https://doi.org/10.1002/jgt.21707) | 2012 |
| l ≥ 4 without in-pendant, out-pendant, quasi-k-cycles and double 3-path; the question | Y. Bai, [thesis](https://theses.hal.science/tel-01674173), Chapter 3 | 2014 |
| In-tournaments, every l, with out-degrees | N. Lichiardopol, [Australas. J. Combin. 57 (2013), 313–320](https://ajc.maths.uq.edu.au/pdf/57/ajc_v57_p313.pdf); again in P. Aboulker, G. Aubian and P. Charbit, [arXiv:2103.07886](https://arxiv.org/abs/2103.07886). For l = 3 P. Seymour (2006, unpublished), as reported by Razborov | 2013 |
| In-tournaments, every l, with in-degrees | M. Tewes and L. Volkmann, Australas. J. Combin. 18 (1998), 293–301 | 1998 |
| No three pairwise unjoined points | N. Lichiardopol, Discrete Math. 313 (2013), 1540–1542 | 2013 |

**Not searched, or not readable:** MathSciNet, which does not open from the machines used here. Bai's thesis lists a paper of his with H. Li, W. Yang and W. He, "A note on the Caccetta–Häggkvist conjecture with forbidden subgraphs", as submitted; no published version was found. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/chain_test.cpp`](code/chain_test.cpp): a test of the steps on random digraphs with up to 14 vertices (about 17 million, no failure where the theorem applies).
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
