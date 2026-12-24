# Books for K_{n,n}: about 0.586 n pages are enough

**Theorem.** For every ε > 0 and all large n, the complete bipartite graph K_{n,n} has a book embedding with at most (2 − √2 + ε)·n pages. Here 2 − √2 = 0.5857...

**The whole proof is checked in Lean.** Bernhart and Kainen asked for the number of pages of K_{n,n} in 1979 and showed that it is at least n/2. The best upper bound was
⌊2n/3⌋ + 1 (Enomoto, Nakamigawa and Ota, 1997). The exact number stays open. The vertex orders used here come from work of Csóka, Blázsik, Király and Lenger on another problem.
The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Books for K_{n,n}: about 0.586 n pages are enough", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/complete_bipartite_pages>.

| | |
|---|---|
| Kind | Partial result: a better upper bound, for large n |
| Outcome | Upper bound: at most (2 − √2 + ε)·n pages for every ε > 0 and all large n |
| Source | [F. Bernhart and P. C. Kainen, "The book thickness of a graph", J. Combin. Theory Ser. B 27 (1979), 320–331](https://doi.org/10.1016/0095-8956(79)90021-2); the gap is listed as open in [M. A. Bekos, M. Kaufmann, M. E. Pavlidi and X. Rieger, arXiv:2306.15395](https://arxiv.org/abs/2306.15395) (2023), section 6 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 990 lines of Lean in 8 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026). It says what the source asks about, for an upper bound and large n |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Put the vertices of a graph on the spine of a book and draw each edge on one page, as an arc from one end to the other. Edges on the same page must not cross. The smallest number of pages, over all orders of
the vertices on the spine, is the *page number* of the graph, also called book thickness or stack number.

For the complete graph on m vertices it is ⌈m/2⌉. For the complete bipartite graph K_{n,n}, where each of n white vertices is joined to each of n black ones, it is not known:

| Pages for K_{n,n} | Who |
|---|---|
| at least n/2 | Bernhart and Kainen 1979 |
| at most n − 1 | Bernhart and Kainen 1979 |
| at most about 0.75 n | Muder, Weaver and West 1988 |
| at most ⌊2n/3⌋ + 1 | Enomoto, Nakamigawa and Ota 1997 |
| at most (2 − √2 + ε)·n, about 0.586 n, for large n | here |

A computer search by Bekos and others found the bound of 1997 to be exact for n = 6, 9, 12 and 15. The theorem shows that this does not go on for ever.

**What is not proved.** The theorem says nothing about small n, and the n from which this proof gains is enormous. The true constant is somewhere between 1/2 and 0.586. Nothing is said about K_{m,n} with m ≠ n.

## The statement as printed

Bekos, Kaufmann, Pavlidi and Rieger (2023), section 6, open problem (v):

> Related to our research is also the problem of closing the gap between the lower bound of ⌈n/2⌉ and the upper bound of ⌊2n/3⌋ + 1 on the stack number of K_{n,n}.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: for every real ε > 0 there is n₀ such that for every n ≥ n₀ there is a natural number k ≤ (2 − √2 + ε)·n for which
`completeBipartiteGraph (Fin n) (Fin n)` has a book embedding with k pages.

Choices made in reading the source:

- The vertices stand on a line. Around a circle the same pairs of edges cross.
- A page is a number below k, given to each edge as an unordered pair.
- Two edges ab and cd cross when their ends alternate, a < c < b < d. Edges with a common end never cross.

[`Checks.lean`](Checks.lean) tests the definition: a 4-cycle fits on one page, and K_{2,3} does not.

## Idea of the proof

**Edges as arcs.** Put the 2n vertices on a circle and cut it at one place. Each edge can be read as one of the two arcs between its ends; always take the one on the same side of the cut. Of the arcs of two crossing edges,
one is ahead of the other at both ends. So it is enough to give the arcs numbers that grow by at least 1 whenever both ends move forward. The numbers, rounded down, are the pages.

**The order.** The circle is divided into s equal blocks. Each block has black and white runs of equal length, but the length is very different from block to block. Inside the runs, a small share λ of the vertices, evenly
spread, has the opposite colour ("dust"). The longer the runs of a block, the finer its dust. Csóka, Blázsik, Király and Lenger built orders of this kind in 2020 for the *necklace folding* problem, which comes from protein
folding and asks for large matchings without crossings.

**The numbers.** Take an edge between a vertex x in a block with short runs and a vertex y in a block with long runs. While y stays in one run, say a white one, x is black, unless y is dust, and then x is white. So count
the dust, the rest and the black vertices with three different weights. These can be chosen so that every step forward gains at least 1 and the number of pages is about 2θn, with θ = (1 − λ)/(3 − 2λ), as long as
θ ≥ λ. The best choice is λ = θ = 1 − √2/2, which gives 2 − √2. Everything else, such as steps from one run to another and edges inside one block, costs a share of the pages that goes to 0.

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh complete_bipartite_pages --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=complete_bipartite_pages  result : Claim  (Claim as defined in conjectures/complete_bipartite_pages/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 9215f098ad12ca3f   proof sha256: 44828ea807c8b4b2   files:Statement Checks Count LocalStep Blocks Global Word Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output
says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by
reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves | [`PROOF.md`](PROOF.md) |
|---|---|---|
| [`Count.lean`](Count.lean), [`Blocks.lean`](Blocks.lean) | counting along periodic patterns; the colours of one block | section 1 |
| [`LocalStep.lean`](LocalStep.lean) | the numbers for edges between two blocks grow by at least 1 | section 2 |
| [`Global.lean`](Global.lean) | from pairs of blocks to the whole graph: crossing edges get different pages, and the count | section 3 |
| [`Word.lean`](Word.lean) | the whole order, and the number of pages it gives | sections 1 to 3 |
| [`Proof.lean`](Proof.lean) | the choice of λ, s and the lengths, all n, and `theorem result : Claim` | section 4 |
| [`Checks.lean`](Checks.lean) | tests of the definition | |

## Is it new?

**Fairly sure.** No upper bound below 2n/3 for large n was found anywhere, and no claim of one.

**What was searched**, on 24 December 2026, before the proof, after it, and again just before this page was published:

- arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo and Hexagon, by the names of the object (page number, book thickness, stack number, book embedding, stack layout) together with complete bipartite graphs;
- S. Pupyrev's [survey page on linear layouts](https://spupyrev.github.io/linearlayouts.html) (updated 28 September 2026), which gives ⌈n/2⌉ and ⌊2n/3⌋ + 1 as the best bounds;
- GitHub (code, commits, issues, pull requests and repositories), the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md), and general web searches.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| ⌊2n/3⌋ + 1 pages are enough | H. Enomoto, T. Nakamigawa and K. Ota, [J. Combin. Theory Ser. B 71](https://doi.org/10.1006/jctb.1997.1773) | 1997 |
| About 3n/4 pages are enough; orders with equal runs need at least about 7n/9 | D. J. Muder, M. L. Weaver and D. B. West, [J. Graph Theory 12](https://doi.org/10.1002/jgt.3190120403) | 1988 |
| The vertex orders, and the constant 2 − √2 for the necklace folding problem | E. Csóka, Z. L. Blázsik, Z. Király and D. Lenger, [arXiv:2005.12603](https://arxiv.org/abs/2005.12603) | 2020 |

**Not searched, or not readable:** MathSciNet, which does not open from the machines used here, and the paper of 1997 itself; its bound is quoted from three later sources. If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/check_potential.py`](code/check_potential.py): a test of the page numbers on random crossing edges.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
