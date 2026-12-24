# On-line chain partitioning needs only polynomially many chains (Kierstead's question of 1981)

**Theorem.** For every w there is an on-line algorithm that partitions every finite partial
order of width at most w, shown one point at a time in any order, into at most 17340·w²⁴
chains. So val(w), the number of chains that an on-line algorithm needs for width w, is
bounded by a polynomial in w.

**The whole proof is checked in Lean.** Kierstead asked in 1981 whether such a polynomial
exists. The best upper bound found in the literature was w^{O(log log w)} (Bosek and
Krawczyk, 2021). The right power of w stays open: the known lower bound is of order w². The
proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 23 December 2026: [doi:10.5281/zenodo.25568236](https://doi.org/10.5281/zenodo.25568236). This page is the current version.

**How to cite.** Marcos Martín Salvador, "On-line chain partitioning is polynomial", conjecture-proofs, 22 December 2026, [doi:10.5281/zenodo.25568236](https://doi.org/10.5281/zenodo.25568236).

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Answered: yes. For every w one on-line algorithm partitions every finite order of width at most w into at most 17340·w²⁴ chains |
| Source | [H. A. Kierstead, "An effective version of Dilworth's theorem", Trans. Amer. Math. Soc. 268 (1981), 63–77](https://doi.org/10.1090/S0002-9947-1981-0628446-X), as stated by [B. Bosek and T. Krawczyk, arXiv:1810.00270](https://arxiv.org/abs/1810.00270), European J. Combin. 91 (2021) |
| Machine check | **The whole proof.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem with "there are C and d" in place of 17340 and 24; about 3,100 lines of Lean in 17 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (22 December 2026). It says what the source asks |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Dilworth's theorem says that a finite partial order in which no more than w elements are
pairwise incomparable (an order of *width* w) can be partitioned into w chains. That is for
an order that is known from the start.

In the on-line version the elements arrive one at a time. When an element arrives, the
algorithm sees how it compares with those that came before, and has to put it at once, and for
good, into one of its chains. Now w chains are not enough. Kierstead proved in 1981 that
some number of chains depending only on w is always enough, namely (5^w − 1)/4, and asked
whether a polynomial in w is. The upper bound came down in steps, to w^{O(log w)} (Bosek and
Krawczyk, 2010 and 2015) and to w^{O(log log w)} (the same authors, 2021), which is still more
than any polynomial. From below, every algorithm needs at least (2 − o(1))·w(w + 1)/2 chains
(Bosek, Felsner, Kloch, Krawczyk, Matecki and Micek, 2012).

**This page shows that the answer is yes.** The power 24 is what a simple version of the proof
gives; no attempt was made to lower it.

## The statement as printed

The question is from H. A. Kierstead's paper of 1981, whose text could not be opened from the machines used here
(the publisher refuses automated access). It is quoted from B. Bosek and T. Krawczyk, "On-line partitioning of width w
posets into w^{O(log log w)} chains", European J. Combin. 91 (2021) 103202, arXiv:1810.00270v3, section 1; their [17] is Kierstead's paper.
The definitions:

> An *on-line chain partitioning algorithm* is a deterministic algorithm that receives a poset (P, ≤) in the order of its
> elements x₁, …, xₙ and constructs a chain partition of (P, ≤) such that a chain to which xᵢ is assigned depends solely on
> the poset (P, ≤) restricted to {x₁, …, xᵢ} and on the chains to which x₁, …, xᵢ₋₁ were assigned.

> Let val(w) be the smallest k for which there is an on-line algorithm that partitions posets of width w into at most k
> chains.

The question:

> In 1981 Kierstead [17] asked whether val(w) is bounded by a polynomial in w. This question still remains open and is
> considered to be central in this research area.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there are natural numbers C and d such that for every w there is an on-line algorithm A such
> that, for every n and every partial order P on the points 0, ..., n − 1 in which every
> antichain has at most w elements, the colours that A gives to the points are less than
> C·w^d, and any two points with the same colour are comparable in P.

The proof gives C = 17340 and d = 24.

The file defines two things. An *algorithm* is a function that takes a number n and a relation
on the points 0, ..., n and returns a natural number, the colour of point n. The *colour* of
point i in an order P is what the algorithm returns for i and the restriction of P to the points
0, ..., i. So the algorithm sees nothing of later points, and a colour never changes.

Reading choices:

- **The order of arrival.** The points arrive as 0, 1, 2, ... and P is any partial order on
  them. As P runs over all partial orders on 0, ..., n − 1, this covers every finite order shown in every
  possible way.
- **Width at most w.** The source speaks of orders of width w. The claim covers width at most w, which is more.
- **The algorithm may depend on w**, as in the definition of val(w). The constants C and d
  do not.
- **No memory.** The function sees the order on the points so far and not its own earlier answers.
  Nothing is lost: it can work them out again, since it is deterministic.
- **Algorithm.** In Lean, as in the definition above, an algorithm is any rule whose answer depends only on what has been shown.
  Kierstead's paper is about rules that a computer can carry out. The rule of the proof is one of these, since every step is a
  search among finitely many possibilities; this is said in [`PROOF.md`](PROOF.md), section 6, and is not part of the Lean statement.
- **Infinite orders.** If the points of an infinite order arrive one after another, the same
  algorithm colours it, since each colour depends only on a finite part. This remark is not in the Lean statement.

[`Checks.lean`](Checks.lean) proves two small facts that would fail if the definitions were
wrong: a colour depends only on the points shown so far, and no on-line algorithm manages
with two colours for width two, although two chains are enough for every such order known in advance.

## Idea of the proof

**The game on bipartite graphs.** Bosek and Krawczyk reduced the problem to a game. The algorithm keeps a list of
maximum antichains, one above the other, and each new point leads to a new antichain M between two
neighbours L and T of the list. Between L and T there is a bipartite graph, the pairs l ≤ t that
lie on a perfect matching, and each pair (l, t) owns some colours. When M comes in, every
colour of (l, t) has to be moved to an m with l ≤ m ≤ t or be given up for this place, and the game goes on
between L and M, and between M and T, for ever. The question becomes how many colours each
pair needs at the start so that no pair ever runs out.

**What to keep.** Let c(e) be the number of colours of the pair e. The quantity to watch is

```math
\max_D\ \sum_e \frac{D(e)}{c(e)},
```

over all doubly stochastic matrices D that live on the graph; equivalently, the largest sum of 1/c(e) over a perfect
matching. **If colours could be divided, it would never have to go up.** By a minimax theorem it is enough to
beat a known pair of matrices P (between L and M) and Q (between M and T), and against those one can write down the answer:

```math
x(l,m,t)=c(l,t)\,\frac{P(l,m)\,Q(m,t)}{(PQ)(l,t)} .
```

One use of the Cauchy–Schwarz inequality shows that it works. So n³ divisible colours are enough for antichains of size n.

**Whole colours.** Rounding costs a little each time, and the game does not end. But a graph can never get more
edges, and when it loses some, which happens at most n² times in a row, there is a large reserve to pay with. When a side
keeps all its edges, it is a copy of the graph before, and then either the colours can be handed on as an exact copy,
at no cost, or the sum of the squares of the c(e) goes down by a fixed amount, which also happens only a bounded number of times. The last case is
that both sides keep all their edges. Then the graph is a union of complete blocks, and after two roundings the
numbers are constant on blocks and divisible by the block sizes, so that nothing is lost any more.

The full argument, including the passage from orders to the game, is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this
repository on 22 December 2026 (`tools/check_lean.sh online_chains --trusted-ref main --require-sandbox`, about two
minutes), printed:

```
ACCEPTED  slug=online_chains  result : Claim  (Claim as defined in conjectures/online_chains/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: e72fc96325b4fbc5   proof sha256: 377facd220c4036e   files:Statement Basic Minimax Real Divisible Lossless Spread Game Potential Flow Moves Blocks Local OnlineOrder Online Checks Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review
file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

How the Lean proof follows [`PROOF.md`](PROOF.md):

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Basic.lean`](Basic.lean) | cores, doubly stochastic matrices, the value of a state | section 1 |
| [`Minimax.lean`](Minimax.lean), [`Real.lean`](Real.lean), [`Divisible.lean`](Divisible.lean) | Sion's theorem in the form used; Lemma 1 | section 2 |
| [`Lossless.lean`](Lossless.lean), [`Spread.lean`](Spread.lean) | fact (3) and Lemma 2 | section 3 |
| [`Potential.lean`](Potential.lean), [`Flow.lean`](Flow.lean), [`Moves.lean`](Moves.lean), [`Blocks.lean`](Blocks.lean) | the potential; the rounding with Hall's theorem; Cases 1 to 3; Case 4 | section 4 |
| [`Game.lean`](Game.lean), [`Local.lean`](Local.lean) | what it means to win the local game; the constants | section 4 |
| [`OnlineOrder.lean`](OnlineOrder.lean), [`Online.lean`](Online.lean) | one level of the algorithm; the whole algorithm | section 5 |
| [`Checks.lean`](Checks.lean) | two small tests of the definitions | |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | section 5 |

## Is it new?

**Fairly sure.** No polynomial upper bound for val(w), no proof that there is none, and no claim of either was found
anywhere.

**What was searched**, in the night of 21 December 2026 and again on 22 December 2026, the day this page was prepared:

- the works that cite Kierstead's paper, the papers of Bosek, Krawczyk and others on this problem, Bosek's thesis and the survey of
  2012 (OpenAlex and Semantic Scholar); arXiv, zbMATH Open, Crossref and Zenodo, by topic and by author; also in the
  language of graphs, as on-line colouring of incomparability graphs;
- Google Scholar, on 22 December 2026;
- GitHub (code, commits, issues, pull requests and repositories), the public collections and registries of machine-found proofs listed in
  [the prior-art note](../../docs/prior-art.md), and the Lean statements of `google-deepmind/formal-conjectures`, which do not have
  this question;
- MathOverflow, two other question sites, the problem lists of the Order & Geometry workshops of 2016 and 2018, W. T. Trotter's page
  [Current Research Problems](https://trotter.math.gatech.edu/rprob.html), and general web searches.

**Who calls it open.** Bosek and Krawczyk in 2021, in the words quoted above. Trotter's page, updated on 23 January 2024, says "the real goal is to settle
whether f(n) is polynomial", where f(n) is val(n). No later statement was found either way.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The question; val(w) ≤ (5^w − 1)/4 | Kierstead, Trans. Amer. Math. Soc. 268 | 1981 |
| val(w) ≤ w^{O(log w)} | Bosek and Krawczyk, FOCS 2010 and Combinatorica 35 (2015); a shorter proof with Kierstead, Matecki and Smith, [arXiv:1410.3247](https://arxiv.org/abs/1410.3247) | 2010 to 2018 |
| **The reduction from orders to a game on bipartite graphs**, which the proof here uses (section 5 of [`PROOF.md`](PROOF.md)) | Bosek and Krawczyk; Bosek's thesis, [arXiv:1804.01567](https://arxiv.org/abs/1804.01567), chapter 2 | 2010 to 2018 |
| val(w) ≤ w^{O(log log w)} | Bosek and Krawczyk, [arXiv:1810.00270](https://arxiv.org/abs/1810.00270) | 2021 |
| val(w) ≥ (2 − o(1))·w(w + 1)/2 | Bosek, Felsner, Kloch, Krawczyk, Matecki and Micek, Order 29 | 2012 |

What was not found before is the way to win that game with polynomially many colours: the sum over perfect matchings, the
minimax step and the rounding (sections 1 to 4 of [`PROOF.md`](PROOF.md)).

**Not searched, or not readable:** Kierstead's paper of 1981 itself, which is known here only through the later papers; MathSciNet; the
home pages of several specialists, which did not answer; C. Curbelo's thesis of 2022 on lower bounds, beyond its abstract. If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`result.json`](result.json): the data for the front page.
