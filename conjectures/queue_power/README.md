# Queue-number against treewidth: graphs of treewidth k that need about k²/log k queues

**Checked in Lean. A partial result.** A queue layout puts the vertices of a graph on a
line and divides its edges among queues, so that no two edges of one queue are nested.
Dujmović, Morin and Wood asked in 2005 whether the number of queues a graph needs is
bounded by a polynomial in its treewidth. The known bounds are far apart: a graph of
treewidth k needs at most 2^k − 1 queues, and the best published lower bound is k + 1
(both due to Wiechert, 2017). This page proves a lower bound that grows faster than every
multiple of k: **for every k ≥ 56 there is a graph of treewidth at most k that needs at
least k²/(120⌈log₂ k⌉) queues, and for every k ≥ 2³² one that needs at least k^(3/2)
queues.** It does not answer the question: this bound would still allow a polynomial upper
bound. (That there is none is proved on [a third page](../queue_quadratic/), by a later proof.) The
bound is weak for small k and exceeds the published k + 1 only from k = 1321 on. The proof
and its Lean formalisation were produced by OpenAI's GPT-6.3 Astra, then reviewed with
Claude. The whole statement is checked in Lean, with no hypotheses.

**Read:** [idea of the proof](#idea-of-the-proof) · [written proof](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [machine check](#machine-check) · [is it new?](#is-it-new)

| | |
|---|---|
| Kind | Partial result on an open problem. The problem itself is answered on [a third page](../queue_quadratic/) |
| Outcome | Proved: for every k ≥ 56 there is a finite bipartite graph of treewidth at most k with queue-number at least k²/(120⌈log₂ k⌉), and for every k ≥ 2³² one with queue-number at least k^(3/2). This bound does not decide whether queue-number is bounded by a polynomial in treewidth; a separate result here answers that (no) |
| Source | [V. Dujmović, P. Morin, D. R. Wood, "Layout of graphs with bounded tree-width", SIAM J. Comput. 34 (2005), 553–579](https://arxiv.org/abs/cs/0406024), Open Problem 4. Restated as open problem 7 of Dujmović, Joret, Micek, Morin, Ueckerdt and Wood, "Planar graphs have bounded queue-number", J. ACM 67 (2020) |
| Machine check | **The whole statement.** Lean 4.36.0 with Mathlib accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the two bounds above, for graphs given with a tree decomposition and for every queue layout. No hypotheses. See [machine check](#machine-check) |
| Review | By an AI session that did not write the proof (19 December 2026): the Lean statement compared with the problem and with the textbook definitions, the checker run again, the written proof read once in full, the search for earlier work |
| Earlier work (not from here) | The lower bound k + 1 and the upper bound 2^k − 1 are Wiechert's (2017). The proof says its starting point is related to notes of a public AI-assisted project, [`123dd114514/queue-number-treewidth`](https://github.com/123dd114514/queue-number-treewidth) (November 2026), which claims the bound k + 2. See [is it new?](#is-it-new) |
| New? | Fairly sure. See [is it new?](#is-it-new) |
| Who did the work | The proof, the Lean files and the programs in [`programs/`](programs/) were written by OpenAI's GPT-6.3 Astra. The review, the files in [`checkers/`](checkers/) and this page were made with Claude (AI models of Anthropic) |

This is the second page here on the same open problem. The first,
[queue-number against treewidth: k + ⌈(k + 1)/16⌉ queues](../queue_treewidth/), proves a
bound that is only linear in k but at least as large as this one for every k up to 1402.
It is a proof on paper with three steps checked in Lean, by a different method. A third
page, [queue-number is not bounded by a polynomial in treewidth](../queue_quadratic/),
answers the problem by a later proof; its bound is larger than the one here only for k
above about 3.5·10¹¹. A fourth, [at least 2 to the power of a cube root](../queue_delay/),
improves that bound and is larger than the one here for every k from 953,312 on.

## Overview

Put the vertices of a graph on a line, in some order, and draw every edge as an arc above
the line. Two edges with four different ends are *nested* if one arc lies inside the
other. In a *queue layout* the edges are divided into queues so that no two edges of one
queue are nested, and the *queue-number* of a graph is the least number of queues over all
orders of its vertices. (The page on [queue-number and stack-number](../queue_by_stack/)
says more about these layouts.)

The *treewidth* of a graph measures how far it is from a tree: trees have treewidth 1, and
a graph has treewidth at most k if it can be put together along a tree from pieces of at
most k + 1 vertices each. Graphs of bounded treewidth are the standard example of graphs
that are simple in structure.

Graphs of bounded treewidth have bounded queue-number: Dujmović, Morin and Wood proved
this in 2005 and asked whether a polynomial bound holds. Write Q(k) for the largest
queue-number of a graph of treewidth at most k. In 2017 Wiechert proved

> k + 1 ≤ Q(k) ≤ 2^k − 1 for every k ≥ 2,

and wrote that "it seems unlikely that k+1 is the right answer for the maximal
queue-number of k-trees. A quadratic lower bound would already be an exciting
improvement." In the literature both bounds have stood since then. So nobody knew whether
Q(k) grows like k, like a power of k, or like 2^k.

**This page shows that Q(k) is not linear in k. It is at least nearly quadratic:**

> Q(k) ≥ k²/(120⌈log₂ k⌉) for every k ≥ 56, and Q(k) ≥ k^(3/2) for every k ≥ 2³².

| k | bound proved here | published bound, k + 1 | the first page's bound, k + ⌈(k + 1)/16⌉ |
|---|---|---|---|
| 56 | 5 | 57 | 60 |
| 1,000 | 834 | 1,001 | 1,063 |
| 1,320 | 1,320 | 1,321 | 1,403 |
| 1,321 | 1,323 | 1,322 | 1,404 |
| 1,403 | 1,492 | 1,404 | 1,491 |
| 4,096 | 11,651 | 4,097 | 4,353 |
| 1,000,000 | 416,666,667 | 1,000,001 | 1,062,501 |
| 2³² (about 4.3·10⁹) | about 4.8·10¹⁵ | about 4.3·10⁹ | about 4.6·10⁹ |

(The numbers are computed by [`checkers/thresholds.py`](checkers/thresholds.py).)

**What is not proved.**

- The question itself. This page only moves the lower bound, and a bound of order
  k²/log k would still allow a polynomial upper bound. That there is none is proved on
  [the third page](../queue_quadratic/).
- A quadratic bound. The bound here falls short of k² by the factor log k, and the graphs
  used cannot do better than that: their queue-number is at most about four times the
  bound proved (see [the end of the idea of the proof](#idea-of-the-proof)).
- Anything for small k. The inequality holds from k = 56 on, but it is below the
  published k + 1 up to k = 1320, and not above the first page's bound up to k = 1402
  (the two are equal at 1402). The
  graphs are also enormous: they have 2^(O(k log k)) vertices.

**Who did what.** The proof and its Lean formalisation were produced by OpenAI's GPT-6.3
Astra, then reviewed with Claude. In more detail: GPT-6.3 Astra found the proof and wrote
[`PROOF.md`](PROOF.md), the six Lean files and the programs in [`programs/`](programs/),
on 19 December 2026. A Claude session that had written none of it then ran the Lean
checker again, compared the Lean statement with the problem and with the textbook
definitions (and proved four small test theorems in Lean about them), read the written
proof once in full, wrote two programs of its own and searched for earlier work. It found
no hole. It added three paragraphs to `PROOF.md`, each marked as added in review. This
page was written with Claude.

## The statement as printed

V. Dujmović, P. Morin, D. R. Wood, "Layout of graphs with bounded tree-width", SIAM J.
Comput. 34 (2005), 553–579, [arXiv:cs/0406024](https://arxiv.org/abs/cs/0406024).
Section 8, "Open Problems", fourth item:

> Is the queue-number of a graph bounded by a polynomial (or even singly exponential)
> function of its tree-width?

The part in brackets was answered by V. Wiechert, "On the queue-number of graphs with
bounded tree-width", Electron. J. Combin. 24(1) (2017), #P1.65,
[arXiv:1608.06091](https://arxiv.org/abs/1608.06091): Theorem 1 there gives the upper
bound 2^k − 1, and Theorem 3 the lower bound,

> For each k ≥ 2, there is a k-tree with queue-number at least k + 1.

The polynomial question is restated as open problem 7 of V. Dujmović, G. Joret, P. Micek,
P. Morin, T. Ueckerdt, D. R. Wood, "Planar graphs have bounded queue-number", J. ACM 67
(2020), [arXiv:1904.04791](https://arxiv.org/abs/1904.04791):

> Is there a polynomial function f such that every graph with treewidth k has queue-number
> at most f(k)? The best lower and upper bounds on f(k) are k + 1 and 2^k − 1, both due to
> Wiechert [108].

It is also on S. Pupyrev's list of open problems on linear layouts
([spupyrev.github.io/layoutproblems.html](https://spupyrev.github.io/layoutproblems.html)),
as "Queue number of k-trees", with estimated difficulty "hard".

A full answer would be a polynomial upper bound on Q(k), or graphs showing that no
polynomial bound holds. This page gives neither. It improves the lower bound, so it is a
partial result. (Graphs of the second kind are on [the third page](../queue_quadratic/).)

## What is proved

**Theorem.** (a) For every integer k ≥ 56 there is a finite bipartite graph of treewidth
at most k whose queue-number is at least k²/(120⌈log₂ k⌉). (b) For every integer k ≥ 2³²
there is a finite bipartite graph of treewidth at most k whose queue-number is at least
k^(3/2).

`Claim` in [`Statement.lean`](Statement.lean) is this theorem:

```lean
def QueuePower.Bound : Prop :=
  ∀ k m : ℕ, 2 ≤ m → 20 ≤ k → 4*(2*m+2) ≤ k → k ≤ 2^m →
    ∃ (R C : Type) (_ : Finite R) (_ : Finite C) (E : R → C → Prop),
      Nonempty (QueuePower.Decomp E k) ∧
      ∀ q, QueuePower.Layout E q → k*k ≤ 120*m*q

def QueuePower.Power : Prop :=
  ∀ k : ℕ, 2^32 ≤ k →
    ∃ (R C : Type) (_ : Finite R) (_ : Finite C) (E : R → C → Prop),
      Nonempty (QueuePower.Decomp E k) ∧
      ∀ q, QueuePower.Layout E q → k^3 ≤ q^2

def Claim : Prop := QueuePower.Bound ∧ QueuePower.Power
```

How the file is read, and every choice made in reading the source:

- *The graph.* Two finite sets, R ("rows") and C ("columns"), and a relation E between
  them. The vertices are the rows and the columns together, and the edges are the pairs
  in E. So the graph is finite, simple and bipartite. A lower bound for some bipartite
  graphs is a lower bound for Q(k).
- *Treewidth at most k* is `Nonempty (Decomp E k)`: a rooted tree of bags (every node
  other than the root has a parent of smaller depth), each bag with at most k + 1
  vertices, every edge inside some bag, and for every vertex a home bag such that every
  other bag holding the vertex is not the root and has a parent that holds it too. This
  is a tree decomposition of width at most k in the usual sense: following parents from
  any bag that holds a vertex leads to its home bag through bags that all hold it, so the
  bags of a vertex form a subtree. That step is proved in Lean in
  [`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt).
- *A layout with q queues* is `Layout E q`: different positions on a line for all
  vertices, a queue below q for every edge, and no two edges of the same queue with one
  strictly inside the other (the smaller end of the first before the smaller end of the
  second, and the larger end of the second before the larger end of the first). That is
  the usual definition; the same file proves that a queue layout stated in the textbook
  way is a `Layout`. So "every `Layout E q` has k·k ≤ 120·m·q" says that the queue-number
  is at least k²/(120m).
- *The range of k.* `Bound` has two numbers, k and m, and four conditions: m ≥ 2, k ≥ 20,
  4(2m + 2) ≤ k and k ≤ 2^m. The best m is ⌈log₂ k⌉, and with it the conditions hold
  exactly when k ≥ 56. So `Bound` is part (a). For k below 56 no m satisfies them and
  `Bound` says nothing. `Power` is part (b), written as k³ ≤ q².
- *k-trees.* The graphs built have treewidth at most k; they are not k-trees. Every graph
  of treewidth at most k is contained in a k-tree, and adding edges cannot lower a
  queue-number, so the same bounds hold for k-trees, the form in which Wiechert and
  Pupyrev state the problem.
- *The constant.* 120 is not the best the proof gives: for large k the argument gives
  about k²/(32 log₂ k).
- Section 6 of [`PROOF.md`](PROOF.md), a way to get the same bound with fewer vertices,
  is a written remark and not part of `Claim`.

## Idea of the proof

The proof is in [`PROOF.md`](PROOF.md), five short sections and two remarks. In outline:

- **Two orders are enough (Section 1).** Call the two sides of a bipartite graph rows and
  columns, and order the rows and the columns separately. A *chain* is a list of edges
  whose rows go down while their columns go up. Take any order of all the vertices
  together, and a chain of w edges for the two orders it induces. Split the chain by
  which end of an edge comes first: each half consists of pairwise nested edges. So the
  graph needs at least w/2 queues. It is therefore enough to build graphs of treewidth at
  most k in which, **for every pair of orders**, there is a long chain.
- **Ranks.** Give every edge its *rank*: the length of the longest chain that ends at it.
  Two facts are all that is used. Along a row, ranks do not go down as the columns go up.
  And for two edges of the same rank, if the columns go up then the rows do not go down.
  The number of different ranks is the length of the longest chain.
- **The graphs (Section 2).** F_0 is a single column. To build F_h, take 2g rows K that
  everything shares, and a large number of *branches*. A branch has one row z of its own
  and, for every list of a rows of K, one copy of F_{h−1}, all of whose columns are joined
  to z and to the rows of the list. A copy sees only a rows of K, so a level costs a + 1
  in treewidth; and a can be as small as about 2 log₂ k. After d levels the treewidth is
  at most 2g + d(a + 1).
- **A branch where everything is squeezed (Section 3).** Fix two orders. Inside a branch,
  sort the columns into *layers* by the rank of their edge to z. For each kind of thing
  that can happen in a layer (a column with a given label, an edge of a given rank to a
  given row of K), discard the first and the last branch in which it happens. There are
  so many branches that one of them, B, is never discarded. In B every layer lies
  between an earlier and a later branch showing the same things, and the two facts about
  ranks then force: within a layer, each row of K it is joined to uses a rank that no
  other row uses there.
- **One level adds g ranks (Section 4).** A layer with at most g neighbours in K can
  contain the whole list of only g^a lists, and there are more lists than all layers can
  spoil in this way, since (2g)^a is larger. So some copy of F_{h−1} inside B has all its
  columns in layers with more than g neighbours in K. By induction, one layer inside that
  copy already shows (h − 1)g different ranks on its own edges; the same layer adds g
  more, towards K. What is counted is the number of different ranks seen in one layer,
  not a chain through one vertex. That is why a level can gain g, about k/4, while it
  costs only about 2 log₂ k in treewidth.
- **The numbers (Section 5).** After d levels there are dg different ranks, so a chain of
  dg edges and at least dg/2 queues. With g = ⌊k/4⌋ and d about k/(4 log₂ k) the
  treewidth stays at most k, and dg/2 is at least k²/(120⌈log₂ k⌉).

**Where the method stops.** For these graphs the bound is right up to a constant. Listing,
for every bag of the decomposition, everything on the way to it from the root gives a
decomposition along a path with at most d(2g + 1) + 1 vertices in a bag, and the
queue-number of a graph is at most its pathwidth (Wood, 2002). So F_d needs at most
d(2g + 1) queues, about four times the dg/2 proved. A bound of order k², the improvement
Wiechert named, would need other graphs. This remark is the review's; it is in
`PROOF.md`, marked as added, and it is not part of the Lean statement.

## Machine check

**The whole statement is checked in Lean, with no hypotheses.** The checker in
[`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on
19 December 2026
(`tools/check_lean.sh queue_power --trusted-ref origin/main --require-sandbox`), printed:

```
ACCEPTED  slug=queue_power  result : Claim  (Claim as defined in conjectures/queue_power/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: f1789add46f2cba8   proof sha256: 63918156375ad09e   files:Statement Model Bags Layout Induction Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same block, with the same fingerprints, was printed in the repository where the work
was done: by the proof's author, and twice by the reviewing session with a replay of
everything from an empty environment. The Lean files here are copies of the files there,
unchanged. (`REVIEW.md` in the last line is the review file of that repository; what it
found is summarised here.) This output says that Lean's kernel accepts `result : Claim`
with the three standard axioms only, and `Claim` has no hypotheses: nothing is assumed
beyond Lean and Mathlib. The construction, the tree decomposition, the step from a queue
layout to ranks, the induction and the arithmetic are all inside the checked proof. The
six files have 673 lines. Whether `Claim` says what the problem asks is a judgement made
by reading [`Statement.lean`](Statement.lean) against the sources; see
[what is proved](#what-is-proved), the check of the statement below, and
[how results are checked](../../docs/verification.md).

**Check of the statement.** `Statement.lean` was written by GPT-6.3 Astra, with the proof.
A Claude session that wrote none of the Lean files compared it with the sources on
19 December 2026. The file imports five Mathlib files on finite sets and finite types and
nothing of the proof; it declares no axiom and leaves nothing unproved. The two points
where its definitions are not word for word the textbook ones were settled in Lean, in
[`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt) (four theorems,
standard axioms only; [`checkers/output/statement_checks.txt`](checkers/output/statement_checks.txt)
says how it was run): a `Decomp` is a tree of bags in which
the bags of every vertex are connected, and a queue layout in the textbook wording is a
`Layout`. So the hypothesis on the graph is not weaker than "treewidth at most k", and the
conclusion is about all queue layouts. The Lean proofs themselves were not read in review;
the kernel checked them.

**The written proof.** [`PROOF.md`](PROOF.md) was read once in full by the reviewing
session, every step followed, and no hole was found. It was not reviewed line by line as
a proof on paper would be here, because the kernel checks the proof.

**Programs.** Outputs are saved in [`checkers/output/`](checkers/output/).

- The author's [`programs/check.py`](programs/check.py), run again: the bags and the
  counts of the construction at 36 small parameter choices, exact queue-numbers of five
  small graphs, and a trace of the induction on a two-level example with 36,864 columns.
  It passes.
- The review's [`checkers/limit_check.py`](checkers/limit_check.py): for 90 small
  parameter choices it rebuilds the graph with the author's generator and checks, with
  its own code, that the bags form a tree decomposition of the stated width, that the
  graph is bipartite, and the path decomposition behind
  [where the method stops](#idea-of-the-proof).
- The review's [`checkers/thresholds.py`](checkers/thresholds.py): for which k the four
  conditions of `Bound` can be met (exactly k ≥ 56), from which k the bound exceeds
  k + 1 (1321), k + 2 (1322) and the first page's bound (1403), and the table above.

These programs test the construction on small cases. They cannot test the theorem: it
says something new only from k = 1321 on, where the graphs are far too large to build.

**Limits.**

- What is not machine-checked is only that the Lean statement says what the problem asks.
  That comparison was made by one AI session. No mathematician has read the statement,
  the proof or this page.
- The proof was written by one AI model and reviewed by a session of another.

## Is it new?

**Fairly sure.** No lower bound on Q(k) that grows faster than a multiple of k was found
anywhere.

**What was already there.**

- The published bounds, k + 1 ≤ Q(k) ≤ 2^k − 1, are Wiechert's (2017). The table of the
  specialists (Pupyrev's page on linear layouts, dated September 2026) still gives k + 1
  as the best lower bound.
- A public repository, [`123dd114514/queue-number-treewidth`](https://github.com/123dd114514/queue-number-treewidth)
  (first public on 27 November 2026, unchanged since), claims queue-number at least k + 2
  for some graph of treewidth k, for every k ≥ 3. It describes itself as AI-assisted
  research; it is not refereed, and it was **not checked for this page**. Its notes claim
  nothing that grows faster than k, and one of them says that one of its approaches
  cannot give such a bound.
- The proof says that its use of ordered incidences and of repeated branches is related
  to notes 04, 05, 25 and 27 of that repository, all dated 13 November 2026. Note 04
  bounds the nested edges of a graph, in a fixed order, through the incidences between
  its vertices and its cliques, with the vertices and the cliques ordered separately;
  note 05 adds many new vertices on each clique and treats their order; notes 25 and 27
  describe how copies that look alike are ordered in layers (they are also credited on
  [the first page](../queue_treewidth/#is-it-new)). Those notes say of themselves that
  they make no claim of novelty over the literature. The step that gives the new bound,
  the count of ranks inside one interval of columns by induction over the levels, is not
  in those notes.
- The step from two separate orders to queue layouts, at the cost of a factor two, is
  standard for bipartite graphs (see Katheder, Kaufmann, Pupyrev and Ueckerdt,
  "Transforming stacks into queues: mixed and separated layouts of graphs", 2024). No
  bound in terms of treewidth was found there.

**Near this result, but different.**

- For *track layouts*, a quadratic lower bound in the treewidth is known: Pupyrev's table
  gives ½(k + 1)(k + 2) + 1 for the track-number of graphs of treewidth k, citing
  Dujmović, Morin and Wood (2005) and a thesis of L. Merker (2020). That does not give a
  bound for queues: few tracks force few queues, not the other way round.
- C. Zhang, "A Quadratic Lower Bound on the Queue Number of Two-Dimensional Posets",
  [arXiv:2612.19211](https://arxiv.org/abs/2612.19211) (11 December 2026), is about the
  queue number of a partial order, where only orders that extend the partial order are
  allowed and the bound is in terms of its width. It says nothing on the queue-number of
  a graph over all vertex orders. It was read in abstract only.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| Queue-number is bounded by a function of treewidth; the question of a polynomial bound | Dujmović, Morin and Wood, SIAM J. Comput. 34 | 2005 |
| Q(k) ≤ 2^k − 1; for each k ≥ 2 a k-tree with queue-number at least k + 1; "a quadratic lower bound would already be an exciting improvement" | Wiechert, Electron. J. Combin. 24(1) | 2017 |
| A vertex order needs exactly as many queues as its largest set of pairwise nested edges | Heath and Rosenberg, SIAM J. Comput. 21 | 1992 |
| Queue-number is at most pathwidth (used only for the remark on where the method stops) | Wood, in the proceedings of FSTTCS 2002; as listed in Pupyrev's table | 2002 |
| Ordered incidences between vertices and cliques; many copies of a vertex on a clique; copies that look alike are ordered in layers (notes 04, 05, 25 and 27) | `123dd114514/queue-number-treewidth`, AI-assisted, not refereed | 13 November 2026 |
| Claim: queue-number at least k + 2 at treewidth k, for every k ≥ 3. Not refereed, not checked here | the same repository | 27 November 2026 |

**What was searched.** On 19 December 2026 (14:35 to 14:45 UTC), the day this page was
prepared, for any lower bound on the queue-number of graphs of treewidth k that grows
faster than k (quadratic, k²/log k, k log log k, k^(1+ε)), and for the method. The
searches of 18 and 19 December for [the first page](../queue_treewidth/#is-it-new), for
any lower bound above k + 1, cover the same question.

- zbMATH Open (programming interface): the 24 records citing Wiechert's paper, and nine
  searches by title or by words on queue-number, queue layouts, linear layouts, treewidth, k-trees and
  bipartite graphs. Four further wordings returned an error from the service. OpenAlex:
  the 44 works citing Wiechert, the works citing Dujmović, Morin and Wood since June
  2026, and six word searches. arXiv: every paper with "queue number", "queue-number" or
  "queue layout" (the newest is the paper on posets above), those with treewidth as
  well, and the newest combinatorics papers with "treewidth" in the title, up to
  16 December 2026. None has a lower bound in treewidth beyond k + 1.
- Pupyrev's two pages on linear layouts (dated July and September 2026): unchanged since
  the day before; treewidth k still has queue number between k + 1 and 2^k − 1.
- GitHub, by repository searches in seven wordings: the only project on this question is
  the repository above, whose notes were searched again for a quadratic or superlinear
  bound. `1337isnot1337/solved-conjectures` (both branches, issues and pull requests):
  nothing on queue-number against treewidth. Five web searches: nothing beyond the papers
  above.

**Reasons for doubt.** The argument is short and the problem is known, so a version of it
could sit somewhere that is not indexed. At least one other AI-assisted project works on
exactly this quantity; it, or others, may have more than they have posted. Against that,
the specialists' own table still has k + 1, and Wiechert's paper names a quadratic lower
bound as a goal.

**Not searched, or not readable:** V. Dujmović's survey chapter "Graph product structure
theory with applications" (2026; it cites Wiechert's paper, and no open copy was found);
Bickle's survey of k-trees (2024; the file could not be opened); Google Scholar and
MathSciNet; theses and talks; anything not yet public. GitHub's code search does not
index the repository above, so a similar project could be missed in the same way. More on
what "new" means here is in [the prior-art note](../../docs/prior-art.md). If you know of
earlier work, please [open an issue](../../README.md#corrections).

## Files

| File | What it is |
|---|---|
| [`Statement.lean`](Statement.lean) | The two definitions (`Decomp`, `Layout`), the two bounds and `Claim` |
| [`Proof.lean`](Proof.lean) | The choice of the numbers and `theorem result : Claim` |
| [`Model.lean`](Model.lean), [`Bags.lean`](Bags.lean), [`Layout.lean`](Layout.lean), [`Induction.lean`](Induction.lean) | The graphs and the two counting lemmas; the tree decomposition; from a queue layout to ranks; Sections 3 and 4 of the proof |
| [`PROOF.md`](PROOF.md) | The written proof: GPT-6.3 Astra's text, with the paragraphs added in review marked as such and the list of changes at its end |
| [`programs/family.py`](programs/family.py), [`programs/check.py`](programs/check.py) | The author's programs: the graphs at chosen sizes, with their bags, and the small tests |
| [`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt) | The review's four Lean theorems about the two definitions of `Statement.lean`. Not part of the proof; kept as text because the checker reads only the Lean files of the folder itself |
| [`checkers/limit_check.py`](checkers/limit_check.py), [`checkers/thresholds.py`](checkers/thresholds.py) | The review's programs |
| [`checkers/output/`](checkers/output/) | Saved output of the programs and of the Lean test file, as run on 19 December 2026 |
| `result.json` | The data behind this result's row on the front page |

The Lean files and `programs/family.py` are the author's, unchanged; in `programs/check.py`
one path was changed (it uses a program of [the first page](../queue_treewidth/)). The
programs need Python 3.11 or later and its standard library only.
