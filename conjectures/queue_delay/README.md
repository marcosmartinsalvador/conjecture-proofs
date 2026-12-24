# Queue-number against treewidth: at least 2 to the power of a cube root

**Checked in Lean. A partial result.** A queue layout puts the vertices of a graph on a
line and divides its edges among queues, so that no two edges of one queue are nested. How
many queues can a graph of treewidth k need? At most 2^k − 1 (Wiechert, 2017), and more
than any polynomial in k ([an earlier page here](../queue_quadratic/)). This page improves
that earlier lower bound: **for every D ≥ 1 there is a graph of treewidth at most 32·D³ that
needs at least 2^(D−2) queues**, where the earlier page had 256·D⁵. So the number of queues
grows at least like 2 to the power of a cube root of k, no longer a fifth root. Whether it
grows like c^k for some c > 1 stays open. The bound exceeds the published k + 1 for every k
from 296,352 on. The proof and its Lean formalisation were produced by OpenAI's GPT-6.3
Astra, then reviewed with Claude. The whole statement is checked in Lean, with no
hypotheses.

**Read:** [idea of the proof](#idea-of-the-proof) · [the proof in words](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [machine check](#machine-check) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "Queue-number against treewidth: a cube root in the exponent", conjecture-proofs, 21 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/queue_delay>.

| | |
|---|---|
| Kind | Partial result: a better lower bound on how fast the queue-number grows with the treewidth. The growth rate itself stays open |
| Outcome | Proved: for every D ≥ 1 there is a finite bipartite graph of treewidth at most 32·D³ with queue-number at least 2^(D−2) |
| Source | [V. Dujmović, P. Morin, D. R. Wood, "Layout of graphs with bounded tree-width", SIAM J. Comput. 34 (2005), 553–579](https://arxiv.org/abs/cs/0406024), Open Problem 4. The question as printed is answered (by Wiechert, and on [the earlier page](../queue_quadratic/)); this page is about what is left of it |
| Machine check | **The whole statement.** Lean 4.36.0 with Mathlib accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the bound above, for graphs given with a tree decomposition and for every queue layout. No hypotheses. See [machine check](#machine-check) |
| Review | By an AI session that did not write the proof (22 December 2026): the Lean statement compared with the problem and with the textbook definitions, the checker run again, the author's account read once, the search for earlier work |
| Earlier work (not from here) | The upper bound 2^k − 1 and the published lower bound k + 1 are Wiechert's (2017). The starting point of the author's earlier proof, which this one builds on, is related to notes of a public AI-assisted project, [`123dd114514/queue-number-treewidth`](https://github.com/123dd114514/queue-number-treewidth) (November 2026). See [is it new?](#is-it-new) |
| New? | Fairly sure. See [is it new?](#is-it-new) |
| Who did the work | The proof and the Lean files were written by OpenAI's GPT-6.3 Astra. The account in [`PROOF.md`](PROOF.md), the review, the files in [`checkers/`](checkers/) and this page were made with Claude (AI models of Anthropic) |

This is the fourth page here on the same quantity. The third,
[queue-number is not bounded by a polynomial in treewidth](../queue_quadratic/), answers the
question of 2005; the bound here is at least as large as the one there for every k, and
implies that answer again. For smaller k two other bounds are better:
[k + ⌈(k + 1)/16⌉ queues](../queue_treewidth/) for k from 32 to 1402, and
[about k²/log k queues](../queue_power/) from there up to k = 953,311. (The folder is called
`queue_delay` because the proof delays its samples; see
[the idea](#idea-of-the-proof).)

## Overview

Put the vertices of a graph on a line, in some order, and draw every edge as an arc above
the line. Two edges with four different ends are *nested* if one arc lies inside the
other. In a *queue layout* the edges are divided into queues so that no two edges of one
queue are nested, and the *queue-number* of a graph is the least number of queues over all
orders of its vertices.

The *treewidth* of a graph measures how far it is from a tree: trees have treewidth 1, and
a graph has treewidth at most k if it can be put together along a tree from pieces of at
most k + 1 vertices each.

Write Q(k) for the largest queue-number of a graph of treewidth at most k. What is known:

| Q(k) is | by |
|---|---|
| finite; is it bounded by a polynomial in k? | Dujmović, Morin and Wood, 2005 |
| at most 2^k − 1, and at least k + 1 | Wiechert, 2017 |
| at least 2^(⌊(k/256)^(1/5)⌋ − 2), so not bounded by a polynomial | [the earlier page](../queue_quadratic/), 19 December 2026 |
| **at least 2^(⌊(k/32)^(1/3)⌋ − 2), for every k ≥ 32** | **this page** |

The bound is a step function of k: it stays the same from k = 32·D³ up to the next step.

| D | from treewidth k = 32·D³ | queues needed, at least | the earlier page at the same k |
|---|---|---|---|
| 21 | 296,352 | 524,288 | 4 |
| 30 | 864,000 | 268,435,456 | 8 |
| 40 | 2,048,000 | 274,877,906,944 | 16 |
| 50 | 4,000,000 | about 2.8·10¹⁴ | 16 |
| 64 | 8,388,608 | about 4.6·10¹⁸ | 64 |

| The bound of this page is larger than | for every k from |
|---|---|
| the published k + 1, and the first page's k + ⌈(k + 1)/16⌉ | 296,352 |
| the second page's k²/(120⌈log₂ k⌉) | 953,312 |
| k² | 3,114,752 |
| k³ | 12,448,544 |

(The numbers are computed with exact arithmetic by
[`checkers/thresholds.py`](checkers/thresholds.py). For comparison, the earlier page's bound
exceeds k + 1 only from about k = 1.8·10¹⁰ on.)

**What is not proved.**

- How fast Q(k) grows. It lies between 2 to the power of a cube root of k and 2^k. Whether
  Q(k) ≥ c^k for some c > 1 is open.
- That the cube root is the best this method gives. The author has a note arguing that; it
  was not reviewed and is not published here.
- Anything for small k. The bound says nothing below k = 32, gives eight queues at
  k = 4,000, and does not exceed the published k + 1 for any k below 256,000.
- The exact queue-number of k-trees.

**Who did what.** GPT-6.3 Astra found the proof and wrote the ten Lean files on 21 December
2026. A Claude session that had written none of it then ran the Lean checker again, compared
the Lean statement with the problem and with the textbook definitions (and proved test
theorems in Lean about them), and searched for earlier work. The author also wrote an account
on paper. It relies on working notes that were not reviewed, so it is not published here;
[`PROOF.md`](PROOF.md) is a new, self-contained account of the Lean proof, written with
Claude from the Lean files. This page was written with Claude too.

## The statement as printed

V. Dujmović, P. Morin, D. R. Wood, "Layout of graphs with bounded tree-width", SIAM J.
Comput. 34 (2005), 553–579, [arXiv:cs/0406024](https://arxiv.org/abs/cs/0406024).
Section 8, "Open Problems", fourth item:

> Is the queue-number of a graph bounded by a polynomial (or even singly exponential)
> function of its tree-width?

V. Wiechert, "On the queue-number of graphs with bounded tree-width", Electron. J. Combin.
24(1) (2017), #P1.65, [arXiv:1608.06091](https://arxiv.org/abs/1608.06091), answered the part
in brackets with yes: 2^k − 1 queues are enough. [The earlier page](../queue_quadratic/)
answers the rest with no. What remains is the growth rate between the two, and this page
moves the lower end.

## What is proved

**Theorem.** For every integer D ≥ 1 there is a finite bipartite graph of treewidth at most
32·D³ whose queue-number is at least 2^(D−2).

`Claim` in [`Statement.lean`](Statement.lean) is this theorem:

```lean
def Bound : Prop :=
  ∀ D : ℕ, 1 ≤ D →
    ∃ (R C : Type) (_ : Finite R) (_ : Finite C) (E : R → C → Prop),
      Nonempty (Decomp E (32*D^3)) ∧
      ∀ q, Layout E q → 2^D ≤ 4*q

def Claim : Prop := Delay.Bound
```

How the file is read:

- *The graph.* Two finite sets, R ("rows") and C ("columns"), and a relation E between
  them. The vertices are the rows and the columns together, and the edges are the pairs
  in E. So the graph is finite, simple and bipartite.
- *Treewidth at most k* is `Nonempty (Decomp E k)`, and *a layout with q queues* is
  `Layout E q`. These two definitions are, character for character, those of
  [the earlier page](../queue_quadratic/#what-is-proved), which explains them: a rooted tree
  of bags of at most k + 1 vertices, every edge in a bag, the bags of every vertex
  connected; and different positions on a line for all vertices, a queue below q for every
  edge, no two edges of one queue nested.
- *The bound.* "Every `Layout E q` has 2^D ≤ 4·q" says that the queue-number is at least
  2^D/4. The factor 4 is there so that the statement needs no subtraction. The test file
  [`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt) proves from it
  the form used on this page: for every D ≥ 1 and every k ≥ 32·D³ there is such a graph of
  treewidth at most k in which every layout has at least 2^(D−2) queues.
- *Could the claim hold for a cheap reason?* No: the graph is finite and depends on D only,
  the decomposition is a real tree decomposition, the conclusion is about every vertex order
  and every division into queues, and nothing is assumed.
- *k-trees.* Every graph of treewidth at most k is contained in a k-tree, and adding edges
  cannot lower a queue-number, so the bound holds for k-trees as well.

## Idea of the proof

[`PROOF.md`](PROOF.md) has the proof in full, in about three pages; this is a summary.

**From queues to a game.** The graph comes from a very bushy tree. Every node of the tree
gives one *row* and one *column*, and a column is joined to a small set of rows, its *bag*:
its own row and some rows from further up. The bags have at most 32·D³ rows, and that bounds
the treewidth. Fix a queue layout with q queues. Walking down the tree, one can always step
to a child that lies well inside its siblings in the order of the layout. Along such a walk
the layout behaves like a player who keeps lists: when a new row arrives, the player may
write at most 2q new lists, each an old list with the new row added, and at any time some
list contains all rows still in the bag. A list with r rows uses r different colours, and
there are only 2q colours. So the task is to choose which rows to drop from the bag, so that
after 2^D arrivals every list that contains the rest of the bag has at least 2^D/2 rows.
Then 2q ≥ 2^D/2.

**Which rows to drop.** Keep the rows in *packets* of 8·D² entries. A new row starts a packet
of its own, consisting of copies of it. From time to time two packets of the same size class
are merged: a coin toss at each position decides which of the two entries stays. So a packet
stands for 1, 2, 4, 8, … arrivals, and at most 3·D packets are kept, which gives the bound
3·D · 8·D² < 32·D³ on the bag. For a fixed list, the share of the merged packet that the list
covers is close to the average of its shares of the two old packets. If it were always equal
to that average, a list covering all packets at the end would contain every row that ever
arrived, all 2^D of them. The errors made on the way must cost at most half of this.

**What is new: waiting.** The coin tosses must work against all lists that the player could
have, and there are many. In the earlier proof the losses on each of the D levels were
bounded one by one, and that costs long packets. Here the merge of two packets waits until
two more packets of the same size have arrived. The lists that matter for the merge are then
already written down, in the two younger packets, before the coins are tossed. Errors of
different levels can cancel, and one weight, a sum of exponentials that never grows at a
merge, controls all of them together. This makes packets of 8·D² entries enough, where the
earlier proof used 64·D⁴.

**The Lean proof has no probability in it.** It sums over all outcomes of the coin tosses
and picks one that is no worse than the average.

## Machine check

**The whole statement is checked in Lean, with no hypotheses.** The checker in
[`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on
22 December 2026
(`tools/check_lean.sh queue_delay --trusted-ref origin/main --require-sandbox`), printed:

```
ACCEPTED  slug=queue_delay  result : Claim  (Claim as defined in conjectures/queue_delay/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: ffd8ed905093f31c   proof sha256: 1456d56f73e72467   files:Statement Arena Intervals Bank Sampling Weights Packets Merge Count Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same verdict, with the same fingerprints, was printed in the repository where the work
was done: by the proof's author, and by the reviewing session with a replay of everything
from an empty environment. The Lean files here are copies of the files there, unchanged.
(`REVIEW.md` in the last line is the review file of that repository; what it found is
summarised here.) This output says that Lean's kernel accepts `result : Claim` with the
three standard axioms only, and `Claim` has no hypotheses: nothing is assumed beyond Lean
and Mathlib. The ten files have 1,052 lines. Whether `Claim` says what this page says is a
judgement made by reading [`Statement.lean`](Statement.lean); see
[what is proved](#what-is-proved), the next paragraph, and
[how results are checked](../../docs/verification.md).

**Check of the statement.** `Statement.lean` was written by GPT-6.3 Astra, with the proof. A
Claude session that wrote none of the Lean files compared it with the sources on
22 December 2026. Its two definitions are those of the earlier page, compared character by
character. Seven theorems about the statement are proved in Lean in
[`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt) (standard axioms
only; [`checkers/output/statement_checks.txt`](checkers/output/statement_checks.txt) says how
it was run): a `Decomp` is a tree of bags in which the bags of every vertex are connected; a
queue layout in the textbook wording is a `Layout`; a layout with q queues is one with any
larger number; the claim in the form quoted above; and the claim implies the earlier page's
bound. The Lean proofs were read in order to write [`PROOF.md`](PROOF.md), but they were not
reviewed line by line; the kernel checked them.

**Programs.** Outputs are saved in [`checkers/output/`](checkers/output/).

- [`checkers/thresholds.py`](checkers/thresholds.py): the tables above, with exact
  arithmetic, checked for D up to 4000.
- [`checkers/stack_game.py`](checkers/stack_game.py): small runs of the way rows are dropped
  (D up to 6), against a player who writes lists partly at random. It checks the inequality
  at the centre of the proof after every move, for every list. All runs pass.

These programs test the argument on small cases. They cannot test the theorem: the graphs
are far too large to build.

**Limits.**

- What is not machine-checked is only that the Lean statement says what this page says. That
  comparison was made by one AI session. No mathematician has read the statement, the proof
  or this page.
- The proof was written by one AI model and reviewed by a session of another.

## Is it new?

**Fairly sure.** No lower bound on Q(k) of this kind was found anywhere, apart from the
earlier page here.

**What was already there.**

- Q(k) ≤ 2^k − 1 and Q(k) ≥ k + 1: Wiechert (2017).
- The fifth-root bound and the answer to the polynomial question:
  [the earlier page](../queue_quadratic/), public since 19 December 2026, by the same author.
  The graph and the step from layouts to lists are developed from there.
- The author's notes for the earlier proof say that the use of ordered incidences and of
  repeated branches follows notes 04, 05, 25 and 27 of the public repository
  [`123dd114514/queue-number-treewidth`](https://github.com/123dd114514/queue-number-treewidth)
  (AI-assisted, not refereed, dated 13 November 2026). That credit holds here as well. The
  repository claims queue-number at least k + 2, which was not checked here, and nothing that
  grows faster than k.

**What was searched** (21 December 2026, 22:58 to 23:06 UTC), for any lower bound on the
queue-number in terms of treewidth, building on the full searches of 18 and 19 December for
the three earlier pages:

- arXiv: the papers with "queue-number" and treewidth (8, the newest of November 2026) and
  with "queue layout" (33): none has a lower bound in the treewidth. OpenAlex: 23 works with
  "queue-number" and treewidth since June 2026, by title and abstract. zbMATH: the entries of
  2025 and 2026. Nothing.
- GitHub, all public repositories: issues, pull requests and files with "queue-number" and
  treewidth: apart from this project, the repository above (unchanged since 27 November), and
  lists of open problems. `1337isnot1337/solved-conjectures`, both branches: nothing on
  queues.
- isitsolved.com, the Palomar registry, Hexagon, Zenodo, and two web searches: nothing.

**Not searched, or not readable:** Google Scholar and MathSciNet; theses and talks; anything
not yet public. More on what "new" means here is in
[the prior-art note](../../docs/prior-art.md). If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

| File | What it is |
|---|---|
| [`Statement.lean`](Statement.lean) | The two definitions (`Decomp`, `Layout`), the bound and `Claim` |
| [`Proof.lean`](Proof.lean) | The walk down the tree, and `theorem result : Claim` |
| [`Arena.lean`](Arena.lean), [`Intervals.lean`](Intervals.lean), [`Bank.lean`](Bank.lean) | The graph and its tree decomposition; from layouts to colours and intervals; the lists ("histories") |
| [`Sampling.lean`](Sampling.lean), [`Weights.lean`](Weights.lean), [`Packets.lean`](Packets.lean), [`Merge.lean`](Merge.lean), [`Count.lean`](Count.lean) | The coin tosses; the choice of a sample; the stack of packets and its accounts; the merge of two packets; the final count |
| [`PROOF.md`](PROOF.md) | The proof in words, written from the Lean files with Claude |
| [`checkers/`](checkers/) | The review's Lean theorems about the statement (kept as text because the checker reads only the Lean files of the folder itself), its two programs, and in [`output/`](checkers/output/) their saved output |
| `result.json` | The data behind this result's entry in the catalogue |

The Lean files are the author's, unchanged. The programs need Python 3.11 or later and its
standard library only.
