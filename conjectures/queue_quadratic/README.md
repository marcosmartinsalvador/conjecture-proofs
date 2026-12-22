# Queue-number is not bounded by a polynomial in treewidth

**Checked in Lean. A full answer, and the answer is no.** A queue layout puts the vertices
of a graph on a line and divides its edges among queues, so that no two edges of one queue
are nested. Dujmović, Morin and Wood asked in 2005 whether the number of queues a graph
needs is bounded by a polynomial in its treewidth. The known bounds were far apart: a
graph of treewidth k needs at most 2^k − 1 queues, and the best published lower bound is
k + 1 (both due to Wiechert, 2017). This page proves that no polynomial bound holds:
**for every D ≥ 1 there is a graph of treewidth at most 256·D⁵ that needs at least
2^(D−2) queues, so for every C and d there are graphs of treewidth k that need more than
C·k^d queues, for every large enough k.** How fast the number of queues really grows,
between 2 to the power of a fifth root of k and 2^k, stays open (since 22 December 2026
[a fourth page](../queue_delay/) has a cube root in place of the fifth). The bound is weak for
small k: it exceeds the published k + 1 for no k below about 1.5·10¹⁰, and for every k
from about 1.8·10¹⁰ on. The proof and its Lean
formalisation were produced by OpenAI's GPT-6.3 Astra, then reviewed with Claude. The
whole statement is checked in Lean, with no hypotheses.

**Read:** [idea of the proof](#idea-of-the-proof) · [written proof](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [machine check](#machine-check) · [is it new?](#is-it-new)

| | |
|---|---|
| Kind | Full answer to an open problem: the answer is no |
| Outcome | Proved: for every D ≥ 1 there is a finite bipartite graph of treewidth at most 256·D⁵ with queue-number at least 2^(D−2). So queue-number is not bounded by any polynomial in treewidth |
| Source | [V. Dujmović, P. Morin, D. R. Wood, "Layout of graphs with bounded tree-width", SIAM J. Comput. 34 (2005), 553–579](https://arxiv.org/abs/cs/0406024), Open Problem 4. Restated as open problem 7 of Dujmović, Joret, Micek, Morin, Ueckerdt and Wood, "Planar graphs have bounded queue-number", J. ACM 67 (2020) |
| Machine check | **The whole statement.** Lean 4.36.0 with Mathlib accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the bound above together with the statement that every bound C·k^d fails for all large k, for graphs given with a tree decomposition and for every queue layout. No hypotheses. See [machine check](#machine-check) |
| Review | By an AI session that did not write the proof (19 December 2026): the Lean statement compared with the problem and with the textbook definitions, the checker run again, the written proof read once in full, the search for earlier work |
| Earlier work (not from here) | The lower bound k + 1 and the upper bound 2^k − 1 are Wiechert's (2017). The author's notes say the starting point is related to notes of a public AI-assisted project, [`123dd114514/queue-number-treewidth`](https://github.com/123dd114514/queue-number-treewidth) (November 2026), which claims the bound k + 2. See [is it new?](#is-it-new) |
| New? | Fairly sure. See [is it new?](#is-it-new) |
| Who did the work | The proof, the Lean files and the program in [`programs/`](programs/) were written by OpenAI's GPT-6.3 Astra. The review, the files in [`checkers/`](checkers/) and this page were made with Claude (AI models of Anthropic) |

This is the third page here on the same open problem, and the one that answers it. The
two earlier pages prove weaker bounds that are larger for the values of k one can write
down: [k + ⌈(k + 1)/16⌉ queues](../queue_treewidth/) is the best of the three for k from
32 to 1401, and [about k²/log k queues](../queue_power/) for k from 1403 to about
3.5·10¹¹. Beyond that the bound of this page is the largest of the three. A fourth page,
[at least 2 to the power of a cube root](../queue_delay/), improves the bound here for every k
(32·D³ in place of 256·D⁵), and passes the published k + 1 from k = 296,352 on. (The folder is called
`queue_quadratic` because the work began with a weaker aim, a quadratic bound.)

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

> k + 1 ≤ Q(k) ≤ 2^k − 1 for every k ≥ 2.

In the literature both bounds have stood since then. So nobody knew whether Q(k) grows
like k, like a power of k, or like 2^k.

**This page shows that Q(k) grows faster than every power of k:**

> Q(256·D⁵) ≥ 2^(D−2) for every D ≥ 1, that is, Q(k) ≥ 2^(⌊(k/256)^(1/5)⌋ − 2) for every k ≥ 256.

The bound is a step function of k: it stays the same from k = 256·D⁵ up to the next
fifth power.

| D | from treewidth k = 256·D⁵ | queues needed, at least |
|---|---|---|
| 1 | 256 | 1 |
| 5 | 800,000 | 8 |
| 10 | 25,600,000 | 256 |
| 20 | 819,200,000 | 262,144 |
| 36 | 15,479,341,056 | 17,179,869,184 |
| 67 | 345,632,027,392 | about 3.7·10¹⁹ |
| 82 | 949,093,998,592 | about 1.2·10²⁴ |
| 132 | 10,259,108,462,592 | about 1.4·10³⁹ |

| The bound of this page is larger than | for every k from |
|---|---|
| the published k + 1, and the first page's k + ⌈(k + 1)/16⌉ | 17,752,052,992 (about 1.8·10¹⁰) |
| the second page's k²/(120⌈log₂ k⌉) | 345,632,027,392 (about 3.5·10¹¹) |
| k² | 949,093,998,592 (about 9.5·10¹¹) |
| k³ | 10,259,108,462,592 (about 1.0·10¹³) |

(The numbers are computed with exact arithmetic by
[`checkers/thresholds.py`](checkers/thresholds.py).)

**What is not proved.**

- How fast Q(k) grows. It lies between 2^(⌊(k/256)^(1/5)⌋ − 2) (or the larger bound of
  [the fourth page](../queue_delay/)) and 2^k − 1. Whether it is
  of the form c^k for some c > 1 is open. The graphs used here cannot decide that: the
  graph of the Lean proof has queue-number at most 3·2^D, twelve times the bound proved
  (see [where the method stops](#idea-of-the-proof)).
- Anything for small k. The bound says nothing below k = 256, gives eight queues at
  k = 800,000, and does not exceed the published k + 1 for any k below 15,479,341,056
  (about 1.5·10¹⁰). The graphs are far too large to build.
- The exact queue-number of k-trees, which is the form of the problem on Pupyrev's list.

**Who did what.** The proof and its Lean formalisation were produced by OpenAI's GPT-6.3
Astra, then reviewed with Claude. In more detail: GPT-6.3 Astra found the proof and wrote
[`PROOF.md`](PROOF.md), the eight Lean files and the program in [`programs/`](programs/),
on 19 December 2026. A Claude session that had written none of it then ran the Lean
checker again, compared the Lean statement with the problem and with the textbook
definitions (and proved seven small test theorems in Lean about them), read the written
proof once in full, wrote a program of its own and searched for earlier work. It found no
hole. It added four paragraphs to `PROOF.md`, each marked as added in review. This page
was written with Claude.

## The statement as printed

V. Dujmović, P. Morin, D. R. Wood, "Layout of graphs with bounded tree-width", SIAM J.
Comput. 34 (2005), 553–579, [arXiv:cs/0406024](https://arxiv.org/abs/cs/0406024).
Section 8, "Open Problems", fourth item:

> Is the queue-number of a graph bounded by a polynomial (or even singly exponential)
> function of its tree-width?

The part in brackets was answered, with yes, by V. Wiechert, "On the queue-number of
graphs with bounded tree-width", Electron. J. Combin. 24(1) (2017), #P1.65,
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

A full answer is a polynomial upper bound on Q(k), or graphs showing that no polynomial
bound holds. This page gives the second: there is no such polynomial f. With Wiechert's
upper bound, both halves of the question as printed in 2005 are now answered: not
polynomial, and at most singly exponential.

## What is proved

**Theorem.** (a) For every integer D ≥ 1 there is a finite bipartite graph of treewidth
at most 256·D⁵ whose queue-number is at least 2^(D−2). (b) For all integers C and d there
is a K such that for every k ≥ K there is a finite bipartite graph of treewidth at most k
whose queue-number is larger than C·k^d.

`Claim` in [`Statement.lean`](Statement.lean) is this theorem:

```lean
def Packets.Bound : Prop :=
  ∀ D : ℕ, 1 ≤ D →
    ∃ (R C : Type) (_ : Finite R) (_ : Finite C) (E : R → C → Prop),
      Nonempty (Packets.Decomp E (256*D^5)) ∧
      ∀ q, Packets.Layout E q → 2^D ≤ 4*q

def Packets.BeyondPowers : Prop :=
  ∀ C d : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ (R S : Type) (_ : Finite R) (_ : Finite S) (E : R → S → Prop),
      Nonempty (Packets.Decomp E k) ∧ ∀ q, Packets.Layout E q → C*k^d < q

def Claim : Prop := Packets.Bound ∧ Packets.BeyondPowers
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
  strictly inside the other. That is the usual definition; the same file proves that a
  queue layout stated in the textbook way is a `Layout`, and that a layout with q queues
  is also one with any larger number. These two definitions are, character for
  character, those of [the second page](../queue_power/).
- *Part (a)* is `Bound`: "every `Layout E q` has 2^D ≤ 4·q" says that the queue-number is
  at least 2^D/4. (The factor 4 is there so that the statement needs no subtraction; the
  test file proves the form 2^(D−2) ≤ q from it.)
- *Part (b)* is `BeyondPowers`, and it is the answer to the question. If some polynomial
  f bounded the queue-number, take d its degree and C larger than the sum of the absolute
  values of its coefficients; then f(k) ≤ C·k^d for every k ≥ 1, and part (b) gives a
  graph of treewidth at most k with more queues than that. The test file proves in Lean
  that `BeyondPowers` contradicts "every graph of treewidth at most k has a layout with
  C·k^d queues", for every C and d. Part (b) follows from part (a) inside the Lean proof.
- *Could the claim hold for a cheap reason?* No: the hypothesis is a real tree
  decomposition, the conclusion is about every vertex order and every division into
  queues, the graphs are finite, and nothing is assumed. A layout with zero queues exists
  only for a graph with no edges, and the bound 2^D ≤ 4q forces q ≥ 1.
- *k-trees.* The graphs built have treewidth at most k; they are not k-trees. Every graph
  of treewidth at most k is contained in a k-tree, and adding edges cannot lower a
  queue-number, so the same holds for k-trees, the form in which Wiechert and Pupyrev
  state the problem.
- *The constants.* 256 and the fifth power are what this argument needs; nothing says
  they are best.

## Idea of the proof

[`PROOF.md`](PROOF.md) has the proof in full; this is a summary.

**From queues to colours.** The graph is bipartite, with rows and columns. Fix a queue
layout and colour every edge by its queue and by which of its two ends comes first. With
q queues that is at most 2q colours. For two edges of one colour, if the column of the
first comes before the column of the second, then the row of the first does not come
after the row of the second; otherwise the two edges would be nested. So it is enough to
build a graph in which every colouring with this property, for any order of the rows and
any order of the columns, uses at least 2^(D−1) colours.

**The graph.** Take a full binary tree with 2^D leaves and work through it, left child,
right child, then parent, keeping a stack of *packets*. A packet is a list of rows of
fixed length N = 64·D⁴. At each node of the binary tree the graph branches very many
times. Every branch gets one new row of its own, its *selector*, and the packet it hands
to its parent consists of many copies of the selector followed by a *sample* of the rows
in the packets of its two children. Every possible sample gets its own continuation. At
the very end of each line of choices there is one column, joined to the rows of the one
packet that is left. The stack never holds more than D + 1 packets, and that is what
keeps the treewidth at most (D + 1)·N + 1 ≤ 256·D⁵.

**Why many colours are forced.** Suppose there are at most 2^D colours. At each step
there are so many branches that one of them is surrounded, on both sides in the order of
the columns, by other branches that look the same for every colour and every row on the
stack. For such a branch, a colour seen on a row of the stack inside a stretch of its
columns belongs to that row alone in the whole stretch, and the stretch lies inside the
matching stretch of every earlier selector seen there. The sample at each step can be
chosen so that, for all stretches at once, it loses little of what its two children had:
this is a counting argument over all samples, with an exponential weight. Going back down
the binary tree, at least half of the 2^D leaves keep a row with a colour of its own. For
two such leaves, the packet of the left child of their last common ancestor stays on the
stack while the whole right subtree is worked through, and this forces the stretch of the
later leaf inside the stretch of the earlier one, so their two colours differ. That gives
2^(D−1) colours, so at least 2^(D−2) queues.

**The Lean proof uses a different graph**, one that contains every choice the written
proof could make: the nodes are words, the bag of a node is its own row with any small
subset of the rows of its parent's bag, and each node has one column joined to the rows
of its bag. Section 7 of `PROOF.md` matches the Lean files to the written steps.

**Where the method stops.** For the graph of the Lean proof, put all rows first and all
columns after them, both in the same depth-first order of the nodes, and give each edge
the queue numbered by the depth of its row. No two edges of one queue are nested, and
there are 3·2^D depths. So that graph has queue-number between 2^(D−2) and 3·2^D: a
better count of its queues gains at most a factor twelve. A bound of the form c^k would
need graphs with the same number of queues and much smaller treewidth. The author's own
notes on why this method gives a fifth root and no more were not reviewed and are not
published here.

## Machine check

**The whole statement is checked in Lean, with no hypotheses.** The checker in
[`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on
19 December 2026
(`tools/check_lean.sh queue_quadratic --trusted-ref origin/main --require-sandbox`),
printed:

```
ACCEPTED  slug=queue_quadratic  result : Claim  (Claim as defined in conjectures/queue_quadratic/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: c806db24ca4d1161   proof sha256: e59570611b86d679   files:Statement Arena Intervals Sampling Count Lists Certificates Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same block, with the same fingerprints, was printed in the repository where the work
was done: by the proof's author, and by the reviewing session with a replay of everything
from an empty environment. The Lean files here are copies of the files there, unchanged.
(`REVIEW.md` in the last line is the review file of that repository; what it found is
summarised here.) This output says that Lean's kernel accepts `result : Claim` with the
three standard axioms only, and `Claim` has no hypotheses: nothing is assumed beyond Lean
and Mathlib. The graph, its tree decomposition, the step from a queue layout to colours,
the choice of branches and samples, the count over the binary tree and the arithmetic are
all inside the checked proof. The eight files have 922 lines. Whether `Claim` says what
the problem asks is a judgement made by reading [`Statement.lean`](Statement.lean) against
the sources; see [what is proved](#what-is-proved), the check of the statement below, and
[how results are checked](../../docs/verification.md).

**Check of the statement.** `Statement.lean` was written by GPT-6.3 Astra, with the proof.
A Claude session that wrote none of the Lean files compared it with the sources on
19 December 2026. The file imports five Mathlib files on finite sets and finite types and
nothing of the proof; it declares no axiom and leaves nothing unproved. Its two
definitions are the same as those of [the second page](../queue_power/), character for
character. Seven theorems about the statement are proved in Lean in
[`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt) (standard
axioms only; [`checkers/output/statement_checks.txt`](checkers/output/statement_checks.txt)
says how it was run): a `Decomp` is a tree of bags in which the bags of every vertex are
connected; a queue layout in the textbook wording is a `Layout`; a layout with q queues
is one with any larger number; part (a) gives 2^(D−2) ≤ q; and part (b) contradicts every
bound of the form C·k^d. So the hypothesis on the graph is not weaker than "treewidth at
most k", and the conclusion is about all queue layouts. The eight Lean files were also
searched for anything that could let a proof through without being one (added axioms,
unfinished proofs, code run outside the kernel, changed notation): nothing was found. The
Lean proofs themselves were not read in review; the kernel checked them.

**The written proof.** [`PROOF.md`](PROOF.md) was read once in full by the reviewing
session, every step followed, and no hole was found. It was not reviewed line by line as
a proof on paper would be here, because the kernel checks the proof.

**Programs.** Outputs are saved in [`checkers/output/`](checkers/output/).

- The author's [`programs/check_small.py`](programs/check_small.py), run again: the bags
  and the structure of both graphs at nine reduced sizes, with the exact queue-number
  of the three smallest. It passes.
- The review's [`checkers/thresholds.py`](checkers/thresholds.py): the two tables above,
  with exact arithmetic, checked for D up to 4000.

These programs test the construction on small cases. They cannot test the theorem: it
says something new only for treewidth above 10¹⁰, where the graphs are far too large to
build.

**Limits.**

- What is not machine-checked is only that the Lean statement says what the problem asks.
  That comparison was made by one AI session; a second, independent comparison has not
  been made. No mathematician has read the statement, the proof or this page.
- The proof was written by one AI model and reviewed by a session of another.
- The proof is short for a problem that has been open since 2005. That is a reason to
  read the statement with care, and it is why the statement was tested in Lean from
  several sides.

## Is it new?

**Fairly sure.** No lower bound on Q(k) that grows faster than a polynomial, and no
published lower bound above k + 1, was found anywhere.

**What was already there.**

- The published bounds, k + 1 ≤ Q(k) ≤ 2^k − 1, are Wiechert's (2017). The table of the
  specialists (Pupyrev's page on linear layouts, dated September 2026) still gives k + 1
  as the best lower bound.
- A public repository, [`123dd114514/queue-number-treewidth`](https://github.com/123dd114514/queue-number-treewidth)
  (first public on 27 November 2026, unchanged since), claims queue-number at least k + 2
  for some graph of treewidth k, for every k ≥ 3. It describes itself as AI-assisted
  research; it is not refereed, and it was **not checked for this page**. Its notes claim
  nothing that grows faster than k.
- The author's working notes say that the use of ordered incidences and of repeated
  branches follows notes 04, 05, 25 and 27 of that repository, all dated 13 November
  2026, and the author's two earlier drafts, one of which is
  [the second page](../queue_power/). Note 04 bounds the nested edges of a graph, in a
  fixed order, through the incidences between its vertices and its cliques; note 05 adds
  many new vertices on each clique; notes 25 and 27 describe how copies that look alike
  are ordered in layers. Those notes say of themselves that they make no claim of novelty
  over the literature. The steps that give the new bound, the stack of packets worked
  through a binary tree, the samples and the count over them, are not in those notes.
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
| Q(k) ≤ 2^k − 1; for each k ≥ 2 a k-tree with queue-number at least k + 1 | Wiechert, Electron. J. Combin. 24(1) | 2017 |
| Ordered incidences between vertices and cliques; many copies of a vertex on a clique; copies that look alike are ordered in layers (notes 04, 05, 25 and 27) | `123dd114514/queue-number-treewidth`, AI-assisted, not refereed | 13 November 2026 |
| Claim: queue-number at least k + 2 at treewidth k, for every k ≥ 3. Not refereed, not checked here | the same repository | 27 November 2026 |

**What was searched.** On 19 December 2026 (19:20 to 19:35 UTC), the day this page was
prepared, for any lower bound on the queue-number of graphs of treewidth k that grows
faster than a polynomial, or at all faster than k, and for any answer to the question.
The searches of 18 and 19 December for the two earlier pages cover the same question.

- arXiv (programming interface): the papers with "queue-number" and treewidth (ten, the
  newest of 10 November 2026), the forty newest with "queue number" or "queue layout"
  (the newest is the paper on posets above), and those with "queue-number" and
  "superpolynomial" or "exponential" (two: Wiechert's, and a paper of 2021 on shallow
  minors). zbMATH Open (programming interface): the 24 records citing Wiechert's paper,
  the same list as earlier in the day, and two word searches. OpenAlex: the 44 works
  citing Wiechert, unchanged, and two word searches. None has a lower bound in treewidth
  beyond k + 1.
- Pupyrev's two pages on linear layouts: unchanged since the afternoon; treewidth k still
  has queue number between k + 1 and 2^k − 1.
- GitHub, by repository searches in eight wordings: the only project on this question is
  the repository above, unchanged. `1337isnot1337/solved-conjectures` (both branches, by
  file names, and issues and pull requests): nothing on queue-number against treewidth.
  Two web searches: nothing beyond the papers above.

**Reasons for doubt.** The problem is known and the proof is short, so a version of it
could sit somewhere that is not indexed. At least one other AI-assisted project works on
exactly this quantity; it, or others, may have more than they have posted. Against that,
the specialists' own table still has k + 1.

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
| [`Statement.lean`](Statement.lean) | The two definitions (`Decomp`, `Layout`), the two halves of the claim and `Claim` |
| [`Proof.lean`](Proof.lean) | The count over the binary tree, both halves, and `theorem result : Claim` |
| [`Arena.lean`](Arena.lean), [`Intervals.lean`](Intervals.lean), [`Sampling.lean`](Sampling.lean), [`Count.lean`](Count.lean), [`Lists.lean`](Lists.lean), [`Certificates.lean`](Certificates.lean) | The graph and its tree decomposition; the stretches of columns and their two properties; the count over all samples; the bound on losses; the same for lists of rows; the comparison of two leaves |
| [`PROOF.md`](PROOF.md) | The written proof: GPT-6.3 Astra's text, with the paragraphs added in review marked as such and the list of changes at its end |
| [`programs/check_small.py`](programs/check_small.py) | The author's program: small tests of both graphs |
| [`checkers/statement_checks.lean.txt`](checkers/statement_checks.lean.txt) | The review's seven Lean theorems about `Statement.lean`. Not part of the proof; kept as text because the checker reads only the Lean files of the folder itself |
| [`checkers/thresholds.py`](checkers/thresholds.py) | The review's program for the numbers on this page |
| [`checkers/output/`](checkers/output/) | Saved output of the programs and of the Lean test file, as run on 19 December 2026 |
| `result.json` | The data behind this result's row on the front page |

The Lean files are the author's, unchanged; in `programs/check_small.py` one path was
changed (it uses a program of [the first page](../queue_treewidth/)). The author's
working notes and two further programs that go with them are not published here: they
were not reviewed. The programs need Python 3.11 or later and its standard library only.
