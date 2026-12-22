# Queue-number against treewidth: graphs of treewidth k that need k + ⌈(k + 1)/16⌉ queues

**Proved on paper; three steps machine-checked. A partial result.** A queue layout puts
the vertices of a graph on a line and divides its edges among queues, so that no two edges
of one queue are nested. Dujmović, Morin and Wood asked in 2005 whether the number of
queues a graph needs is bounded by a polynomial in its treewidth. The known bounds are far
apart: a graph of treewidth k needs at most 2^k − 1 queues, and the best published lower
bound is k + 1 (both due to Wiechert, 2017). This page proves a better lower bound: **for
every k ≥ 2 there is a graph of treewidth at most k that needs at least k + ⌈(k + 1)/16⌉
queues**, which is about 17k/16. It does not answer the question: the new bound is still
linear in k. (That no polynomial bound holds is proved on [a third page](../queue_quadratic/), by a
later proof.) For k ≤ 15 it is the published bound, and up to k = 31 it does not exceed a
public, unrefereed claim of November 2026 (k + 2); see [is it new?](#is-it-new). The proof
was found by OpenAI's GPT-6.3 Astra, then reviewed with Claude. **The proof as a whole is
not machine-checked:** it is a written proof of about 400 lines, read line by line by two
sessions that did not write it, the second without sight of the first review. Three of its
steps are checked in Lean. No mathematician has read it.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [how it was checked](#how-it-was-checked) · [is it new?](#is-it-new) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

| | |
|---|---|
| Kind | Partial result on an open problem. The problem itself is answered on [a third page](../queue_quadratic/) |
| Outcome | Proved: for every k ≥ 2 there is a finite graph of treewidth at most k with queue-number at least k + ⌈(k + 1)/16⌉. This bound does not decide whether queue-number is bounded by a polynomial in treewidth; a separate result here answers that (no) |
| Source | [V. Dujmović, P. Morin, D. R. Wood, "Layout of graphs with bounded tree-width", SIAM J. Comput. 34 (2005), 553–579](https://arxiv.org/abs/cs/0406024), Open Problem 4. Restated as open problem 7 of Dujmović, Joret, Micek, Morin, Ueckerdt and Wood, "Planar graphs have bounded queue-number", J. ACM 67 (2020) |
| Machine check | **Three steps only; the proof as a whole is not machine-checked.** Lean 4.36.0 with Mathlib accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is three steps of the argument, each on its own: the score step of the game, the matching behind inequality (3), and the arithmetic that turns inequalities (2) and (4) into n ≤ 16d. The statement about graphs is written in the same file (`GraphGoal`) and is **not** proved in Lean. See [how it was checked](#how-it-was-checked) |
| Review | Two reviews of the written proof, by AI sessions that did not write it (18 and 19 December 2026). Each read it line by line twice and rebuilt every step; the second was made without sight of the first. Neither found a hole. Both wrote their own programs for the steps that can be tested |
| Earlier work (not from here) | The lower bound k + 1 and the upper bound 2^k − 1 are Wiechert's (2017). The description of layers at the start of the proof comes from notes of a public AI-assisted project, [`123dd114514/queue-number-treewidth`](https://github.com/123dd114514/queue-number-treewidth) (November 2026), which also has small cases of four later steps and claims the bound k + 2. See [is it new?](#is-it-new) |
| New? | Partly anticipated. See [is it new?](#is-it-new) |
| Who did the work | The proof, the Lean files and the programs in [`programs/`](programs/) were written by OpenAI's GPT-6.3 Astra. The reviews, the programs in [`checkers/`](checkers/) and this page were made with Claude (AI models of Anthropic) |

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
that are simple in structure, and many hard problems become easy on them.

Graphs of bounded treewidth have bounded queue-number: Dujmović, Morin and Wood proved
this in 2005, with a bound that is doubly exponential in the treewidth, and asked whether
a polynomial bound holds. Write Q(k) for the largest queue-number of a graph of treewidth
at most k. In 2017 Wiechert proved

> k + 1 ≤ Q(k) ≤ 2^k − 1 for every k ≥ 2,

and wrote that "it seems unlikely that k+1 is the right answer for the maximal
queue-number of k-trees. A quadratic lower bound would already be an exciting
improvement." Both bounds have stood since then in the literature. So, for example, graphs of treewidth 3 need between 4 and 7 queues in
the worst case, and for large k nobody knows whether the truth is nearer to k or to 2^k.

**This page raises the lower bound by a constant factor:**

> Q(k) ≥ k + ⌈(k + 1)/16⌉ for every k ≥ 2.

| k | bound proved here | published bound (Wiechert 2017) | public claim, not refereed (November 2026) |
|---|---|---|---|
| 2 to 15 | k + 1 (nothing new) | k + 1 | k + 2, for k ≥ 3 |
| 16 to 31 | k + 2 | k + 1 | k + 2 |
| 32 to 47 | k + 3 | k + 1 | k + 2 |
| 48 to 63 | k + 4 | k + 1 | k + 2 |
| in general | k + ⌈(k + 1)/16⌉, about 17k/16 | k + 1 | k + 2 |

**What is not proved.** The question itself. A lower bound of 17k/16 is still linear, so
it says nothing on whether Q(k) is polynomial in k; a bound that grows faster than every
multiple of k is not reached either. (A second page,
[about k²/log k queues](../queue_power/), reaches one by a different method, checked in
Lean. It is weak for small k: the bound on this page is at least as large for every k up
to 1402. A third page, [no polynomial bound](../queue_quadratic/), answers the question
itself; its bound is larger than the one here only for k above about 1.5·10¹⁰. A fourth,
[at least 2 to the power of a cube root](../queue_delay/), is larger from k = 296,352 on.) The
method cannot be pushed much further as it stands: its two main inequalities, taken alone, cannot give more than about 11k/10 (see
[the end of the idea of the proof](#idea-of-the-proof)).

**Who did what.** The proof was found by OpenAI's GPT-6.3 Astra, then reviewed with
Claude. In more detail: GPT-6.3 Astra found the proof and wrote [`PROOF.md`](PROOF.md),
the five Lean files and the programs in [`programs/`](programs/), on 18 December 2026. A
Claude session that had written none of it then read the proof line by line, compared the
statement with its sources, ran the Lean checker and the author's programs, wrote its own
checking program and searched for earlier work. A second Claude session read the proof
again on 19 December without having seen the first review, and wrote three more programs.
Neither review found a hole. Both made small additions to the wording and one to the
credits; they are marked in `PROOF.md`. This page was written with Claude.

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

**Theorem.** For every integer k ≥ 2 there is a finite simple graph of treewidth at most k
whose queue-number is at least k + ⌈(k + 1)/16⌉.

How the source is read:

- *Graphs* are finite and simple. *Treewidth at most k* is taken in the usual sense: a
  tree of bags, each of at most k + 1 vertices, with every edge inside some bag and the
  bags of each vertex forming a subtree. *Queue-number* is as in the overview.
- The graphs built have treewidth at most k; they are not k-trees. Every graph of
  treewidth at most k is contained in a k-tree, and adding edges cannot lower a
  queue-number, so the same bound holds for k-trees, the form in which Wiechert and
  Pupyrev state the problem.
- For k = 2, 3, 4 and 5 the proof simply cites Wiechert's theorem. For k ≥ 6 it is
  self-contained. For 6 ≤ k ≤ 15 it gives k + 1 again; the bound is larger than the
  published one from k = 16 on.
- The graphs are explicit but far too large to write down: their sizes are fixed by
  repeated factorials and powers, one round for every unit of the bound.

**What the Lean theorem says.** `Claim` in [`Statement.lean`](Statement.lean) is **not**
the theorem above. It is the conjunction of three steps of its proof:

```lean
def Claim : Prop := QueueTreewidth.SpanBound ∧ QueueTreewidth.ReturnBound ∧
  ∀ (r : ℕ → ℕ) (m n d R : ℕ), QueueTreewidth.Profile r m n d R → n ≤ 16 * d
```

- `SpanBound`: in a set of edges on a line in which no edge has more than q nested edges
  around it, every edge can be given a score of at most 2q + 1 so that, when a point
  strictly inside an edge replaces one of its two ends, and both new pairs are edges, at
  least one of the two replacements raises the score. This is the step that keeps the
  game of Section 3 short.
- `ReturnBound`: given r old and (r + 1)·t new positions in one layer, and t middle
  positions with r spare positions on each side in another, joined as in Section 5, there
  are r + t edges between the two layers that are pairwise nested. This is the matching
  behind inequality (3).
- The third part is all of Section 6: if group sizes r satisfy inequalities (2) and (4) of
  the proof for every t (the structure `Profile`), with at least two groups and n ≥ 7,
  then n ≤ 16d.

The same file also writes the theorem itself in Lean:

```lean
def GraphGoal : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
    HasTreewidthAtMost G k ∧ ¬ HasQueueLayout G (k + k / 16)
```

(no layout on k + ⌊k/16⌋ queues is the same as queue-number at least k + ⌈(k + 1)/16⌉).
**`GraphGoal` is only defined. It is not proved in Lean.** It follows from the three
checked steps only through the written argument: the construction of the graphs, the
selection of copies that look alike, the game, and the derivation of (2), (3) and (4).

## Idea of the proof

The proof is in [`PROOF.md`](PROOF.md), six sections. Write n = k + 1. In outline:

- **Rainbows.** In a vertex order, a *rainbow* is a set of pairwise nested edges. A
  rainbow of s edges needs s queues. So it is enough to build graphs of treewidth at most
  k in which every vertex order has a rainbow of k + ⌈n/16⌉ edges. This is done by
  induction: graphs F_0, F_1, F_2, … are built, each inside the next, and every order of
  F_q is shown to have a rainbow of q + 1 edges, as long as q < k + n/16.
- **The graphs (Section 1).** A graph H is grown along a tree of bags, each bag a clique
  of at most n vertices. Below every bag, and for every set S of at most k of its
  vertices, there are many children, each adding one new vertex joined exactly to S. So
  whoever holds a clique of at most k vertices in a bag may *request* a new vertex joined
  to all of it, and has many candidates for the answer. F_q is a very large number of
  disjoint copies of H, with one more vertex joined to the root of each copy. The
  treewidth is at most k by construction.
- **Layers (Section 2; this step comes from earlier notes by others, see
  [is it new?](#is-it-new)).** Fix a vertex order of F_q without a rainbow of q + 1 edges.
  By an argument of Ramsey type, q + 2 of the copies of H sit in the order in the same
  way, pair by pair. Such copies are arranged rigidly: the vertices of H fall into
  *layers*, the layers come one after another in the order, and inside a layer the copies
  come one after another. A layer X has a weight D_X, the largest rainbow inside X within
  one copy, and a pair of layers X, Y has a weight w(X, Y), the largest rainbow between
  them within one copy. The key fact is a *chain rule*: along a chain of nested intervals
  of layers the weights add up, because the rainbows can be taken in different copies,
  where they nest in one another. So every such chain has total weight at most q.
- **A game inside one copy (Section 3).** Walk down one branch of the tree of bags,
  holding a clique. In a layer X keep at most D_X + 1 of its vertices. When a layer is
  full and a requested vertex lands in it, the new vertex must lie strictly between the
  kept ones, since otherwise its siblings would give a rainbow of D_X + 1 edges inside X.
  It can then be swapped for an end vertex, which shrinks the span of the kept group. A
  score that never exceeds 2q + 1 rises with every swap ([`Span.lean`](Span.lean)), so
  swaps cannot go on for long, and the clique can be filled up to n vertices in a bounded
  number of steps.
- **Freezing (Section 4).** Among all plays of bounded length, take one whose clique has
  the largest *record*, the list of the sizes and scores of its groups in the order in
  which the groups were born, compared lexicographically, and which further steps cannot
  improve. Its clique has n vertices in m groups, one per layer, of sizes
  R = r_1 ≥ r_2 ≥ … ≥ r_m, and from then on no layer can receive more than R new
  vertices. There are at least two groups: otherwise the whole graph F_{q−1} could be
  built inside one layer of one copy, and by induction that layer would hold a rainbow of
  q edges, which the chain rule forbids.
- **What the groups cost (Section 5).** Group sizes force weights: D ≥ r_i − 1 inside a
  layer, and w(X_i, X_j) ≥ max(r_i, r_j) between two layers. A chain through all the
  layers of the clique then weighs at least n − 1 = k, so only d = q − k is to spare.
  Counting carefully gives m·R − n ≤ 2d (inequality (2)): the groups have nearly equal
  sizes. Next, give up the clique except for t vertices in each of up to three chosen
  groups, and fill it again. If the new play comes back to the layer Y of an older group,
  a reversed matching ([`Return.lean`](Return.lean)) shows w(Y, B) ≥ r_Y + t (inequality
  (3)), which is t more than was already paid; so at most d/t older layers on each side
  can be visited again. Layers never used before are limited in the same way by the fixed
  vertices at the two ends. Since each layer takes at most R new vertices, this bounds n
  in terms of t, R and d (inequality (4)), for every t from 1 to R.
- **Arithmetic (Section 6).** No list of group sizes satisfies (2), and (4) for every t,
  when n ≥ 7 and n > 16d ([`Bounds.lean`](Bounds.lean), [`Proof.lean`](Proof.lean)). But
  q < k + n/16 means exactly n > 16d. So the order has a rainbow of q + 1 edges after all,
  and the induction goes on up to q + 1 = k + ⌈n/16⌉.

**Where the method stops.** The last section of the proof shows that inequalities (2) and
(4) by themselves are satisfied by six groups of equal size with d = n/6. The second
review found a sharper example: four groups of size 2s and two of size s, with d = s and
n = 10s. So these two inequalities alone cannot give more than about k + (k + 1)/10, and
the truth for them lies between the proved n/16 and n/10. A bound that grows faster than
every multiple of k would need a new idea, for instance several fillings in succession.
Such a bound, of order k²/log k, is proved on [the second page](../queue_power/) with
other graphs and another argument.

## How it was checked

**The proof as a whole is not machine-checked.** Sections 1 to 5 of the proof (the
graphs, the selection of copies, the layers and the chain rule, the game, the frozen
clique and the derivation of the inequalities) are a written argument only. They have not
been formalised: nothing in them looks out of Lean's reach, but it would be a long piece
of work, and the author formalised the three steps that stand on their own. What was done
for the rest is the review described [below](#review-of-the-proof-on-paper).

### Machine check of the Lean part

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository
on 19 December 2026
(`tools/check_lean.sh queue_treewidth --trusted-ref origin/main --require-sandbox`),
printed:

```
ACCEPTED  slug=queue_treewidth  result : Claim  (Claim as defined in conjectures/queue_treewidth/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 2399baf3bde84683   proof sha256: 965db0b304b47588   files:Statement Bounds Return Span Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same block, with the same fingerprints, was printed twice in the repository where the
work was done, once by each review; the Lean files here are copies of the files there,
unchanged. (`REVIEW.md` in the last line is the review file of that repository; what it
found is summarised here.) This output says that Lean's kernel accepts `result : Claim`
with the three standard axioms only. It says nothing about the theorem on graphs:
`Claim` is the three steps listed under [what is proved](#what-is-proved).

**What the Lean part covers, and what it does not.** Each of the three statements has the
form "if such positions and edges are given, then …". Both reviews compared each
hypothesis with the place where the written proof uses it:

| Lean statement | Step of the proof | Left to the written proof |
|---|---|---|
| `SpanBound` | Section 3: at capacity, swapping an end vertex for an inside vertex raises a score bounded by 2q + 1 | That the new vertex falls strictly inside the kept group, and that the two new spans are edges (they are, because a bag is a clique) |
| `ReturnBound` | Section 5, inequality (3): the reversed matching of r_Y + t edges. The choice of t new vertices in one gap is inside the Lean proof | That the old vertices, the new vertices and the spare siblings exist and are joined as the statement asks |
| `Profile … → n ≤ 16 * d` | All of Section 6 | That the frozen clique gives group sizes satisfying (2) and (4): Sections 1 to 5 |

Not covered by Lean at all: that the graphs have treewidth at most k, the selection of
copies, the layers, the chain rule, the length of the game, the frozen clique, the step
"at least two groups", inequalities (1) and (2), the use of (3), the count (4), and the
induction that ties them together.

**Check of the statement.** Both reviews read [`Statement.lean`](Statement.lean) against
the sources, which they read in the TeX files on arXiv. `HasTreewidthAtMost` and
`HasQueueLayout` say what the usual definitions say, and `GraphGoal` is the theorem above.
The Lean score and the score of the text are the same number, the two counts in `Profile`
can be taken to be the two floors of inequality (4), and `Profile` is not empty (six
groups of size R with d = R satisfy it), so the third statement does not hold vacuously.
The Lean proofs themselves were not read; the kernel checked them.

### Review of the proof on paper

- **First review** (18 December 2026). A Claude session that had written none of the
  proof read it line by line, twice, and rebuilt every step by hand: the sizes fixed in
  Section 1 and where each is used, the selection of copies, the layers and the chain
  rule, the capacity and the score, the frozen clique, each of the inequalities (1) to
  (4), and the case analysis of Section 6, including every entry of its table. It found
  no hole. It made eight remarks, none on a step of the argument: sentences worth adding,
  and one on credit (the earlier project's note 28, see [is it new?](#is-it-new)).
- **Second review** (19 December 2026). Another Claude session read the proof without
  having opened the first review or anything written from it. (One limit to this: when it
  started it had been shown a few lines of a summary, with the first verdict, the
  fingerprints and the note on credit, but no argument about any step.) It read the proof
  line by line, twice, rebuilt each step and tried to break it: whether the method would
  prove something false for trees or for k = 2, where the answers are known (it does not:
  the contradiction needs n ≥ 7); shared ends in the chain rule; layers that hold more
  vertices than their capacity in the second filling; old vertices that have left the
  clique; whether the depth, the number of copies and the number of children are enough
  at each use. Nothing gave way. It made seven remarks on wording, and found the sharper
  example on the method's limit.
- The two reviews agree on the verdict, on what the Lean part covers and on every step.
  The sentences they asked for are in [`PROOF.md`](PROOF.md), each marked "Added in
  review"; the list of changes is at its end.

### Programs

All outputs are saved in [`checkers/output/`](checkers/output/).

- **The author's programs, run again** ([`programs/`](programs/)). `test.py` passes its
  six tests: the search for the exact queue-number against direct enumeration on tiny
  graphs, the bags of the construction, the chain rule against real rainbows on every
  ordered graph with up to four vertices and every cut into layers, the swap and return
  steps, and 89,681 lists of group sizes up to n = 160 against inequality (4).
  `family.py 6 6 1 1 | check.py 6` builds a 3,998-vertex piece of the construction and
  confirms its bags have width 6; `family.py 3 3 1 1 | check.py 3 --exact` finds
  queue-number 2 for a 19-vertex piece.
- **The first review's program**, [`checkers/recheck.py`](checkers/recheck.py), written
  from the text and sharing no code with the author's: the layers for up to four roles,
  the chain rule on 3,000 random layered graphs, the capacity and the score from their
  definitions, the return matching, and its own enumeration of 46,889 lists of group
  sizes with 7 ≤ n ≤ 120, none of which satisfies (2) and (4) with n > 16d.
- **The second review's programs**, also from the text alone:
  [`layers_check.py`](checkers/layers_check.py) (every way two copies can interleave, for
  up to seven roles: the layer picture holds in all of them),
  [`chain_check.py`](checkers/chain_check.py) (the chain rule on every graph with up to
  five roles and every cut into layers, 16,933 cases, and 4,000 random larger ones, for 1
  to 6 copies) and [`profile_check.py`](checkers/profile_check.py) (every partition of n
  into at least two parts for 7 ≤ n ≤ 72, without pruning: none satisfies (2) and (4)
  with n > 16d; and the example with d = n/10 for s up to 399; run as
  `profile_check.py 72`, about a minute and a half, the default stops at n = 48).

### Limits

- This is a written proof by one AI model, reviewed by two sessions of another. Apart from
  the three Lean steps no proof assistant has checked it, and no mathematician has read
  it.
- The argument cannot be tested from start to finish. The graphs are far too large to
  build, and on graphs that can be built the inequalities hold for trivial reasons. The
  programs test single steps on small cases; they do not replace the argument.
- The three Lean statements are local. Each is used once, and that its hypotheses hold at
  that point is part of the written proof.

## Is it new?

**Partly anticipated.** The theorem as a whole was found nowhere else. But:

- For 2 ≤ k ≤ 15 the bound is k + 1, which is Wiechert's theorem of 2017.
- A public repository, [`123dd114514/queue-number-treewidth`](https://github.com/123dd114514/queue-number-treewidth)
  (first public on 27 November 2026, unchanged since), claims queue-number at least k + 2
  for some graph of treewidth k, for every k ≥ 3, with a proof in Chinese and Lean files.
  It describes itself as AI-assisted research; it is not refereed, and it was **not
  checked for this page** (its Lean files were not built here). If it is right, it is
  better than the bound here for 3 ≤ k ≤ 15 and equal to it for 16 ≤ k ≤ 31. The bound
  here is larger from k = 32 on. Nothing in the proof here uses that claim.
- The proof starts from that project's work. Its Section 2 (copies that look alike, the
  layers, the two kinds of weight, the chain rule) is the content of notes 25 and 27 of
  that repository, both dated 13 November 2026; the proof names them and proves again
  what it uses. Note 28 of the same repository, of the same date, treats four queues and
  treewidth 3 only, and has small cases of four later steps: a count of the layers next
  to a given layer, the weight of a pair of layers read off a complete bipartite piece,
  forcing a new vertex to stay in a layer and building a hard graph inside it, and the
  reversed matching of inequality (3) for t = 1. The author's text did not name note 28;
  the first review found it, and the credit is now in `PROOF.md`. Those notes say of
  themselves that they make no claim of novelty over the literature.

**What is new, as far as the searches found:** the limit of D_X + 1 vertices of a clique
in one layer, the score that rises when a span shrinks, the frozen clique chosen by a
largest record, the second filling with up to three fixed groups, inequality (3) for
general t, the counts (2) and (4) and the arithmetic that turns them into n ≤ 16d; and
with them the result, a lower bound of the form (1 + c)·k with c > 0. No bound of that
form was found anywhere. That repository's own route to k + 2 is different (a finite
obstruction for treewidth 3, then one unit for each added vertex joined to everything).

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| Queue-number is bounded by a function of treewidth; the question of a polynomial bound | Dujmović, Morin and Wood, SIAM J. Comput. 34 | 2005 |
| Q(k) ≤ 2^k − 1; for each k ≥ 2 a k-tree with queue-number at least k + 1 | Wiechert, Electron. J. Combin. 24(1) | 2017 |
| A vertex order needs exactly as many queues as its largest rainbow | Heath and Rosenberg, SIAM J. Comput. 21 | 1992 |
| Copies that look alike are ordered in layers; the largest rainbow of such a layout is the heaviest chain of layer intervals (notes 25 and 27) | `123dd114514/queue-number-treewidth`, AI-assisted, not refereed | 13 November 2026 |
| Small cases, for four queues and treewidth 3, of four later steps of the proof (note 28) | the same repository | 13 November 2026 |
| Claim: queue-number at least k + 2 at treewidth k, for every k ≥ 3. Not refereed, not checked here | the same repository | 27 November 2026 |
| Keeping spare children on both sides of a chosen child (for track layouts, Theorem 7.4) | Dujmović, Morin and Wood, as above | 2005 |

**What was searched.** On 18 December 2026 (about 22:10 to 22:35 UTC) and again on
19 December 2026 (08:33 to 08:55 UTC), the day this page was prepared. The sentence
searched for was the theorem above and, more widely, any lower bound above k + 1 for
graphs of treewidth k, for k-trees or for one small k.

- zbMATH Open: the 23 records citing Wiechert's paper, and title searches on queue-number,
  queue layouts, treewidth, k-trees and track layouts. OpenAlex: the 44 works citing
  Wiechert (four since October 2026: planar graphs, coloured layouts, treedepth and a
  survey of product structure), the recent works citing Dujmović, Morin and Wood, and
  word searches since October 2026. arXiv: every paper with "queue number", "queue
  layout" or their variants (the newest are on posets, 11 December 2026, and on planar
  graphs, 10 November 2026), and the newest combinatorics papers with "treewidth" in the
  title, up to 16 December 2026. None improves either bound.
- Pupyrev's two pages on linear layouts (dated July and September 2026), on both days:
  they still give k + 1 and 2^k − 1, both from Wiechert. On 18 December only: Semantic
  Scholar, the Dagstuhl report 19092, West's problem notes of 2009, MathOverflow,
  Mathematics Stack Exchange and Theoretical Computer Science Stack Exchange. Nothing
  above k + 1.
- Public collections of machine-found proofs and registries, as listed in
  [docs/prior-art.md](../../docs/prior-art.md): `1337isnot1337/solved-conjectures` on both
  days (both branches, the catalogue files, issues and pull requests; nothing on
  queue-number against treewidth), and on 18 December about sixty further collections,
  the registries, Zenodo and `google-deepmind/formal-conjectures`. GitHub, by repository,
  code and issue searches on both days: the only project on this question is the
  repository above.

**Reasons for doubt.** The gain is a constant factor on a problem where the bounds are
exponentially far apart, and at least one other AI-assisted project works on exactly this
quantity; it, or others, may have more than they have posted. The idea of layers may be
older than the notes credited here, which claim no novelty for it; no earlier source was
found.

**Not searched, or not readable:** Bickle's survey of k-trees (2024; the file could not
be opened) and Dujmović's 2026 book chapter on product structure (no open copy); Google
Scholar and MathSciNet; anything not yet public. GitHub's code search does not index the
repository above, so a similar project could be missed in the same way, and the public
collections were searched by word, not read. More on what "new" means here is in
[the prior-art note](../../docs/prior-art.md). If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

| File | What it is |
|---|---|
| [`PROOF.md`](PROOF.md) | The written proof: GPT-6.3 Astra's text, with the paragraphs added in review marked as such, a section on what it takes from the literature, and the list of changes at its end |
| [`Statement.lean`](Statement.lean) | `Claim`, the three checked steps, and the definitions they need. Also `GraphGoal`, the theorem on graphs, which is defined there and **not** proved |
| [`Span.lean`](Span.lean), [`Return.lean`](Return.lean), [`Bounds.lean`](Bounds.lean), [`Proof.lean`](Proof.lean) | The Lean proofs of the three steps; `Proof.lean` ends with `theorem result : Claim` |
| [`programs/family.py`](programs/family.py), [`programs/check.py`](programs/check.py), [`programs/test.py`](programs/test.py) | The author's programs: the construction of Section 1 at chosen sizes, a check of bags with an exact search for the queue-number of small graphs, and the tests of the steps |
| [`checkers/recheck.py`](checkers/recheck.py) | The first review's own checking program |
| [`checkers/layers_check.py`](checkers/layers_check.py), [`checkers/chain_check.py`](checkers/chain_check.py), [`checkers/profile_check.py`](checkers/profile_check.py) | The second review's own checking programs |
| [`checkers/output/`](checkers/output/) | Saved output of all of the above, as run on 19 December 2026 |
| `result.json` | The data behind this result's row on the front page |

The Lean files and the files in `programs/` are the author's, unchanged. All programs need
Python 3.11 or later and its standard library only; run them with assertions on, as each
file says.
