# Queue-number is not bounded by stack-number: graphs on three stacks that need arbitrarily many queues

**Answered in the negative. Lean checks the proof except for three classical theorems of
harmonic analysis, which it takes as hypotheses; so the proof as a whole is not
machine-checked.** Stack layouts and queue layouts are two ways of drawing a graph with
all its vertices on a line. Whether the number of queues a graph needs is bounded by a
function of the number of stacks it needs is a question that goes back to Heath, Leighton
and Rosenberg (1992) and was stated as an open problem by Dujmović and Wood (2005). The
answer is no: for every q there is a graph with a layout on three stacks and no layout on
q queues. What Lean has checked is this: if three theorems about the Hilbert transform
hold, then the answer is no. Two of the three are textbook theorems and the third is a
form of Calderón's commutator theorem of 1965; Lean's library has none of them, so they
are taken from the literature. No mathematician has checked how they are stated in Lean,
or any other part of this work. The proof was found by OpenAI's GPT-6.3 Astra, then
reviewed and formalised in Lean with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [how it was checked](#how-it-was-checked) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

| | |
|---|---|
| Kind | Full resolution (a negative answer). Checked in Lean except for three classical theorems of analysis, which are hypotheses of the Lean statement |
| Outcome | Answered in the negative: for every q there is a finite graph with a 3-stack layout and no q-queue layout, so queue-number is not bounded by any function of stack-number |
| Source | [V. Dujmović, D. R. Wood, "Stacks, queues and tracks: layouts of graph subdivisions", Discrete Math. Theor. Comput. Sci. 7 (2005) 155–202, Open Problem 2](https://doi.org/10.46298/dmtcs.346); the question goes back to L. S. Heath, F. T. Leighton, A. L. Rosenberg, SIAM J. Discrete Math. 5 (1992) 398–412 |
| Machine check | **Part only.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) says: *if* three classical theorems about the Hilbert transform of step functions hold (`HilbertL2`, `HilbertL4`, `CalderonJump`), *then* for every q there is a finite graph with a 3-stack layout and no q-queue layout (72 files, about 12,800 lines). Not in Lean: the three theorems themselves, and the step on paper that derives the third from Calderón's theorem as printed. See [how it was checked](#how-it-was-checked) |
| Review | Two reviews of the proof on paper, by AI sessions that did not write it (11 and 12 December 2026). The first read it line by line, had each part read again by further AI sessions told to break it, and attacked the key inequalities numerically. The second read the analysis half again without having seen the first review. Neither found a hole. Two further sessions, which wrote none of the Lean, compared the Lean statement and its three hypotheses with the sources, derived the third hypothesis again from the printed theorem and attacked it numerically. No mathematician has read the proof or the Lean statement |
| Earlier work (not from here) | The construction starts from an unfinished public draft by Pat Morin and the programs beside it ([github.com/patmorin/qn-vs-sn](https://github.com/patmorin/qn-vs-sn), 2021–2022). The reduction to three stacks adapts Dujmović and Wood (2005) and Katheder, Kaufmann, Pupyrev and Ueckerdt (2025); the lemma on paths is essentially one of Hickingbotham and Wood (2021). The analysis uses the theorems of M. Riesz and of Calderón on the Hilbert transform and its first commutator. See [is it new?](#is-it-new) |
| New? | Fairly sure. See [is it new?](#is-it-new) |
| Who did the work | The proof was found by OpenAI's GPT-6.3 Astra. The reviews, the Lean proof, the written proof as it stands here and this page were made with Claude (AI models of Anthropic) |

## Overview

Put the vertices of a graph on a line, in some order, and draw every edge as an arc above
the line. Two edges with four different ends can then lie in three ways: side by side,
*crossing* (their ends alternate), or *nested* (one arc lies inside the other).

- In a *stack layout* the edges are divided into sets, called stacks, so that no two
  edges in the same stack cross. The least number of stacks, over all orders of the
  vertices, is the *stack-number* of the graph (also called page-number or book
  thickness).
- In a *queue layout* the edges are divided into queues so that no two edges in the same
  queue are nested. The least number of queues is the *queue-number*.

The names come from the data structures: sweeping the line from left to right, the edges
of a stack can be stored in a stack, and the edges of a queue in a queue. Both numbers
have been studied since the 1980s, in graph drawing, in the design of circuits and in the
theory of sparse graphs. Planar graphs, for example, have stack-number at most 4
(Yannakakis, 1989) and bounded queue-number (Dujmović, Joret, Micek, Morin, Ueckerdt and
Wood, 2020).

How are the two numbers related? Heath, Leighton and Rosenberg studied this in 1992, and
Dujmović and Wood made two questions explicit in 2005: is stack-number bounded by
queue-number, and is queue-number bounded by stack-number? ("Bounded by" means that
some function f works for all graphs: the first number is at most f of the second.) The
first question was answered in 2022: Dujmović, Eppstein, Hickingbotham, Morin and Wood
found graphs on 4 queues with unbounded stack-number. The second question stayed open.
Katheder, Kaufmann, Pupyrev and Ueckerdt restated it in 2025 as their Open Problem 1 and
called it a fundamental question that "remains unanswered despite a wealth of studies on
linear graph layouts".

**This page answers the second question: no.** For every q there is a finite graph that
has a layout on three stacks and has no layout on q queues. So no function bounds
queue-number in terms of stack-number, and with the result of 2022 neither of the two
numbers is bounded by the other. Three stacks cannot be replaced by two: a graph with a
2-stack layout is planar, and planar graphs have bounded queue-number.

**How far to trust it.** Lean has checked the argument from start to end, with one
exception: it does not prove three theorems of harmonic analysis that the argument uses,
because Lean's mathematical library has no Hilbert transform. They are hypotheses of the
Lean statement.

- *What the machine check covers.* The graphs, their 3-stack layouts, and the proof that
  a layout with few queues would force a certain pattern on an ordering of the numbers
  0, …, 2^m − 1 (Part I of [PROOF.md](PROOF.md)); and the whole proof that the pattern is
  impossible, with entropy and the Hilbert transform (Part II), given the three theorems.
- *What it does not cover.* First, the three theorems: the Hilbert transform preserves
  the L² norm; it is bounded on L⁴ (M. Riesz, 1928); and Calderón's commutator estimate.
  The first two are in every textbook on the subject. The third is used in a form adapted
  to step functions. That this form follows from the theorem as printed is shown on
  paper (Lemma 5.2 of [PROOF.md](PROOF.md)); AI sessions derived it several times, two
  of them starting from the Lean statement, and tested it numerically, and Lean has not
  checked it. Second, that the Lean statement
  says what it should: AI sessions compared it with the sources, and no mathematician
  has.

A Lean statement with hypotheses is only as good as its hypotheses: if one of the three
were false as written, the statement would say nothing. That is the place to look for a
mistake. The question is 34 years old and the argument is short for such a question,
which is a reason for more suspicion, not less.

**Who did what.** The proof was found by OpenAI's GPT-6.3 Astra, then reviewed and
formalised in Lean with Claude. In more detail: GPT-6.3 Astra found the proof on
11 December 2026, working in the same project as the Claude sessions behind the other
results in this repository, and starting from Pat Morin's public draft on this question.
A Claude session then treated it as it would any other candidate: it read the proof line
by line, had each part read again and tested by programs written without sight of
Astra's programs, searched for earlier work, and put the graph half in Lean. A second
Claude session reviewed the analysis half again, blind. Then the analysis half was put
in Lean as well, with the three classical theorems as hypotheses, and this page and
[PROOF.md](PROOF.md) were written from scratch. So the mathematics is GPT-6.3 Astra's,
building on the work credited [below](#is-it-new); the Lean proof, the written proof as
it stands here and this page were made with Claude.

## The statement as printed

V. Dujmović and D. R. Wood, "Stacks, queues and tracks: layouts of graph subdivisions",
Discrete Mathematics & Theoretical Computer Science 7 (2005) 155–202,
[doi:10.46298/dmtcs.346](https://doi.org/10.46298/dmtcs.346), page 157:

> **Open Problem 2.** [56] Is queue-number bounded by stack-number?

Here [56] is the paper of Heath, Leighton and Rosenberg. The same page explains what a
negative answer looks like:

> This would happen, for example, if there exists a constant s such that for every q
> there exists an s-stack graph with no q-queue layout.

J. Katheder, M. Kaufmann, S. Pupyrev and T. Ueckerdt, "Transforming stacks into queues:
mixed and separated layouts of graphs", [arXiv:2409.17776](https://arxiv.org/abs/2409.17776)
(version 2; STACS 2025), page 2:

> **Open Problem 1** (Heath, Leighton, and Rosenberg [17], see also [7, 11, 13]). Do
> graphs with bounded stack number have bounded queue number?

The paper of 1992 itself (L. S. Heath, F. T. Leighton, A. L. Rosenberg, "Comparing queues
and stacks as machines for laying out graphs", SIAM J. Discrete Math. 5 (1992) 398–412)
could not be read in full, only its abstract. Dujmović, Eppstein, Hickingbotham, Morin
and Wood (2022) say that the two questions are "implicit in" it and "were made explicit
by Dujmović and Wood", so the statement used here is the one of 2005.

The definitions, in other words than the papers'. Graphs are finite, simple and
undirected. A *k-stack layout* of a graph is a total order of its vertices together with
a division of its edges into k sets such that no two edges in one set cross; a *k-queue
layout* is the same with "are nested" in place of "cross". Crossing and nesting are
defined for two edges with no common end: with the four ends in the order
a, c, b, d the edges ab and cd cross, and with the four ends in the order a, c, d, b
the edge cd is nested inside ab. The stack-number and the queue-number of a graph are the
least k for which such a layout exists. One graph parameter is *bounded by* another if
there is a function f such that the first is at most f of the second, for every graph.

Dujmović and Wood also proved (their Theorem 8) that the answer is yes if and only if
3-stack graphs that are bipartite have bounded queue-number. So three stacks is where the
question is decided, and it is where the graphs of this page live.

## What is proved

> **Theorem.** For every natural number q there is a finite simple graph that has a
> 3-stack layout and has no q-queue layout.

So the graphs with stack-number at most 3 have unbounded queue-number, and there is no
function f with queue-number at most f(stack-number) for all graphs. This is a negative
answer to Open Problem 2 of Dujmović and Wood, in exactly the form their page 157
describes, with s = 3.

The proof ([PROOF.md](PROOF.md)) is the combination of two statements:

- **Theorem A: `Core` implies the Theorem.** Checked in Lean, with no hypothesis.
- **Theorem B: `Core` holds.** Checked in Lean from three hypotheses, which are three
  classical theorems of analysis.

`Core` is a statement with no graphs in it. Take the n = 2^m residues modulo 2^m, written
as numbers 0, …, n − 1 with m binary digits. Given a list of 64m residues s, a ranking Y
of the residues (a bijection onto 0, …, n − 1) and, for every s in the list, a colouring
C_s of the residues with K colours, say that *the constraints hold* if

1. for every s in the list, the reflection x ↦ s − x is increasing in Y on every colour
   class of C_s: if x and x′ have the same colour and Y(x) < Y(x′), then
   Y(s − x) < Y(s − x′);
2. for every s in the list, the colour of s − x is determined by the colour of x; and
3. for every j ≤ m, the pairs (first j binary digits of x, first j binary digits of
   Y(x)) take at most 2K·2^j values. (There are 2^j·2^j possible pairs; the natural order
   Y(x) = x has only 2^j of them.)

`Core` says: for every exponent c there is m₀ such that for every m ≥ m₀ there is a list
of 64m residues for which the constraints hold for **no** ranking Y and **no** colourings
with K = m^c colours.

**In Lean** ([`Statement.lean`](Statement.lean), 133 lines, importing only Mathlib):

> `Claim : Prop := HilbertL2 → HilbertL4 → CalderonJump → NoBound`

`NoBound` is the Theorem above. So what the machine has checked is: **if** the three
statements `HilbertL2`, `HilbertL4` and `CalderonJump` hold, **then** queue-number is not
bounded by stack-number.

The three hypotheses are about *step functions* on the real line: N cells with edges
e₀ ≤ e₁ ≤ … ≤ e_N, a complex value on each cell, and zero elsewhere. The *jump* of a step
function at an edge is its value on the right of the edge minus its value on the left.
The Hilbert transform of a step function g has a closed formula,

```math
Hg(x)=\frac1\pi\sum_{k=0}^{N}(\text{jump of } g \text{ at } e_k)\,\ln|x-e_k| ,
```

so the three statements need no principal-value integral. In words:

- `HilbertL2`: for every step function g, the function Hg is square-integrable and
  ∫|Hg|² = ∫|g|². This is the classical fact that the Hilbert transform preserves the L²
  norm.
- `HilbertL4`: there is a constant C with ∫|Hg|⁴ ≤ C·∫|g|⁴ for every step function g.
  This is the theorem of M. Riesz (1928) that the Hilbert transform is bounded on L⁴.
- `CalderonJump`: there is a constant C such that for all step functions g and h on the
  same cells and all real numbers B₀, …, B_N (equal at the two ends of every cell of
  length zero),

```math
\Bigl|\sum_{k,l}\overline{(\text{jump of } h \text{ at } e_k)}\,(\text{jump of } g \text{ at } e_l)\,(B_k-B_l)\ln|e_k-e_l|\Bigr|\ \le\ C\,\|h\|_4\,\|g\|_4\,\Bigl(\sum_{j}\frac{(B_{j+1}-B_j)^2}{e_{j+1}-e_j}\Bigr)^{1/2}.
```

  If the edges move with velocities B_k, the double sum is −π times the rate of change
  of ∫ h̄·Hg. The bound is what Calderón's first commutator theorem gives for step
  functions, in the range with the derivative of the velocity in L² (A. P. Calderón,
  1965; C. P. Calderón, 1975; Muscalu, 2014), after the bound of M. Riesz and Hölder's
  inequality are applied.

The first two hypotheses are the classical theorems themselves, restricted to step
functions. The third is not the theorem as printed but a consequence of it. Its
derivation is Lemma 5.2 of [PROOF.md](PROOF.md), on paper.

The file also defines, in its own words: `HasStackLayout G k` and `HasQueueLayout G k`
for a simple graph `G` (an injective position of the vertices in the natural numbers, a
colour below k on every edge, and no two edges of one colour with ends in the order
a < c < b < d, respectively a < c < d < b), and `NoBound`. The statement `Core` and the
structure `Constraints m K S Y C` (the conditions 1 to 3 above and the condition that Y
is a bijection onto 0, …, 2^m − 1) are in [`CoreDef.lean`](CoreDef.lean); they are steps
of the proof and no longer part of the statement. Theorem A is `noBound_of_core` in
[`Graph.lean`](Graph.lean), and Theorem B from the three hypotheses is
`core_of_classical` in [`Main.lean`](Main.lean).

Reading choices:

- **At most k.** A k-stack layout may leave some of its k sets empty, so
  `HasStackLayout G 3` says that the stack-number is at most 3, as in the sources.
- **Crossing and nesting.** The Lean conditions are stated for every choice of the names
  a, b of the ends of one edge and c, d of the ends of the other, so they say that no two
  edges of one colour cross (are nested). The strict inequalities make the four ends
  different, as in the definition of Dujmović and Wood.
- **Positions.** The order of the vertices is given by an injective map to the natural
  numbers. Every total order of a finite set arises this way.
- **Finite graphs.** `NoBound` asks for a graph on a finite type, so the graphs are
  finite and simple, as in the sources.
- **Step functions only.** The hypotheses are stated for step functions with finitely
  many cells, which is all the proof uses. They are weaker than the classical theorems,
  which hold for all functions in L², respectively L⁴.
- **Cells of length zero.** The hypotheses allow them, with Lean's conventions
  ln 0 = 0 and x/0 = 0, because the proof moves cell lengths down to zero. For
  `HilbertL2` and `HilbertL4` such a cell changes nothing. For `CalderonJump` the case
  is reduced to cells of positive length in a remark after Lemma 5.2 of
  [PROOF.md](PROOF.md).
- **Constants.** `HilbertL4` and `CalderonJump` say that some constant works, the same
  for all N, all cells and all values. No value is assumed.

`Core` is not a statement that could be true for a silly reason, and it is not
obviously false: with K = 2^m colours the constraints can always be met (take the natural
order and give every residue its own colour), and with one colour they cannot. `Core` is
about K = m^c, far below 2^m. The reviews also checked that it cannot be weakened in the
obvious direction: if all the residues in the list are odd, there are a ranking and
colourings with only four colours that meet every constraint. The proof of Theorem B
uses the list through one property only, that it has no such structure (condition (1)
of the [idea of the proof](#idea-of-the-proof)).

## Idea of the proof

The details are in [PROOF.md](PROOF.md). Part I there is the route of the Lean proof;
Part II follows the same plan as the Lean proof of the analytic half.

**The graphs.** Fix m and a list of 64m residues modulo n = 2^m. The *base vertices* are
the n residues, called points, and for every level j = 1, …, m one *prefix vertex* for
each binary word of length j. There are 65m *pages*, each a set of edges on the base
vertices:

- a *reflection page* for each residue s in the list: the point x is joined to the point
  s − x;
- a *level page* for each j: every point is joined to the prefix vertex of its first j
  binary digits.

With the points in their natural order followed by the prefix vertices in a suitable
order, no two edges of a page cross. So the union of the pages has a layout on 65m
stacks. To come down to three stacks, take a complete binary tree with at least 65m
leaves, put a copy of the base vertices at every node, join every vertex to its two
copies at the children of its node, and draw each page on the copy at its own leaf. The
result, G_m, has a 3-stack layout (the nodes in preorder, every second level reversed, as
in the constructions of Dujmović and Wood and of Katheder, Kaufmann, Pupyrev and
Ueckerdt for subdivisions).

**What a queue layout forces.** Suppose G_m has a layout on q queues. Every edge uv of a
page is the middle of a path from the root copy of u down to the leaf of the page, across
the edge, and up to the root copy of v. The *record* of the path lists, for each of its
2h + 1 edges, its queue and whether it points left or right (h is the height of the
tree, about log₂(65m)). If two such paths with no common vertex have the same record,
then at every step the two edges are in one queue and point the same way, and since they
are not nested the two paths cannot change their order: the starts are in the same order
as the ends. For a fixed q the number of records is at most a fixed power of m. Let Y
rank the points by the position of their root copies. Colouring every point by its
record on a reflection page gives conditions 1 and 2 above. On a level page, within one
record the prefix word of a point can only move one way as Y grows, and a chain that is
monotone in both coordinates of a 2^j by 2^j grid has fewer than 2·2^j cells; this gives
condition 3. So a layout of G_m on q queues gives a ranking and colourings that meet the
constraints with K at most a fixed power of m. This is Theorem A.

**Why the constraints cannot hold.** Write e(t) = exp(2πit). The list of residues is
chosen at random, and with positive probability

```math
\Bigl|\frac{1}{64m}\sum_{s} e(ks/n)\Bigr|\le \frac12\qquad\text{for every } k\not\equiv 0 \pmod n. \qquad (1)
```

Assume the constraints hold with K = m^c. Condition 3 says that at every scale 2^{−j}
the ranking Y is close to the natural order, up to a loss of log₂(2K) binary digits.
Summing entropies over a long band of scales, there must be a scale r at which a random
point looks typical: for the character f(x) = e(2^r x/n), the ranking Y sees the coarse
digits of x that f does not depend on, sees f itself from slightly finer digits of Y,
and the colourings C_s carry almost no information about the digits in between.

On every *list*, a set of points in the order of Y, there is a Hilbert transform: put
the points of the list on consecutive unit intervals, apply the Hilbert transform of the
line, and average back. Let J f be the result for the lists cut out by the coarse digits
of x, and J_s f the result when each of these lists is split further by the colours of
C_s. The Hilbert transform turns a function that oscillates in the order of the list
into one of the same size and the opposite phase, so the function Z = f̄ · J f has mean
square close to 1 and mean value with real part 0.

The central step is a stability lemma: if a list is split into sublists by a colouring
that carries little information, the pairing of f against its Hilbert transform changes
little, uniformly in the number of cells. Moving the cell lengths along a straight line,
the derivative of the pairing is the first commutator of Calderón, and its bound from
L⁴ × L⁴ × L² gives a change of at most a constant times the square root of the
L¹ distance between the two sets of cell lengths. Hence Z_s = f̄ · J_s f is close to Z in
mean square for most s.

Finally the reflections. By conditions 1 and 2, the reflection R_s(x) = s − x maps each
list of J_s onto another one in increasing order, so it commutes with J_s; and
f(s − x) is a constant times the complex conjugate of f(x). Since the Hilbert transform
has a real kernel, Z_s ∘ R_s is exactly the complex conjugate of Z_s. So Z ∘ R_s is
close to the conjugate of Z for most s in the list. Expanding Z in characters, (1) shows
that a function with mean of real part 0 cannot be close to this for most s unless it is
small: the average over s of the mean square of Z ∘ R_s − Z̄ is at least the mean square
of Z. That contradicts the mean square of Z being close to 1, for all large m. This is
Theorem B.

Two sanity checks on the idea, which are not proofs. The same argument applied to stacks
in place of queues gives Z ∘ R_s close to *minus* the conjugate of Z, and no
contradiction, as it must: the graphs do have layouts on few stacks. And with
translations x ↦ x + s in place of reflections it gives Z ∘ T_s close to Z, again no
contradiction, as it must: the natural order handles translations with two queues.

## How it was checked

**The proof as a whole is not machine-checked.** Lean checks it except for three
classical theorems of harmonic analysis, which are hypotheses of the Lean statement.
Mathlib v4.36.0 has no Hilbert transform on the line, no principal-value integrals and
no commutator estimates, so these three could not be proved in Lean here. The entropy
estimates and the form of Pinsker's inequality that the proof needs are not in Mathlib
either; those are proved in the Lean files.

### The part checked in Lean

**Machine-checked:** `Claim : HilbertL2 → HilbertL4 → CalderonJump → NoBound`. If the
three statements about the Hilbert transform of step functions hold, then for every q
there is a finite simple graph with a 3-stack layout and no q-queue layout. This covers
the graphs, their 3-stack layouts, the lemma on records, the conditions forced by a
layout with few queues, the choice of the residues, the entropy estimates over a band of
scales, the Hilbert transform on lists and its localisation, the stability lemma (from
`CalderonJump`), the passage to sublists and the final contradiction.

**Not machine-checked:**

1. `HilbertL2` and `HilbertL4`, that is, the theorems that the Hilbert transform
   preserves the L² norm and is bounded on L⁴, for step functions. They are classical
   and refereed (sources in Section 13 of [PROOF.md](PROOF.md)).
2. `CalderonJump`. The theorem as printed (C. P. Calderón, Studia Math. 53 (1975),
   Theorem A; C. Muscalu, Rev. Mat. Iberoam. 30 (2014), Theorem 1.1) is about a
   principal-value integral and general functions. `CalderonJump` is what it gives for
   step functions after the L⁴ bound and Hölder's inequality are applied. That step is
   Lemma 5.2 of [PROOF.md](PROOF.md), with a remark for cells of length zero. It is a
   proof on paper of about a page.
3. That `Claim` and its hypotheses say what they are meant to say.

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository
on 12 December 2026 (`tools/check_lean.sh queue_by_stack`), printed:

```
ACCEPTED  slug=queue_by_stack  result : Claim  (Claim as defined in conjectures/queue_by_stack/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: eddceb1547908e7a   proof sha256: 5e53a97db4e5e47f   files:Statement CoreDef Defs TreeStack Record Forced Graph Basic Blueprint JAlgebra ReflLists SpectralIneq Endgame SpectralSet Final Lists Toolkit1 Toolkit2 Toolkit3 Toolkit Lemma7a Lemma7b Lemma7 R9a R9b R9c R9 R10a R10b R10c R10d R10e R10 Chain Ent1 Ent2 Ent3 Ent4 Ent5 S3Avg Ent6 S3Lim S3a S3b S3c1 S3c2 S5 Section3 Step1 Step2 Step3 Step9 Step10 Step11 S4a1 S4a2 Step12 S4a3 S4a4 S4c1 S4c2 S4c3 S4d1 S4d2 Step4 Step5 Step6 Step7 Step8 Section4 Main Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same files were accepted, with the same fingerprints, in the repository where the
work was done; the Lean files here are copies of the files there, unchanged.

This says that Lean's kernel accepts `result : Claim` with the three standard axioms
only. The three theorems are hypotheses of `Claim`, not axioms: nothing was added to
Lean's foundations. It does not say that `Claim` is a faithful reading of the question,
and it does not say that the three hypotheses are true. The last line of the output
refers to the review record, which is not in this repository; what it found is
summarised here. See [how results are checked](../../docs/verification.md).

**Who compared the statement.** `Statement.lean` was written by the first review session.
Two other AI sessions, which wrote none of the Lean files, compared it with the sources.
The first (11 December 2026) read the definitions of stack and queue layouts against
both papers of Dujmović and Wood, quoted word for word, and tested them in Lean on
small graphs: a path on three vertices has a 1-stack and a 1-queue layout, and K₄ has
neither but has a 2-stack layout. The second (12 December 2026) checked the file as it
stands here: the definitions of layouts and `NoBound` are character for character those
of the first check; the closed formula for the Hilbert transform has the standard sign
and the factor 1/π; each of the three hypotheses is true as written, also when there are
no cells, when cells have length zero and when edges coincide; and `Claim` refers to the
four statements meant. It derived `CalderonJump` again by its own route and reached the
same constant, and it ran its own numerical search (item 6 below).
The Lean proofs themselves were not read in review; the kernel checked them. No
mathematician has compared the statement with the sources.

### Besides the Lean check

Before the analytic half was in Lean, the proof on paper was reviewed in the usual way.
These checks now matter most for what Lean does not cover: the three hypotheses, and
above all the derivation of `CalderonJump` (items 3, 4 and 6). Items 1 to 3 were done on
the first write-up of the argument, by the system that found it. [PROOF.md](PROOF.md) is
a new write-up of the same argument; item 5 says how it was checked.

1. **A first review** (11 to 12 December 2026). An AI session that did not write the
   proof read all of it line by line, trying to break it, and re-derived every display
   with explicit constants, including the derivative formula of the stability lemma and
   the passage from smooth functions to step functions in Calderón's bound. It found no
   gap; its remarks were about wording, credit and small steps left unwritten. Three
   further AI sessions then read the three parts of the analysis again as adversarial referees,
   each told to break its part, and found only points of the same kind.
2. **A second, blind review** (12 December 2026). Another AI session, which had seen
   neither the first review nor the reports written for it, read the analysis half again from
   the start, together with an appendix of the first write-up that proves the commutator
   bound, and committed its verdict before reading the first review. Verdict: the argument holds and proves exactly `Core`. It also found a
   second published source for the commutator bound, and the example with odd residues
   described [above](#what-is-proved), which shows that condition (1) is where the
   contradiction comes from.
3. **Numerical attacks on the key inequalities**, by programs written from the statements
   without sight of the author's programs. For the stability lemma: families of
   partitions chosen to be bad (tiny cells inserted in big ones, sparse deletions,
   geometric and Cantor-like grids), local optimisation from the worst cases, up to 3,072
   cells; the largest ratio of the two sides found was 1.49, at large distances where
   the bound is trivial. At a fixed small distance the ratios are much smaller: in one
   family the worst ratio settled near 0.21 from 128 to 2,048 cells; in another (the
   last one of [`scripts/lemma7_attack.py`](scripts/lemma7_attack.py)) it rises slowly,
   from 0.08 to 0.10 as the number of cells goes from 128 to 1,024. The derivative
   formula of the lemma agrees with finite differences to 2·10⁻¹⁰ in 40 random cases
   (and fails by 0.11 with the sign of the commutator term flipped). For the commutator
   bound the largest ratio found was 4.4, on geometric grids, flattening as the range
   of scales grows from 10⁴ to 10²³. The second review repeated these attacks with its
   own programs and found the same picture (largest ratios 1.98 and 4.32). The identity
   Z_s ∘ R_s = conjugate of Z_s holds to 10⁻¹⁴ on built examples.
4. **The classical theorems were looked up.** Calderón's bound in the range used is
   Theorem 1.1 of C. Muscalu, "Calderón commutators and the Cauchy integral on Lipschitz
   curves revisited II", [arXiv:1201.3850](https://arxiv.org/abs/1201.3850) (the case
   d = 1 with exponents 4, 2 and 4/3), which was opened and read; the hypotheses are
   met. The same range is Theorem A of C. P. Calderón, "On commutators of singular
   integrals", Studia Math. 53 (1975), which was read in a scan of the journal.
   [PROOF.md](PROOF.md) takes the bound from these two refereed papers, proves the form
   of it that is used (Lemma 5.2), and lists every statement taken from the literature,
   saying for each whether it is refereed.
5. **The new write-up was read again.** [PROOF.md](PROOF.md) was written afresh after
   the reviews: Part I from the Lean proof, Part II from the reviewed argument. The
   first review session then read all of it line by line and re-derived its constants,
   and a separate session compared Part II with the reviewed write-up, looking for a
   step that the new text gets wrong or leaves out.

6. **The three hypotheses were tested as they are written in Lean** (12 December 2026),
   by two sessions that wrote none of the Lean. Each derived `CalderonJump` again from
   Muscalu's Theorem 1.1, starting from the Lean statement, and found the same identity
   as Lemma 5.2: the double sum equals the commutator form minus π times two terms that
   Hölder's inequality and the L⁴ bound control. Numerically, that identity holds to
   3·10⁻¹⁵ against 30-digit integration (24 complex cases, 2 to 12 cells); `HilbertL2`
   holds to 4·10⁻¹⁶ on 26 step functions, among them complex ones, very uneven cells and
   cells of length zero; the largest ratio found for `HilbertL4` is 4.74, against the
   known sharp constant of about 33.97. For `CalderonJump`, two searches by different
   sessions looked for the largest ratio of the two sides, over edges, values and
   velocities. The first reached 7.4 with 50 cells; the second reached 7.93 with 256
   cells. The worst cases found are cells shrinking geometrically towards one point
   from both sides. On that family the ratio was 2.30, 4.80, 7.40 and 7.93 with 4, 16,
   64 and 256 cells: it rises with the number of cells, as it must (finer cells contain
   the coarser ones), and the last step is by far the smallest. On equal cells it was
   2.40, 3.86, 5.05 and 5.85. A third search is the program
   [`scripts/lemma5_2_jump_form.py`](scripts/lemma5_2_jump_form.py) here, which goes to
   1,024 cells: its best ratios for 32, 64, …, 1,024 cells are 7.40, 7.57, 7.64, 7.72,
   7.73 and 7.89. (These ratios are for the form with jumps, which has two
   more terms than the commutator form of item 3, so the numbers of the two items
   cannot be compared.) Random cases stay below 2. Some families
   planned for the first search were not run, and no search went beyond 1,024
   cells. Both sessions also confirmed that the condition on cells of
   length zero cannot be dropped: without it the inequality fails for two cells.

**What these checks cannot show.** A numerical test cannot prove a bound that is uniform
in the number of cells, and `CalderonJump` is such a bound: if it were false in some
case that no test reached, the Lean statement would be empty. The searches of item 6
show a ratio that is still rising, slowly, at the largest sizes tried; that fits a
finite bound, which is what the theorem gives, but it does not show one. The author, both reviewers
and every other session involved are language models, and the two reviewers are sessions of the same
model. The second review was blind to the first review's argument, but it did see, at
its start, a note that the first review had passed the proof. A reading by a specialist
in harmonic analysis of Lemma 5.2 and of the three hypotheses in
[`Statement.lean`](Statement.lean), or Lean proofs of the three hypotheses, would be
much stronger evidence than everything in this list.

## Is it new?

**Fairly sure.** The question is well known and was restated as open in 2025 and 2026;
no answer in either direction was found anywhere.

**What was searched.** On 11 December 2026 (22:53 to 23:40 UTC), while the proof was
reviewed, and again on 12 December 2026 (00:29 to 00:46 UTC), before this page was
prepared. The second search found nothing new. Together they covered:

- zbMATH Open: the phrases queue number, stack number, queue layout, book thickness and
  3-stack in titles and abstracts, newest first, and the papers that cite Heath, Leighton
  and Rosenberg (1992) or Dujmović and Wood (2005);
- OpenAlex and Crossref: the same phrases, the title of Morin's draft (indexed nowhere
  but in the draft itself), and the works that cite those two papers, the paper of
  Dujmović, Eppstein, Hickingbotham, Morin and Wood on the converse question, or the
  paper of Katheder, Kaufmann, Pupyrev and Ueckerdt;
- arXiv: every submission to math.CO, cs.DM and cs.CG from 25 November 2026 to the
  listing of Friday 11 December 2026 (1,137 papers, titles and abstracts read by a
  program for queues, stacks, book embeddings and linear layouts), and keyword queries
  besides. No paper on queue layouts appeared in that window;
- the problem lists and the people closest to the question: S. Pupyrev's list of open
  problems on linear layouts, which still lists it as open, and the pages of Morin,
  Pupyrev, Wood, Dujmović, Ueckerdt and Eppstein. Morin's draft repository has not
  changed since January 2022 and has no forks, issues or pull requests;
- MathOverflow and the Stack Exchange sites for mathematics and theoretical computer
  science, and the pages of the 2026 Graph Drawing symposium and of that year's
  workshops, for a problem session or an announcement;
- GitHub (code, repositories, issues and pull requests) and Zenodo;
- the public registries and collections of results found with AI, among them
  `google-deepmind/formal-conjectures`, which has no Lean statement of the question.

Nothing in any of these claims an answer in either direction, or announces one.

**Could not be read or searched:** Google Scholar, Semantic Scholar, DBLP and
ResearchGate (access refused on both days); the full text of the 1992 paper of Heath,
Leighton and Rosenberg and of A. P. Calderón's paper of 1965 (only later accounts of
them were read). Work that is not public cannot be seen:
Morin's draft shows that the problem was within reach of a construction of this kind,
and others can build on the same draft.

**What is taken from earlier work, and what is not.**

| Ingredient | Where it comes from |
|---|---|
| Laying out the points of a cyclic group in their natural order, reflections x ↦ s − x as pages, a random set of shifts with a spectral gap, directed matchings in a queue layout | Pat Morin's unfinished draft "queue-number versus stack-number" and the programs in the same repository ([github.com/patmorin/qn-vs-sn](https://github.com/patmorin/qn-vs-sn), last changed in January 2022). The draft proves the stack side of its own construction and leaves the lower bound on the queue-number open |
| The tree of copies and its 3-stack layout | Adapted from V. Dujmović and D. R. Wood (2005), Lemmas 21 and 22, and from Katheder, Kaufmann, Pupyrev and Ueckerdt (2025), Lemma 12; proved directly here |
| Two disjoint paths with the same record keep their order | Essentially Lemma 13 of R. Hickingbotham and D. R. Wood, "Shallow minors, graph products and beyond-planar graphs", [arXiv:2111.12412](https://arxiv.org/abs/2111.12412) |
| The prefix vertices and condition 3 | Not found in any source |
| The entropy argument over a band of scales | Not found in any source |
| The Hilbert transform in the queue order, its stability under splitting, the use of Calderón's commutator | Not found in any source. The commutator bound itself is classical: A. P. Calderón (1965); C. P. Calderón (1975); Muscalu (2014) |
| The conjugation under reflections and the contradiction from (1) | Not found in any source |

What "new" means here: [docs/prior-art.md](../../docs/prior-art.md). No search can show
that nobody did this before; if you know of earlier work, or find a mistake in the proof,
please [open an issue](../../README.md#corrections).

## Files

- [PROOF.md](PROOF.md): the written proof. Its header says what is machine-checked and
  what is not. Part I is Theorem A and Part II is Theorem B; Section 13 lists every
  statement taken from the literature.
- [`Statement.lean`](Statement.lean): the definitions `HasStackLayout`, `HasQueueLayout`
  and `NoBound`, the three hypotheses `HilbertL2`, `HilbertL4` and `CalderonJump`, and
  `Claim`.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, from
  - [`Graph.lean`](Graph.lean): Theorem A, `noBound_of_core`, with
    [`CoreDef.lean`](CoreDef.lean) (the statement `Core`), [`Defs.lean`](Defs.lean) (the
    tree of copies, the base set and the pages), [`TreeStack.lean`](TreeStack.lean) (the
    3-stack layout), [`Record.lean`](Record.lean) (the lemma on records) and
    [`Forced.lean`](Forced.lean) (what a layout with q queues forces);
  - [`Main.lean`](Main.lean): Theorem B from the three hypotheses, `core_of_classical`.
    [`Blueprint.lean`](Blueprint.lean) states the steps (2) to (10) of the written proof
    as propositions. `SpectralSet.lean` chooses the residues; `Ent1.lean` to `Ent6.lean`,
    `S3a.lean` to `S5.lean` and `Section3.lean` are the entropy estimates;
    `Toolkit*.lean`, `Step1.lean` to `Step12.lean`, `S4*.lean` and `Section4.lean` are
    the Hilbert transform on lists; `Lemma7*.lean` is the stability lemma;
    `R9*.lean` and `R10*.lean` are the sublist estimates; `Endgame.lean`, `Final.lean`
    and `Chain.lean` are the last step. In all, 72 Lean files. The comments in these
    files speak of "section 2" to "section 7": these are names for the stages of the
    argument and not section numbers of [PROOF.md](PROOF.md), as `Blueprint.lean` says
    at its top. Stage 2 is Part I; stages 3 to 7 are Sections 8, 9, 10, 11 and 7 with 12
    of PROOF.md.
- [`scripts/`](scripts/): eight programs that test statements and steps of the proof on
  small cases, with their saved outputs; [`scripts/README.md`](scripts/README.md) says
  what each one tests and what it found.
- [`result.json`](result.json): the data behind the row on the front page.
