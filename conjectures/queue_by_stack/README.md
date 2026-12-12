# Queue-number is not bounded by stack-number: graphs on three stacks that need arbitrarily many queues

**Answered in the negative, and machine-checked.** Stack layouts and queue layouts are
two ways of drawing a graph with all its vertices on a line. Whether the number of queues
a graph needs is bounded by a function of the number of stacks it needs is a question
that goes back to Heath, Leighton and Rosenberg (1992) and was stated as an open problem
by Dujmović and Wood (2005). The answer is no: for every q there is a graph with a layout
on three stacks and no layout on q queues. Lean accepts a theorem whose statement is this
answer, with no hypotheses, so the whole proof is checked by machine (12 December 2026),
including three theorems of harmonic analysis that the proof uses and that Lean's library
does not have. The proof was found by OpenAI's GPT-6.3 Astra, then reviewed and
formalised in Lean with Claude. The one thing Lean cannot check is that the 48-line
statement asks the question of Dujmović and Wood; it was compared with the sources by AI
sessions that did not write it.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [machine check](#machine-check) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

| | |
|---|---|
| Kind | Full resolution (a negative answer) |
| Outcome | Answered in the negative: for every q there is a finite graph with a 3-stack layout and no q-queue layout, so queue-number is not bounded by any function of stack-number |
| Source | [V. Dujmović, D. R. Wood, "Stacks, queues and tracks: layouts of graph subdivisions", Discrete Math. Theor. Comput. Sci. 7 (2005) 155–202, Open Problem 2](https://doi.org/10.46298/dmtcs.346); the question goes back to L. S. Heath, F. T. Leighton, A. L. Rosenberg, SIAM J. Discrete Math. 5 (1992) 398–412 |
| Machine check | **The whole proof.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) says, with no hypotheses, that for every q there is a finite graph with a 3-stack layout and no q-queue layout (92 files, about 16,300 lines). An earlier version of `Claim` took three classical theorems about the Hilbert transform as hypotheses; they are now proved in Lean as well, for step functions. See [machine check](#machine-check) |
| Review | Two reviews of the proof on paper, by AI sessions that did not write it (11 and 12 December 2026). The first read it line by line, had each part read again by further AI sessions told to break it, and attacked the key inequalities numerically. The second read the analysis half again without having seen the first review. Neither found a hole. AI sessions that wrote none of the Lean files compared the Lean statement with the sources |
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

**How far to trust it.** Lean has checked the whole argument: the graphs, their 3-stack
layouts, and the proof that a layout with few queues would force a certain pattern on an
ordering of the numbers 0, …, 2^m − 1 (Part I of [PROOF.md](PROOF.md)); and the proof that
the pattern is impossible, with entropy and the Hilbert transform (Part II). That
includes three theorems of harmonic analysis which the argument uses and which Lean's
mathematical library does not have: the Hilbert transform preserves the L² norm; it is
bounded on L⁴ (M. Riesz, 1928); and a form of Calderón's commutator estimate (1965).
They were proved in Lean for step functions, which is all the argument needs (see
[machine check](#machine-check)). That the Lean statement asks the question of Dujmović
and Wood was checked by AI sessions that compared it with the sources.

**Who did what.** The proof was found by OpenAI's GPT-6.3 Astra, then reviewed and
formalised in Lean with Claude. In more detail: GPT-6.3 Astra found the proof on
11 December 2026, working in the same project as the Claude sessions behind the other
results in this repository, and starting from Pat Morin's public draft on this question.
A Claude session then treated it as it would any other candidate: it read the proof line
by line, had each part read again and tested by programs written without sight of
Astra's programs, searched for earlier work, and put the graph half in Lean. A second
Claude session reviewed the analysis half again, blind. Then the analysis half was put
in Lean as well, at first with the three classical theorems as hypotheses, and this page
and [PROOF.md](PROOF.md) were written from scratch. Last, the three theorems were proved
in Lean for step functions, by a route through analytic functions in the upper
half-plane (see [idea of the proof](#idea-of-the-proof)), so that the Lean statement has
no hypotheses left. So the mathematics is GPT-6.3 Astra's,
building on the work credited [below](#is-it-new); the Lean proof (including its proofs
of the three classical theorems), the written proof as it stands here and this page were
made with Claude.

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
- **Theorem B: `Core` holds.** Checked in Lean, with no hypothesis. It uses three
  classical theorems of analysis, which are proved in Lean as well, for step functions.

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

**In Lean** ([`Statement.lean`](Statement.lean), 48 lines, importing only Mathlib):

> `Claim : Prop := QueueByStack.NoBound`

`NoBound` is the Theorem above, and `Claim` has no hypotheses.

The proof uses three statements about *step functions* on the real line: N cells with edges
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

The first two are the classical theorems themselves, restricted to step functions. The
third is a consequence of Calderón's theorem, derived from it on paper in Lemma 5.2 of
[PROOF.md](PROOF.md). An earlier version of `Claim` took the three statements as
hypotheses, because Lean's library has no Hilbert transform. They are now proved in
Lean, directly and without that derivation: they are stated in
[`Classical.lean`](Classical.lean), word for word as they stood in the earlier statement,
and proved in [`Bridge2.lean`](Bridge2.lean) (`hilbertL2`, and `hilbertL4` with the
constant 68) and [`Bridge5.lean`](Bridge5.lean) (`calderonJump`, with the constant 240).
So they are steps of the proof, like `Core`, and how they are worded does not affect
what Lean has checked.

The file also defines, in its own words: `HasStackLayout G k` and `HasQueueLayout G k`
for a simple graph `G` (an injective position of the vertices in the natural numbers, a
colour below k on every edge, and no two edges of one colour with ends in the order
a < c < b < d, respectively a < c < d < b), and `NoBound`. The statement `Core` and the
structure `Constraints m K S Y C` (the conditions 1 to 3 above and the condition that Y
is a bijection onto 0, …, 2^m − 1) are in [`CoreDef.lean`](CoreDef.lean); they are steps
of the proof and no longer part of the statement. Theorem A is `noBound_of_core` in
[`Graph.lean`](Graph.lean). Theorem B is `core_of_classical` in [`Main.lean`](Main.lean),
which proves `Core` from the three classical statements; [`Proof.lean`](Proof.lean)
supplies them as `hilbertL2`, `hilbertL4` and `calderonJump`.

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

**The three classical theorems, in Lean.** The written proof takes them from the
literature (Section 13 of [PROOF.md](PROOF.md)). The Lean proof proves them, for step
functions only, from one explicit analytic function. Split the values into real and
imaginary parts. If a real step function has jumps a_k at the edges e_k, the function
F(z) = (i/π) Σ a_k Log(z − e_k) is analytic in the upper half-plane, decays like 1/|z|
because the jumps add up to 0, and on the real line equals the step function plus i
times its Hilbert transform. The functions F² and F⁴ decay like 1/|z|², so their
integrals along every horizontal line vanish (Cauchy's theorem on rectangles); letting
the line come down to the real axis and taking real parts gives ∫ (Hg)² = ∫ g² and
∫ (Hg)⁴ ≤ 34 ∫ g⁴, which is the argument of M. Riesz. For the commutator bound, the
double sum of `CalderonJump` equals a sum over the cells of the increments of the B_k
times the values of a function T that is constant on each cell; T is read off from the
boundary values of a primitive P of F_a′·F_c, where a and c are the jumps of the two step
functions. Green's formula on rectangles bounds ∫ |P|² on every horizontal line by
½ ∫ (|F_a|² + |F_c|²)², so ∫ T² is at most a constant times ∫ g⁴ + ∫ h⁴; a scaling and
the Cauchy–Schwarz inequality over the cells finish. None of this needs the Hilbert
transform of a general function.

## Machine check

**The whole proof is checked in Lean, with no hypotheses.** The checker in
[`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on
12 December 2026 (`tools/check_lean.sh queue_by_stack --trusted-ref origin/main --require-sandbox`,
about twelve minutes), printed:

```
ACCEPTED  slug=queue_by_stack  result : Claim  (Claim as defined in conjectures/queue_by_stack/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 8ce869846db007f9   proof sha256: 9a67a3e9d3637769   files:Statement Classical CoreDef Defs TreeStack Record Forced Graph Basic Blueprint JAlgebra ReflLists SpectralIneq Endgame SpectralSet Final Lists Toolkit1 Toolkit2 Toolkit3 Toolkit Lemma7a Lemma7b Lemma7 R9a R9b R9c R9 R10a R10b R10c R10d R10e R10 Chain Ent1 Ent2 Ent3 Ent4 Ent5 S3Avg Ent6 S3Lim S3a S3b S3c1 S3c2 S5 Section3 Step1 Step2 Step3 Step9 Step10 Step11 S4a1 S4a2 Step12 S4a3 S4a4 S4c1 S4c2 S4c3 S4d1 S4d2 Step4 Step5 Step6 Step7 Step8 Section4 Main HPlane1 CStep1 Bridge1 CStep2 CStep3 Riesz1 Riesz2 Bridge2 Prim1 Prim2 Prim3 Bridge3 HPlane2 HPlane3 Cald1 Cald2 Cald3 Bridge4 Bridge5 Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same block, with the same fingerprints, was printed twice in the repository where
the work was done; the Lean files here are copies of the files there, unchanged.
(`REVIEW.md` in the last line is the review file of that repository; what it found is
summarised here.) This output says that Lean's kernel accepts `result : Claim` with the
three standard axioms only, and `Claim` has no hypotheses: nothing is assumed beyond Lean
and Mathlib. Whether `Claim` says what the question asks is a judgement made by reading
[`Statement.lean`](Statement.lean) against the sources; see
[what is proved](#what-is-proved) and the checks of the statement below, and
[how results are checked](../../docs/verification.md).

Mathlib v4.36.0 has no Hilbert transform on the line, no commutator estimates, and not
the entropy estimates or the form of Pinsker's inequality that the proof needs. All of
these are proved in the Lean files, for what the proof uses. The three classical
theorems take twenty of the 92 files, about 3,500 lines (see [files](#files)).

**History of the Lean statement.** The page was first published on 12 December 2026 with
`Claim : HilbertL2 → HilbertL4 → CalderonJump → NoBound`, the three classical theorems
as hypotheses (statement sha256 `eddceb1547908e7a`, proof sha256 `5e53a97db4e5e47f`,
72 files). Later the same day the three were proved in Lean, moved unchanged from
`Statement.lean` to [`Classical.lean`](Classical.lean), and `Claim` became `NoBound`
alone. The definitions of layouts and of `NoBound` did not change.

**Checks of the statement.** `Statement.lean` was written by the session that first
reviewed the proof. Three AI sessions that wrote none of the Lean files compared it with
the sources. The first (11 December 2026) read the definitions of stack and queue
layouts against both papers of Dujmović and Wood, quoted word for word, and tested them
in Lean on small graphs: a path on three vertices has a 1-stack and a 1-queue layout, and
K₄ has neither but has a 2-stack layout. The second (12 December 2026) checked the
version with three hypotheses: the definitions of layouts and `NoBound` were character
for character those of the first check. The third (12 December 2026) checked the present
file: its difference from the earlier version touches only its header comment, the three
statements that moved to `Classical.lean` (identical there) and `Claim`; the file
imports only Mathlib, and no Lean file of this folder declares an axiom or leaves a step
unproved. The Lean proofs themselves were not read in review; the kernel checked them.

### Review of the proof on paper

Before the analytic half was in Lean, the proof on paper was reviewed in the usual way.
Lean has since checked the whole proof, so these reviews are now a second line of
evidence. Items 1 to 3 were done on the first write-up of the argument, by the system
that found it. [PROOF.md](PROOF.md) is a new write-up of the same argument; item 5 says
how it was checked.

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

6. **The three classical statements were tested** (12 December 2026), while they were
   still hypotheses of the Lean statement, by two sessions that wrote none of the Lean.
   Each derived `CalderonJump` again from Muscalu's Theorem 1.1 and found the identity of
   Lemma 5.2. Numerically, `HilbertL2` held to 4·10⁻¹⁶ on 26 step functions; the largest
   ratio found for `HilbertL4` was 4.74, against the sharp constant of about 33.97; and
   for `CalderonJump` the largest ratio found was 7.93, in searches up to 1,024 cells
   ([`scripts/lemma5_2_jump_form.py`](scripts/lemma5_2_jump_form.py)). Both sessions also
   confirmed that the condition on cells of length zero cannot be dropped. The Lean
   proofs, with the constants 68 and 240, have since replaced these tests.

## Is it new?

**Fairly sure.** The question is well known and was restated as open in 2025 and 2026;
no answer in either direction was found anywhere.

**What was searched.** On 11 December 2026 (22:53 to 23:40 UTC), while the proof was
reviewed, and again on 12 December 2026 (00:29 to 00:46 UTC), before this page was
prepared. The second search found nothing new. A third, shorter search on 12 December
2026 (about 14:00 UTC), before the page was updated for the full Lean proof, found
nothing new either: zbMATH Open and OpenAlex for the same phrases and for the works
citing Heath, Leighton and Rosenberg, Dujmović and Wood, and Katheder, Kaufmann, Pupyrev
and Ueckerdt; the arXiv listings (no new listing had appeared since Friday
11 December); GitHub; and Morin's draft, unchanged since January 2022. Together they
covered:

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

- [PROOF.md](PROOF.md): the written proof. Its header says how it relates to the Lean
  proof. Part I is Theorem A and Part II is Theorem B; Section 13 lists every
  statement taken from the literature.
- [`Statement.lean`](Statement.lean): the definitions `HasStackLayout`, `HasQueueLayout`
  and `NoBound`, and `Claim`.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, from
  - [`Graph.lean`](Graph.lean): Theorem A, `noBound_of_core`, with
    [`CoreDef.lean`](CoreDef.lean) (the statement `Core`), [`Defs.lean`](Defs.lean) (the
    tree of copies, the base set and the pages), [`TreeStack.lean`](TreeStack.lean) (the
    3-stack layout), [`Record.lean`](Record.lean) (the lemma on records) and
    [`Forced.lean`](Forced.lean) (what a layout with q queues forces);
  - [`Main.lean`](Main.lean): Theorem B from the three classical theorems,
    `core_of_classical`.
    [`Blueprint.lean`](Blueprint.lean) states the steps (2) to (10) of the written proof
    as propositions. `SpectralSet.lean` chooses the residues; `Ent1.lean` to `Ent6.lean`,
    `S3a.lean` to `S5.lean` and `Section3.lean` are the entropy estimates;
    `Toolkit*.lean`, `Step1.lean` to `Step12.lean`, `S4*.lean` and `Section4.lean` are
    the Hilbert transform on lists; `Lemma7*.lean` is the stability lemma;
    `R9*.lean` and `R10*.lean` are the sublist estimates; `Endgame.lean`, `Final.lean`
    and `Chain.lean` are the last step;
  - the three classical theorems for step functions: [`Classical.lean`](Classical.lean)
    states them (`HilbertL2`, `HilbertL4`, `CalderonJump`); `HPlane1.lean` to
    `HPlane3.lean` are facts on analytic functions in the upper half-plane that decay
    (line integrals vanish, Green's formula on rectangles); `CStep1.lean` to
    `CStep3.lean` build the analytic function of a step function and its values on the
    real line; `Riesz1.lean` and `Riesz2.lean` prove the L² identity and the L⁴ bound for
    real values; `Prim1.lean` to `Prim3.lean` build the primitive P; `Cald1.lean` to
    `Cald3.lean` bound it; and [`Bridge1.lean`](Bridge1.lean) to
    [`Bridge5.lean`](Bridge5.lean) pass to the complex step functions of `Classical.lean`
    and prove `hilbertL2`, `hilbertL4` (in `Bridge2.lean`) and `calderonJump` (in
    `Bridge5.lean`).

  In all, 92 Lean files. The comments in these files speak of "section 2" to
  "section 7": these are names for the stages of the argument and not section numbers
  of [PROOF.md](PROOF.md), as `Blueprint.lean` says at its top. Stage 2 is Part I;
  stages 3 to 7 are Sections 8, 9, 10, 11 and 7 with 12 of PROOF.md.
- [`scripts/`](scripts/): eight programs that test statements and steps of the proof on
  small cases, with their saved outputs; [`scripts/README.md`](scripts/README.md) says
  what each one tests and what it found.
- [`result.json`](result.json): the data behind the row on the front page.
