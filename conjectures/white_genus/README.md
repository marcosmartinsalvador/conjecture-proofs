# White's conjecture on the genus of complete tripartite graphs: the case of two odd smaller parts

**Proved on paper, not machine-checked. A partial result: White's conjecture itself stays
open.** In 1969 A. T. White conjectured a formula for the smallest genus of an orientable
surface on which the complete tripartite graph $`K_{l,m,n}`$ can be drawn without
crossings. This page proves the formula whenever the two smaller parts both have an odd
number of vertices, at least three each. Part of that was already known; the part that is
new, as far as searched, is a range of sizes of the largest part. With two published
results on a part of size one, the formula now holds **whenever the two smaller parts are
both odd**. The proof was found by OpenAI's
GPT-6.3 Astra, then reviewed with Claude. No proof assistant has checked it: it is a
written proof, read line by line by a session that did not write it, and tested by the
programs in [`scripts/`](scripts/).

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [how it was checked](#how-it-was-checked) · [is it new?](#is-it-new)

| | |
|---|---|
| Kind | Partial result. White's conjecture stays open; nothing is proved here when m or n is even |
| Outcome | Proved: for all integers l ≥ m ≥ n ≥ 3 with m and n odd, the orientable genus of $`K_{l,m,n}`$ is ⌈(l − 2)(m + n − 2)/4⌉ |
| Source | A. T. White, Ph.D. thesis (Michigan State University, 1969); printed as Conjecture 1 in M. N. Ellingham, C. Stephens and X. Zha, "The nonorientable genus of complete tripartite graphs", J. Combin. Theory Ser. B 96 (2006), and as display (1) in [V. Kurauskas, "On the genus of the complete tripartite graph K_{n,n,1}", arXiv:1612.07888](https://arxiv.org/abs/1612.07888) |
| Machine check | **None.** Mathlib has no graph genus and no embeddings of graphs in surfaces. See [how it was checked](#how-it-was-checked) |
| Review | The proof was found by GPT-6.3 Astra and reviewed with Claude, in a session that read it line by line on 2026-12-12 and found no hole; the constructions were rebuilt from the text by separate programs, and the resulting embeddings were verified by a program that shares no code with the construction |
| New? | Partly anticipated. See [is it new?](#is-it-new) |

## Overview

The complete tripartite graph $`K_{l,m,n}`$ has three sets of vertices, the *parts*, of
sizes l ≥ m ≥ n. Two vertices are joined by an edge exactly when they lie in different
parts. A graph that cannot be drawn in the plane without crossings can still be drawn
without crossings on a surface with enough handles (a sphere with g handles is the
orientable surface of *genus* g). The *genus* of a graph is the smallest g for which this
is possible. Finding it is hard in general, and exact formulas are known only for a few
families. For the complete bipartite graph $`K_{p,q}`$ Ringel proved in 1965 that the
genus is ⌈(p − 2)(q − 2)/4⌉.

Delete from $`K_{l,m,n}`$ all the edges between the two smaller parts. What is left is
the complete bipartite graph $`K_{l,m+n}`$, so the genus of $`K_{l,m,n}`$ is at least

```math
W(l,m,n)=\left\lceil\frac{(l-2)(m+n-2)}{4}\right\rceil .
```

White's conjecture says that this is always the answer: the m·n deleted edges can be put
back without adding a single handle. The conjecture has been proved for many families of
sizes over fifty years (equal smaller parts, small cases, a large largest part, a part of
size one in most cases), and the matching statement for
nonorientable surfaces was settled by Ellingham, Stephens and Zha in 2006, with three
exceptions. The orientable conjecture is still open; it is restated as open in a survey
of 2023 and in a paper of November 2026.

**This page proves the conjecture when m and n are both odd and n ≥ 3**, for every
l ≥ m. For l ≥ m + n this was already known (Ellingham and Stephens, 2009), and so were
the cases m = n. Most of the range m ≤ l < m + n with m > n was open, as far as we could
find ([is it new?](#is-it-new) lists the exceptions). Together with two published results
for n = 1, the result gives:

> White's formula holds for all l ≥ m ≥ n ≥ 1 with m and n both odd.

**What is not proved.** The conjecture. Nothing is claimed here when m or n is even. The
consequence displayed above also rests on two published papers by other authors, one read
here in the authors' preprint and one only by its title and abstract (see
[what is proved](#what-is-proved)).

**Who did what.** The proof was found by OpenAI's GPT-6.3 Astra, then reviewed with
Claude. In more detail: GPT-6.3 Astra found the proof on 11 December 2026, working in the
same project as the Claude sessions behind the other results in this repository. A Claude
session then treated it as it would any other candidate: it read the proof line by line,
had the constructions rebuilt from the text and the embeddings verified by programs
written without sight of Astra's programs, and repeated the search for earlier work. That
search found that more of the statement was already in print than first thought, and
this page claims accordingly. [`PROOF.md`](PROOF.md), the programs in
[`scripts/`](scripts/) and this page were then written from scratch. So the mathematics,
including the six small embeddings in
[`scripts/small_cases.json`](scripts/small_cases.json), is GPT-6.3 Astra's; the written
proof as it stands here, the programs and this page were made with Claude.

## The statement as printed

White's thesis (A. T. White, *The genus of cartesian products of graphs*, Ph.D. thesis,
Michigan State University, 1969) could not be read here. The conjecture is quoted from
three later papers, which agree.

M. N. Ellingham, C. Stephens and X. Zha, "The nonorientable genus of complete tripartite
graphs", J. Combin. Theory Ser. B 96 (2006), read in the authors' preprint of 6 October
2003, where it is attributed to White:

> **Conjecture 1.** The orientable genus of $`K_{l,m,n}`$, where $`l \ge m \ge n`$, is
> $`g(K_{l,m,n}) = \lceil (l-2)(m+n-2)/4\rceil`$.

V. Kurauskas, "On the genus of the complete tripartite graph $`K_{n,n,1}`$",
Discrete Math. 340 (2017), [arXiv:1612.07888](https://arxiv.org/abs/1612.07888), in the
introduction:

> White [17] conjectured in 1965 that the genus of a complete tripartite graph
> $`K_{n,r,s}`$ with $`n\ge r\ge s`$, satisfies
> $`g(K_{n,r,s}) = L(n,r+s) = \lceil (n-2)(r+s-2)/4\rceil`$.

P. Pulgam and N. Malavadkar, [arXiv:2611.32318](https://arxiv.org/abs/2611.32318)
(November 2026), Problem 9.3:

> White's conjecture states that $`\gamma(K_{l,m,n})=\lceil(l-2)(m+n-2)/4\rceil`$ for
> $`l\ge m\ge n`$.

The definitions, in other words than the papers'. $`K_{l,m,n}`$ is the graph described in
the overview; the three sizes are positive integers. The *orientable genus* of a
connected graph is the least g such that the graph can be drawn without crossings on the
closed orientable surface of genus g.

## What is proved

**Theorem** ([`PROOF.md`](PROOF.md)). Let l ≥ m ≥ n ≥ 3 be integers with m and n both
odd. Then the orientable genus of $`K_{l,m,n}`$ is ⌈(l − 2)(m + n − 2)/4⌉.

Reading choices:

- **The range.** None of the three sources gives a lower limit for the sizes; a complete
  tripartite graph has three nonempty parts, so the conjecture is read for
  l ≥ m ≥ n ≥ 1. The theorem covers the part of that range with m and n odd and n ≥ 3.
- **Genus.** Orientable genus, as defined above. The proof works with rotation systems
  (a cyclic order of the neighbours at every vertex), which describe exactly the
  drawings of a connected graph on orientable surfaces in which every face is a disc; a
  drawing of smallest genus is always of this kind. This is a textbook theorem and is
  the first of the three statements the proof takes from the literature.
- **The lower bound is not ours.** That the genus is at least W(l,m,n) follows from
  Ringel's theorem of 1965, as in the overview. What is proved here is a drawing on the
  surface of genus exactly W(l,m,n).

**A consequence, together with published results.** White's formula holds for all
l ≥ m ≥ n ≥ 1 with m and n both odd. This is not part of the claim of this page, because
the case n = 1 is other people's:

- m and n odd, n ≥ 3: the theorem above.
- m odd and n = 1: for l = m, S. Lv and Y. Chen (Discrete Math. 342, 2019); for
  l ≥ m + 1, M. N. Ellingham and D. C. Stephens (Discrete Math. 309, 2009, Corollary 3.2).

The paper of Ellingham and Stephens was read in the authors' preprint, the paper of Lv
and Chen by its title and abstract only.

**Nothing is said here about two even smaller parts.** Two of the papers we read
(Kurauskas 2017; Wan's survey, 2023) say that White's conjecture was confirmed for three
even parts by Hartsfield and Ringel in 1990. If so, White's formula would now hold
whenever m + n is even. We could not read that paper and do not rely on it: its title is
about drawings in which every face has four sides, and for a complete tripartite graph
such a drawing needs more handles than White's formula allows; and the list of proved
cases in Ellingham, Stephens and Zha (2006, read in the preprint of 2003) does not
contain it. `PROOF.md`, section 10, has the details.

## Idea of the proof

The full argument is in [`PROOF.md`](PROOF.md). Here is its shape. Call the two smaller
parts B (size m) and C (size n), and put s = m + n.

**Rows and squares.** In a drawing, the edges at a vertex of the largest part leave it in
some cyclic order, so that vertex gives a cyclic list of the s vertices of B ∪ C. Call
these lists *rows*. Conversely, take l rows and suppose every two neighbours u, v in a
row (in this order) are matched with two neighbours v, u in another row. Each matched
pair spans a square: row, u, other row, v. The squares glue to a closed surface carrying
$`K_{l,s}`$, provided that around each vertex of B ∪ C they form one fan and not several;
the proof calls this "the link is a single cycle". Counting faces, the genus is exactly
(l − 2)(s − 2)/4. The missing edges between B and C are then drawn as diagonals of
squares, at no cost, as long as every pair b, c sits at opposite corners of some square.
When (l − 2)(s − 2)/4 is a half-integer, exactly one vertex is allowed two fans; joining
them costs half a handle, which is the rounding in White's formula. So the problem
becomes: find l cyclic lists with a matching of this kind.

**m rows by translation.** Take B = ℤ/m and one list P of all residues that climbs by
one for half its length, jumps, and comes down by one. The m rows are the translates
P + r. The n vertices of C ("marks") are inserted at n of the m places of P, at the same
places in every row; this produces every b, c square at once, and the fans at the marks
are single because the jumps are coprime to m. At the k = (m − n)/2 unmarked places on
the way up and the k on the way down, a step b → b + 1 is matched with a step b + 1 → b.
The fans at a residue are then described by the same permutation for every residue, a
rotation by k + 1 of 2k points: one cycle if k is even, two if k is odd. For odd k ≥ 3,
exchanging two partners along a matching of all residues but one joins the two fans
everywhere except at that one residue, which is exactly what the half-integer case
needs.

**The case k = 1.** With one unmarked place there is nothing to exchange. Here four of
the marks sit in five neighbouring places in an order that changes from row to row,
following a cyclic word of length m over seven five-letter strings. A finite table
(nine pairs of neighbouring strings) shows that all fans are single except at one
residue. The word needs m ≥ 11; the three smaller cases are covered by six explicit
drawings, which are verified, not derived.

**One more row.** In the half-integer case l = m + 1 needs a drawing with all fans
single. Two rows that lie in different fans at the special vertex are cut and reassembled
into three rows. Every old square is kept, a few new ones are added, and the bookkeeping
shows that the two fans join while every other fan stays single. A long stretch of one
row has to be shared out between two of the new rows; this is done four symbols at a
time by a rule that provably leaves the fans at those symbols alone.

**More rows.** Gluing the drawing to Ringel's drawing of $`K_{4,s}`$ along one vertex of
each (the "diamond sum", a standard step going back to Bouchet) adds two rows and
exactly the right number of handles. So l = m and l = m + 1 give every l ≥ m. In the
integer case, l = m + 1 comes from l = m by gluing $`K_{3,s}`$ in the same way.

## How it was checked

**There is no machine check.** Lean's library Mathlib has no definition of the genus of
a graph and no theory of graphs drawn on surfaces, and building them would cost far more
than this result is worth at present. So this is a proof on paper, and a proof on paper
can read well and still have a hole in it. What was done instead:

1. **A review of the original proof.** A Claude session that had not written the proof
   read GPT-6.3 Astra's text line by line, trying to break it, and recomputed every
   table in it by hand. It compared the statement with the three printed versions quoted
   above. It found no hole.
2. **The constructions rebuilt from the text.** Programs were written from the words of
   the original proof alone, without sight of Astra's programs. They rebuilt every
   construction and found each claim true in every case tried (for example all 436
   pairs of odd numbers 3 ≤ n ≤ m ≤ 61 with k ≠ 1, and every odd m from 11 to 61 with
   k = 1).
3. **The embeddings verified independently.** Two more programs that share no code (one
   in Python, one in C), written from a specification, took the rotation systems
   produced by Astra's generator and checked for each that the graph is exactly
   $`K_{l,m,n}`$, traced its faces and computed the genus. For every pair of odd numbers
   n ≤ m ≤ 75 and l = m, …, m + 5 (4,446 embeddings, 4,218 of them with n ≥ 3), and for
   320 random larger ones up to $`K_{159,151,139}`$, the genus is White's number.
4. **A fresh text, read again.** [`PROOF.md`](PROOF.md) on this page was then written
   from scratch by one Claude agent and read line by line by the reviewing session,
   which recomputed its tables by hand (the eleven windows and nine pairs of section 3,
   the tables of visits and chains of section 5, the six small maps).
5. **The programs on this page.** [`scripts/construct.py`](scripts/construct.py) builds
   the embeddings as `PROOF.md` describes them; [`scripts/check.py`](scripts/check.py)
   verifies an embedding and shares no code with it;
   [`scripts/run_tests.py`](scripts/run_tests.py) tests the lemmas one by one and the
   final genus. The saved run ([`scripts/output/run_tests.txt`](scripts/output/run_tests.txt))
   covers every pair of odd numbers 3 ≤ n ≤ m ≤ 51 with l = m, …, m + 5: 18 tests,
   910,884 checks, none failed. A longer run up to m = 75
   ([`scripts/output/run_tests_large.txt`](scripts/output/run_tests_large.txt)) made
   3,966,799 checks, none failed. To see that the tests can fail, ten deliberate errors
   were put into a copy of the construction: eight were caught, and the other two
   changed nothing that matters (a renamed label, and a check that is redundant).

**What this does not give.** The programs test finitely many cases; the statement for
all sizes rests on the written proof. The proof was found, reviewed and written out
again by AI models, and the review and the rewriting were done by models of one family.
No mathematician has read the proof. Three statements are taken from the literature (the
correspondence between rotation systems and drawings, Ringel's theorem, and the diamond
sum, whose short proof is included); `PROOF.md`, section 9, lists them.

To run the programs (Python 3, no packages needed):

```bash
cd conjectures/white_genus/scripts
python3 run_tests.py                      # about a minute
python3 construct.py 12 9 5 > k.json      # one embedding, here of K_{12,9,5}
python3 check.py k.json                   # prints its genus and White's number
```

## Is it new?

**Partly anticipated.** The theorem as a whole was found nowhere, but part of it was
published first, and most of it was announced, without proof, by the specialists.

The search (11 and 12 December 2026) covered zbMATH Open and OpenAlex, with the lists of
works citing the main papers on the problem; arXiv; MathOverflow; GitHub; Zenodo; the
public collections of machine-found proofs and the registries listed in
[docs/prior-art.md](../../docs/prior-art.md); and the pages of the authors who have
worked on the problem. Nobody was found to have proved White's conjecture, and no proof
or construction for the range below was found anywhere.

**Already in print.**

- *l ≥ m + n.* M. N. Ellingham and C. Stephens, "The orientable genus of some joins of
  complete graphs with large edgeless graphs", Discrete Math. 309 (2009) 1190–1198,
  Corollary 3.2: if G is a simple graph on an even number k of vertices and l ≥ k, then
  the graph obtained from G by adding l new vertices joined to all of G has the genus of
  $`K_{l,k}`$. With G = $`K_{m,n}`$ and m + n even this is White's formula for every
  l ≥ m + n. The later papers on White's conjecture that we read (Kurauskas 2017, Wan
  2023, Pulgam and Malavadkar 2026) do not draw this consequence, and our own first
  search missed it too. Read here in the authors' preprint of 2005.
- *m = n.* $`K_{l,n,n}`$ for all l ≥ n (Craft; Kawarabayashi, Stephens and Zha, 2004;
  Shao and Liu, 2010), as reported by Kurauskas and in Wan's survey.
- *l = m + n − 1, for special values of m + n.* When m + n is 10, 18, 34, 66, 78, 130, …
  (the numbers 2^p + 2 with p ≥ 3, and a related family), the same kind of theorem is in
  print already for l ≥ m + n − 1: Ellingham and Stephens (2009), Corollary 4.6, and
  M. N. Ellingham and J. Z. Schroeder, J. Graph Theory 77 (2014) 219–236, Corollary 5.7
  (both read in the authors' preprints). This covers for example $`K_{9,7,3}`$ and
  $`K_{17,15,3}`$.
- *Small cases.* l ≤ 5 (Ellingham, Stephens and Zha, 2005), and $`K_{7,5,3}`$, which
  follows from $`K_{5,5,3}`$ by the gluing step that all these papers use.
- *Genus at most 2.* H. Su and G. Tang, "The genus of complete multipartite graphs",
  Discrete Math. Algorithms Appl. 18 (2026), no. 5, article 2550075 (online since May
  2025), determine all complete multipartite graphs of orientable genus 0, 1 and 2. That
  touches the theorem here in two graphs only, $`K_{3,3,3}`$ (genus 1) and $`K_{4,3,3}`$
  (genus 2), both among the cases above: every other graph of the theorem has genus at
  least 3, and every graph in the range below has genus at least 5. Read here by its
  abstract only.

**New in print, as far as searched.** The range

```math
m\le l\le m+n-1,\qquad m>n\ge 3,\quad m,n\ \text{odd},
```

apart from the cases just listed. The smallest graphs in it are $`K_{6,5,3}`$,
$`K_{7,7,3}`$, $`K_{8,7,3}`$ and $`K_{7,7,5}`$. This is what was missing for "White's
formula holds whenever m and n are both odd".

**Announced, but never published.** This matters, and a reader should weigh it.
Ellingham, Stephens and Zha wrote in the 2003 preprint of their paper on the
nonorientable genus that they could prove the orientable conjecture in eight of the
sixteen classes of (m, n) modulo 4, among them (1, 1) and (3, 3). A preprint of
Ellingham and Stephens dated 3 September 2004 says, about work with Zha: "We have
results for all but very small n in five other cases: (1, 1) for n ≥ 5, (0, 3) and
(1, 3) for n ≥ 7, and (0, 1) and (3, 1) for n ≥ 9." So all four classes with m and n odd
were announced, two of them only for n not too small. No proof of these announcements
has appeared in the twenty-two years since; Kurauskas wrote in 2016 that "no proofs have
appeared", and we found none on the authors' pages. So the specialists very probably
knew how to do most of what is proved here, by other methods, and did not publish it.
The proof on this page is the only written one we know of.

**Computed cases.** A table of the genus of 3,663 complete tripartite graphs, each
computed separately by a search program, was posted on
[A. Ulrigg's website](https://austinulrigg.com) on 9 and 10 December 2026. It contains
some small graphs from the new range (for example $`K_{6,5,3}`$), all agreeing with
White's formula, and gives no general construction for them.

**What could not be read.** Several hosts refuse the machines used here, so these texts
were seen only through abstracts, reviews and later papers that describe them:
Kawarabayashi, Stephens and Zha, "Orientable and nonorientable genera for some complete
tripartite graphs", SIAM J. Discrete Math. 18 (2004); Craft's thesis (1991) and paper
(1998) on the genus of joins; Hartsfield and Ringel's paper of 1990; White's thesis; the
paper of Su and Tang (2026) beyond its abstract; and the journal versions of the papers
read in preprint. The later literature describes the
first two as covering other families (equal smaller parts, one part twice another, a
large largest part), and Kurauskas (2017), Wan (2023) and Pulgam and Malavadkar (2026)
all list the conjecture as open with no mention of the range above. But if one of these
texts does contain that range, the new part of this page is not new. This is the stated
doubt on the front page.

## Files

| File | What it is |
|---|---|
| [`PROOF.md`](PROOF.md) | The written proof, complete, with the three statements taken from the literature listed in its section 9 |
| [`scripts/construct.py`](scripts/construct.py) | Builds the embedding of $`K_{l,m,n}`$ described in `PROOF.md`, for any l ≥ m ≥ n ≥ 3 with m, n odd |
| [`scripts/check.py`](scripts/check.py) | Verifies an embedding: the graph is exactly $`K_{l,m,n}`$, faces traced, genus computed. Shares no code with `construct.py` |
| [`scripts/run_tests.py`](scripts/run_tests.py) | Tests the lemmas of `PROOF.md` and the final genus over a range of sizes |
| [`scripts/small_cases.json`](scripts/small_cases.json) | The six small embeddings of `PROOF.md`, section 6, found by GPT-6.3 Astra |
| [`scripts/output/`](scripts/output/) | The saved output of the two test runs quoted above |
| [`scripts/README.md`](scripts/README.md) | What each program does and how to run it |
| `result.json` | The data behind this result's row on the front page |

There is no `Statement.lean` and no `Proof.lean`: nothing here is checked in Lean.
