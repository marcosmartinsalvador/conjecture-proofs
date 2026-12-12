# The thickness of complete bipartite graphs: the formula of Beineke, Harary and Moon holds for every size

**Proved on paper, not machine-checked; a Lean version is in progress.** The thickness of a
graph is the smallest number of planar graphs into which its edges can be split. In 1964
L. W. Beineke, F. Harary and J. W. Moon found the thickness of the complete bipartite graph
$`K_{m,n}`$ for most sizes: it is ⌈mn / (2(m + n − 2))⌉. They left open a thin family of
sizes with m and n both odd, and whether the formula holds there too has been asked ever
since. This page proves it: **the formula holds for every m and n**. Two families of the
open sizes and eleven small ones had been settled before by others (see
[is it new?](#is-it-new)). The proof was found by OpenAI's GPT-6.3 Astra, then reviewed with
Claude. No proof assistant has checked it yet: it is a written proof of about six pages,
read line by line by a session that did not write it, and tested by the programs in
[`generator/`](generator/) and [`checkers/`](checkers/). No mathematician has read it.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [how it was checked](#how-it-was-checked) · [is it new?](#is-it-new)

| | |
|---|---|
| Kind | Full resolution: the conjecture as printed |
| Outcome | Proved: for all positive integers m, n with m + n ≥ 3, the thickness of $`K_{m,n}`$ is ⌈mn / (2(m + n − 2))⌉ |
| Source | L. W. Beineke, F. Harary, J. W. Moon, "On the thickness of the complete bipartite graph", Proc. Cambridge Philos. Soc. 60 (1964) 1–5 (the formula and the sizes left open); stated as a conjecture by E. Mäkinen and T. Poranen, "An annotated bibliography on the thickness, outerthickness, and arboricity of a graph", Missouri J. Math. Sci. 24 (2012), Conjecture 5.1, and by S. Hu and Y. Chen, Acta Math. Appl. Sin. Engl. Ser. 40 (2024) 1001–1014 |
| Machine check | **None yet.** A Lean version is in progress. See [how it was checked](#how-it-was-checked) |
| Review | The proof was found by GPT-6.3 Astra and reviewed with Claude, in a session that read all of it line by line on 12 December 2026 and found no hole; the construction was rebuilt from the text by a separate program, and the arithmetic steps of the proof were tested for every case up to k = 400 |
| New? | The formula for every size: no proof found anywhere. Most sizes were settled in 1964 and some of the rest later: partly anticipated. See [is it new?](#is-it-new) |

## Overview

A graph is *planar* if it can be drawn in the plane with no two edges crossing. The
*thickness* of a graph is the smallest number of planar graphs, on the same vertices, whose
edges together are exactly the edges of the graph. It was introduced by W. T. Tutte in 1963,
and it matters wherever a network has to be laid out in layers without crossings, as on a
printed circuit board. Finding the thickness of a given graph is hard in general, and exact
values are known for few families.

The *complete bipartite graph* $`K_{m,n}`$ has m vertices on one side, n on the other, and
an edge between every vertex of one side and every vertex of the other. A planar graph of
this kind on m + n vertices has at most 2(m + n − 2) edges (Euler's formula), so $`K_{m,n}`$,
which has mn edges, needs at least ⌈mn / (2(m + n − 2))⌉ planar layers. In 1964 Beineke,
Harary and Moon showed that this many layers suffice, except possibly when m ≤ n are both odd
and n has a special form in terms of m (for each m there are fewer than m/2 such n). The
first size of that form is $`K_{13,17}`$, which they settled separately; the smallest size
they left open was $`K_{17,21}`$.

Those sizes stayed open. J. L. Gross and F. Harary listed the thickness of $`K_{m,n}`$ for
all m, n as a problem in 1980. T. Poranen and E. Mäkinen reported layers found by computer
search for the open sizes with m < 30 (2005), and their bibliography of the subject states
the formula for all sizes as a conjecture. S. Hu and Y. Chen proved it for n = m + 4 (2018)
and n = m + 8 (2024), and called the general statement "the long-standing conjecture".

**This page proves the conjecture**: for all positive m and n (other than m = n = 1, where
the formula makes no sense), the thickness of $`K_{m,n}`$ is ⌈mn / (2(m + n − 2))⌉. The proof
is one construction that works for every size, the sizes of 1964 included; it does not use
the earlier constructions.

**What a reader should weigh.** This is a proof on paper, found and reviewed by AI models.
It is short for a problem that has been open since 1964, and a short proof of an old problem
deserves more suspicion, not less. Against that: every step is elementary, the review redid
each computation, and programs written from the text alone rebuilt the layers for thousands
of sizes, among them every open size with smaller side up to 200, and tested each
arithmetic step of the proof in every case up to k = 400. A Lean version is in progress;
until it exists, nothing here is machine-checked.

**Who did what.** The proof was found by OpenAI's GPT-6.3 Astra, then reviewed with Claude.
In more detail: GPT-6.3 Astra found the construction and wrote the proof and the programs in
[`generator/`](generator/) on 12 December 2026, working in the same project as the Claude
sessions behind the other results in this repository. A Claude session then treated it as it
would any other candidate: it read the proof line by line, had the construction rebuilt by a
program written from the text without sight of Astra's programs, and repeated the search for
earlier work. [`PROOF.md`](PROOF.md) is Astra's text with the few corrections of the review,
listed at its end; this page and the programs in [`checkers/`](checkers/) were written with
Claude.

## The statement as printed

E. Mäkinen and T. Poranen, "An annotated bibliography on the thickness, outerthickness, and
arboricity of a graph", report D-2009-3, University of Tampere (2009), Section 5; journal
version Missouri J. Math. Sci. 24 (2012) 76–87:

> **Conjecture 5.1.** The claim of Theorem 2.4 holds for all complete bipartite graphs.

Their Theorem 2.4 is the theorem of Beineke, Harary and Moon: the thickness of $`K_{m,n}`$ is
⌈mn / (2(m + n − 2))⌉, except possibly when m and n are both odd, m ≤ n, and n equals
⌊2k(m − 2)/(m − 2k)⌋ for some integer k.

S. Hu and Y. Chen, "The thickness of some complete bipartite and tripartite graphs", Acta
Math. Appl. Sin. Engl. Ser. 40 (2024) 1001–1014
([doi:10.1007/s10255-024-1128-1](https://doi.org/10.1007/s10255-024-1128-1)), abstract:

> The results here support the long-standing conjecture that the thickness of K_{m,n} is
> ⌈mn/(2(m+n−2))⌉ for any positive integers m, n.

The same question is Problem 4.1 of J. L. Gross and F. Harary, "Some problems in topological
graph theory", J. Graph Theory 4 (1980) 253–263, as Hu and Chen print it in their paper of
2018: "Find the thickness of K_{m,n} for all m, n."

The definition, in other words than the papers'. The thickness of a graph G is the least t
for which the edge set of G is the union of the edge sets of t planar graphs on the vertices
of G.

## What is proved

**Theorem** ([`PROOF.md`](PROOF.md)). Let m and n be positive integers with m + n ≥ 3. Then
the thickness of the complete bipartite graph $`K_{m,n}`$ is ⌈mn / (2(m + n − 2))⌉.

Reading choices:

- **The size $`K_{1,1}`$.** The papers state the formula "for any positive integers m, n".
  For m = n = 1 it divides by zero; the graph is a single edge and has thickness 1. The
  theorem covers every other size.
- **Union or partition.** Some texts ask for planar graphs whose edge sets partition the
  edges, others for planar graphs whose union is the graph. The two give the same number,
  since an edge that appears twice can be deleted from one layer.
- **All sizes, not only the open ones.** The proof builds the layers for every m and n. It
  takes from the literature only the lower bound, which is Euler's formula.

**The open sizes, concretely.** Write k for the number in the formula, m = 2k + a and
n = 2k + b. The sizes left open in 1964 are exactly those with a and b both odd and
0 < 4k(k − 1) − ab < a. The first few are (13, 17), (17, 21), (19, 29), (19, 47), (21, 25),
(23, 75), (25, 29), (25, 59). There are 221 of them with m ≤ 100 and 1,029 with m ≤ 200.

## Idea of the proof

The full argument is in [`PROOF.md`](PROOF.md). Here is its shape. Call the m vertices of
the smaller side *rows* and the others *columns*, and let k be the number in the formula.

**Hubs.** If m ≤ 2k, give each layer two rows with all their edges; two rows and all the
columns form a planar graph. Otherwise there are a = m − 2k extra rows. Still give each layer
two rows of its own, its *hubs*. Put the columns on the equator of a sphere and one hub at
each pole, joined to almost all columns.

**Runs for the extra rows.** An extra row can be drawn inside a hub's hemisphere if the hub
gives up a run of consecutive columns: the hub keeps the two ends of the run, the extra row
sits between those two spokes and is joined to the whole run. Every row that has nothing
else to do in a layer (the hubs of the other layers, and the extra rows without a run) is
drawn on the equator between two neighbouring columns and joined to those two. So in each
layer a row gets a run, or a pair of neighbours. A hub gets back the columns it gave up as
pairs of neighbours, one pair in each of the other k − 1 layers; this is why each hub gives
up exactly 2k − 2 columns.

**The schedule.** Counting edges shows that there is almost no room: all the layers together
have fewer spare edges than there are extra rows. The proof lays the 2k hubs' allowances of
2k − 2 columns end to end on a line and cuts the same line into one share for each extra
row. Where a share meets a hub's allowance, that row gets a run from that hub. Each extra
row then walks once round the circle of columns, taking its runs and pairs one after the
other, so it meets every column. A hub serves one extra row or two; when two, their runs
meet at the point where one row's walk ends and the next begins.

**The odd sizes.** A hub can take back its columns as pairs of neighbours only if each run
gave up an even number. When the sizes are odd, some hubs split their allowance into two odd
parts, and then one column at the end of one run and one at the start of the next are left
over, with one column between them. This is where the earlier constructions stop. The proof
arranges the walks so that the column in between is the same for every such hub, column 0.
In one single layer it then moves column 0 to another place on the circle. In that layer the
two leftover columns are neighbours, and every hub with this problem takes them as its pair
there, all through the same gap. The rest of the proof checks that moving column 0 breaks
nothing else in that layer: its own two runs avoid the place, and every other row still has
a pair that survives the move.

**One extra row.** When a = 1 the proof uses a different, simpler drawing with three rows
in the middle of each layer.

## How it was checked

**There is no machine check yet.** A Lean version of the proof is in progress. Until it is
finished and accepted by the checker of this repository, this is a proof on paper, and a
proof on paper can read well and still have a hole in it. What was done instead:

1. **A review of every step.** A Claude session that had not written the proof read
   GPT-6.3 Astra's text line by line, trying to break it, and redid each computation in it.
   It compared the statement with the printed versions quoted above, and wrote out the four
   layers of $`K_{13,17}`$ by hand from the text. It found no hole. It found one harmless
   slip (a gap between two columns counted as lost in the changed layer although it is not),
   which is noted at the end of [`PROOF.md`](PROOF.md) with the other changes to the text.
2. **The construction rebuilt from the text.** A program written from the words of the
   proof, without sight of Astra's programs
   ([`checkers/independent_check.py`](checkers/independent_check.py)), builds every layer
   as the proof describes it (hubs, runs, pairs, the changed order in one layer), checks
   that description against the drawing rule of the proof, and then checks that the layers
   are as many as the formula says, that together they contain every edge exactly once
   after the deletions the proof makes, and that each layer is planar according to two
   libraries that share no code (NetworkX, and the `planarity` package, a C implementation
   of Boyer and Myrvold's algorithm). It passed on every size tried:
   - all sizes with m ≤ n ≤ 40, and with the sides swapped up to 15
     ([924 sizes](checkers/output/small.txt));
   - every size of the special form of 1964 with m ≤ 90, whatever the parities
     ([968 sizes](checkers/output/boundary.txt)), and the sizes one and two columns below
     them for m ≤ 60 ([840 sizes](checkers/output/below.txt));
   - **every size left open in 1964 with m ≤ 200**: 1,029 sizes and 51,154 layers, in
     two runs ([m ≤ 150](checkers/output/exceptional150.txt),
     [m from 151 to 200](checkers/output/exceptional151_200.txt)).
3. **The arithmetic steps, case by case.** A second program
   ([`checkers/lemma_check.py`](checkers/lemma_check.py)) tests each numerical claim of
   Sections 1, 3, 4 and 5 of the proof on its own, for every k from 2 to 400 and every
   number a of extra rows: 159,201 cases, 72,676 of them of the odd kind that needs the
   changed layer. Among the claims: no extra row is needed twice in one layer; the two runs
   in a hemisphere meet exactly as the proof says; the two leftover columns are always the
   neighbours of column 0; the runs of the changed layer avoid the moved column; every row
   that needs a pair in the changed layer has one. [No claim failed](checkers/output/lemma.txt).
4. **Deliberate errors are caught.** Changing the construction on purpose (the wrong table
   of layers, all walks from the same column, no changed layer, the last row's runs in the
   other order) makes the checks fail.
5. **Astra's programs, run again.** [`generator/construct.py`](generator/construct.py)
   prints the layers of any $`K_{m,n}`$ together with a drawing of each;
   [`generator/verify.py`](generator/verify.py) checks the drawings by counting faces, and
   [`generator/direct.py`](generator/direct.py) checks planarity with NetworkX instead. The
   five sweeps listed in Section 7 of `PROOF.md` were run again in the review and gave the
   same totals, among them all 1,029 sizes left open in 1964 with m ≤ 200 (51,154 layers).

**What this does not give.** The programs test finitely many sizes; the statement for all
sizes rests on the written proof. The proof was found and reviewed by AI models, the review
by models of one family, and the line-by-line reading was done by a single session. No
mathematician has read the proof. It is a short proof of a problem that has been open for
sixty years, and a written proof can still hide a gap after such a review.

To run the programs (Python 3.10 or later; the checkers need the packages `networkx` and
`planarity`, the generator needs `networkx` only for `direct.py`):

```bash
cd conjectures/bipartite_thickness/generator
python3 construct.py 19 29 | python3 verify.py 19 29     # the layers of K_{19,29}, checked
python3 test.py exceptions 200                           # every size left open in 1964, m <= 200

cd ../checkers
python3 independent_check.py pair 19 29
python3 independent_check.py exceptional 200          # about ten minutes on four cores
python3 lemma_check.py 2 400
```

## Is it new?

**The formula for every size: no proof was found anywhere. Part of the statement was
already in print, so the grade is "partly anticipated".**

**Already in print.**

- **Most sizes (1964).** Beineke, Harary and Moon proved the formula for every size with m or
  n even and for every size with both odd that is not of their special form; by T. Poranen's
  thesis they also settled $`K_{13,17}`$. We could not read the 1964 paper; its theorem is
  taken here as S. Hu and Y. Chen print it in 2018 (Theorem 1.1), which agrees with Mäkinen
  and Poranen's Theorem 2.4 up to a misprint there. The sizes with m = n were also found by
  I. Shirakawa, H. Takahashi and H. Ozaki (SIAM J. Appl. Math. 16 (1968) 408–416).
- **Two families of the open sizes.** S. Hu and Y. Chen, "A note on the thickness of some
  complete bipartite graphs", Ars Math. Contemp. 14 (2018) 329–344: n = m + 4, which includes
  $`K_{17,21}`$, the smallest size left open in 1964. S. Hu and Y. Chen (2024, cited above):
  n = m + 8. Their paper of 2018 asks for the other differences as Problems 3.1 and 3.2.
- **Eleven small sizes, by computer.** T. Poranen's thesis ("Approximation Algorithms for
  Some Topological Invariants of Graphs", University of Tampere, 2004) and T. Poranen and
  E. Mäkinen, "Remarks on the thickness and outerthickness of a graph", Comput. Math. Appl.
  50 (2005) 249–254, report layers found by a search program for the eleven sizes of the
  special form with m < 30: (13, 17), (17, 21), (19, 29), (19, 47), (21, 25), (23, 75),
  (25, 29), (25, 59), (27, 71), (29, 33) and (29, 129). Only the layers of $`K_{19,29}`$ are
  printed, in the thesis.

**New, as far as searched.** Every other size left open in 1964: all the sizes of the
special form with m ≥ 31 and n − m different from 4 and 8, which is all but a thin part of
them (of the 1,029 with m ≤ 200, more than 900). The smallest are $`K_{33,47}`$ (fewest
vertices) and $`K_{31,99}`$ (smallest m). Also new, as far as we found, is a single
construction with a proof that covers every size at once.

**The method.** The pieces are classical: a vertex joined to a whole row of vertices of the
other side, and vertices of degree two placed in quadrangles, are the building blocks of Hu
and Chen's papers, and runs of consecutive vertices appear in the construction of 1964 as a
bachelor's thesis of 2026 describes it (Varis, "Graafin paksuus", Aalto University). What we did
not find anywhere: two hubs a layer on a circle of the larger side, each hub giving up runs
and taking its columns back as pairs in the other layers, with one schedule for all sizes
and one changed layer for the odd ones. Four texts that might contain something closer
could not be read (see below).

**What was searched** (12 December 2026). zbMATH Open (titles, the class 05C10, every paper
citing the 1964 paper and Hu and Chen's two); OpenAlex (the papers citing those and Poranen
and Mäkinen's); arXiv (all dates, and the combinatorics listings of the last four weeks);
Crossref, Semantic Scholar and Zenodo; GitHub (repositories, code, issues, pull requests and
commits); the public collections and registries of machine-found proofs listed in
[docs/prior-art.md](../../docs/prior-art.md), and several newer ones; MathOverflow and
Mathematics Stack Exchange; the web. Nothing claims the formula for all sizes, or any open
size beyond those listed above, and nobody was seen working on it. Several groups are at
work on neighbouring problems (the Earth–Moon problem, crossing numbers of complete
bipartite graphs, the thickness of complete graphs).

**What could not be read.** The paper of 1964 (abstract only); L. W. Beineke's chapter
"Complete bipartite graphs: decomposition into planar subgraphs" (in *A Seminar on Graph
Theory*, 1967); the body of Hu and Chen's paper of 2024 (abstract only); Poranen and
Mäkinen's paper of 2005 (known here through the thesis and the bibliography). Google
Scholar and MathSciNet were not available. If one of these texts holds more than later
papers say, the list of what is new above would shrink; the theorem would not change.

## Files

- [`PROOF.md`](PROOF.md): the written proof (GPT-6.3 Astra's text; the review's changes are
  listed at its end).
- [`generator/`](generator/): Astra's programs, unchanged. `construct.py` prints the layers
  of any $`K_{m,n}`$, each with its drawing (the cyclic order of the edges at every vertex);
  `verify.py` checks such a list of layers (every edge once, the right number of layers,
  each drawing planar by counting faces); `direct.py` checks planarity with the NetworkX
  library instead; `test.py` runs them over ranges of sizes.
- [`checkers/`](checkers/): the programs of the review and their outputs.
- `result.json`: the data behind this result's row on the front page.
