# Planar posets have bounded Boolean dimension

**Theorem.** There is a constant d such that every finite poset with a planar cover graph has Boolean dimension at most d. The proof gives d = 17854.

**This is proved on paper and not checked by Lean.** It uses one published theorem, of Blake, Micek and Trotter: with a unique minimal element, 10 is enough. So the answer to the question of Nešetřil and Pudlák (1989) is yes. It was known in that case, for bounded treewidth, and in a few others. It follows that every planar digraph with n vertices has reachability labels of O(log n) bits; the best known had O(log² n) bits (Thorup 2004). The best constant stays open. Proved with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [how it was checked](#how-it-was-checked) · [programs](code/)

**How to cite.** Marcos Martín Salvador, "Planar posets have bounded Boolean dimension", conjecture-proofs, 1 January 2027, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/boolean_dimension_planar>.

| | |
|---|---|
| Kind | Full resolution, on paper |
| Outcome | Yes, the Boolean dimension is bounded |
| Source | [H. S. Blake, P. Micek and W. T. Trotter, "Boolean dimension and dim-boundedness: Planar cover graph with a zero", arXiv:2206.06942](https://arxiv.org/abs/2206.06942), Problems A and C; asked first by J. Nešetřil and P. Pudlák, "A note on Boolean dimension of posets" (1989) |
| Machine check | **None in Lean.** Programs follow the proof step by step on random examples. See [how it was checked](#how-it-was-checked) |
| Review | Another instance of Claude, which did not write the proof, read it line by line twice and wrote its own test programs from the text (1 January 2027) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take a map of one-way streets that do not cross, with no way to drive in a circle. Say that x comes before y if you can drive from x to y. Is there a quick way to tell, for any two places, whether this is so?

Here is one. Write all places in a list, in some order, and do this for a few lists. For two places x and y look up, in each list, which of the two comes first. The answers are a few bits, and a fixed rule turns them into "yes" or "no". The smallest number of lists that works is called the *Boolean dimension*. For streets that may cross it can be as large as one likes. Nešetřil and Pudlák asked in 1989 whether a fixed number of lists is enough for all flat maps. It is.

The number in the proof, 17854, is far from the truth. It could be made much smaller with more care, but we did not try.

**What it gives for networks.** Give each corner of the map its places in the lists as a label. Then two labels are enough to tell whether one corner can be reached from the other, and with n corners a label has only O(log n) bits. That is the best possible order. This holds for maps with circular drives too.

**What is not proved.** What the best constant is, or that it is small.

## The statement as printed

Blake, Micek and Trotter, abstract:

> In 1989, Nešetřil and Pudlák posed the following challenging question: Do planar posets have bounded Boolean dimension?

Problem A of the same paper:

> Do posets that have planar cover graphs have bounded Boolean dimension?

with the footnote

> The original question was posed for posets with planar diagrams. We ask a slightly more general question to establish an immediate connection with reachability labelings.

Problem C:

> Do planar digraphs admit an O(log n)-bit reachability labeling scheme?

All three are answered yes.

## What is proved

The *cover graph* of a finite poset joins x and y if x < y and nothing lies between them. The *Boolean dimension* is the least d for which there are linear orders L₁, …, L_d on the elements and a function φ from {0,1}^d to {0,1} such that, for all x ≠ y, x < y holds exactly when φ gives 1 for the d bits "x comes before y in L_i". The orders need not respect the poset, and φ may depend on it.

- **Theorem.** If the cover graph is planar, then d = 17854 is enough. A poset with a planar diagram has a planar cover graph, so this contains the question of 1989.
- **Corollary.** The vertices of every planar digraph with n vertices, directed cycles allowed, can be given labels of O(log n) bits such that the labels of u and v alone tell whether u reaches v.

## Idea of the proof

Say that a question *costs k* if k linear orders and a rule for their bits answer it. The theorem of Blake, Micek and Trotter says that "x reaches y" costs 10 if the graph is planar and one vertex reaches everything. The plan is to cut the general question into a fixed number of questions of this kind.

**1. One source is enough, with something hanging below it.** Cut the poset into layers, alternately up and down, starting from one minimal element. Only neighbouring layers matter. It remains to treat planar graphs in which a vertex x₀ reaches a set B, and all other vertices, the set A, reach into B. Inside A and inside B the known theorem applies. What is left is: does a in A reach b in B?

**2. Two trees.** Search B from x₀ depth first, once always trying the left edge first and once the right. Suppose a reaches b. Then either a path from a enters B at a vertex above b in one of the two trees, or b is reached from one of four vertices that depend only on a (Lemma 2). The second case is covered by the known theorem.

**3. A line.** Cut the plane open along one of the trees. The tree becomes a horizontal line, with A in the half-plane above it. Each place where an edge from A arrives at the line has an *arm*, an interval on the line that starts there, and arms never cross. The question becomes: does a reach the start of an arm that contains b?

**4. Two drawings.** Split each vertex in such a way that edges arrive only from outside. This can be done from the left or from the right, and the two drawings together keep everything that matters (Lemma 5).

**5. Worlds.** In such a drawing the half-plane falls into nested regions, *worlds*, each bounded by two directed paths from one vertex. Cut all edges that lead to the left wall of a world. Then the vertices can be reached from new sources on the line, and every path from such a source runs to the right. Now draw the arms below the line, with a new source there. The result is planar with one source. A path in it could jump from arm to arm and arrive where it should not. This is avoided by giving the arms a fixed number of colours and drawing one colour at a time. On the other side, with the right walls cut, one colour is enough, after replacing each vertex by a short path.

**6. Colours.** Which arms disturb each other is a question about intervals on a line: two families of intervals, each without crossings, where the right interval of u crosses the left one of v. Lemma 11 says that 54 colours are always enough. Its proof cuts the intervals into layers by distance. In the one difficult part, the pieces of the line turn out to be the edges of a forest, and the depth in the forest, counted modulo 3, is the colour.

Adding up the costs gives 2(287 + 160 · 54) = 17854.

## How it was checked

**There is no machine check in Lean.** Lean's library has no drawings of graphs in the plane, and the theorem of Blake, Micek and Trotter is not in it either. What stands behind the proof is this:

- **A second reading.** An instance of Claude that did not write the proof read every line, trying to break it. The first time it found one wrong half-sentence, which nothing used, and six steps with a reason missing. All were repaired. The second time it found nothing but small wordings.
- **Programs that follow the proof.** They build random maps, carry out the steps, and compare the final answer with the truth: 127,894 drawings above a line, with 2,172,816 points, and 8,066 planar digraphs with 293,994 pairs. No failure.
- **Programs for the colouring lemma.** About 490,000 random families of intervals, and others grown to hit the difficult part, with more than ten million edges in it. No failure.
- **Separate programs by the second reader**, written from the text alone, with every drawing checked for crossings: 10,497 line forms, 6,685 posets, and about 90,000 families of intervals. No failure, and mistakes that were put in on purpose were found.

What was **not** checked: the proof of the theorem of Blake, Micek and Trotter. It is published in a refereed journal. The value 10 is in version 3 on arXiv; versions 1 and 2 have 13. Only the constant here depends on it. No program builds the linear orders themselves.

## Is it new?

**Fairly sure.** Searched on 22 December 2026 and three times on 1 January 2027: arXiv and other literature databases, the web, GitHub, and the public catalogues of results found by machines. The papers that cite the source and all other hits that could matter were opened. None answers the question for all planar posets, or has labels of O(log n) bits for all planar digraphs.

What was known:

- a unique minimal element, or a unique maximal one: at most 10 (Blake, Micek, Trotter);
- cover graphs of bounded treewidth (Felsner, Mészáros, Micek 2020);
- the bound for a poset follows from the one for the blocks of its cover graph (Mészáros, Micek, Trotter 2019).

One public collection of Lean statements, [open-math-agents](https://github.com/lefttosolve2/open-math-agents), lists Problem C as open. On 1 January 2027 it had a reduction of it to two cases, similar to the first step here, and no proof of either.

Two queries to Zenodo got no answer. The paper of 1989 and Thorup's paper were not read; what is said about them here is taken from Blake, Micek and Trotter. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`PROOF.md`](PROOF.md): the whole proof, and every result from the literature that it uses.
- [`code/`](code/): the programs; `sh run_all.sh` runs each of them for 50 seconds (Python 3 with `networkx`).
- [`code/second/`](code/second/): the programs of the second reader.
- [`code/out/`](code/out/): what one such run printed. `BAD {}` means no failure; `own54.py` and `grown.py` stop with an error if something fails.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
