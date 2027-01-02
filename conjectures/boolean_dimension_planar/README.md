# Planar posets have bounded Boolean dimension

**Theorem.** Every finite poset with a planar cover graph has Boolean dimension at most 3922. And planar digraphs with n vertices have reachability labels of O(log n) bits, with one rule that reads all of them.

**The whole theorem is checked in Lean, with no hypotheses.** So the answer to the question of Nešetřil and Pudlák (1989) is yes, and so are the answers to Problems A and C of Blake, Micek and Trotter. They had proved the case of a unique minimal element; it was also known for bounded treewidth, and in a few other cases. The best labels known had O(log² n) bits (Thorup 2004). The best constant stays open. Proved with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [written proof](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [machine check](#machine-check)

**Archived copy.** Zenodo, version 1 of 1 January 2027: [doi:10.5281/zenodo.25907612](https://doi.org/10.5281/zenodo.25907612). This page is the current version.

**How to cite.** Marcos Martín Salvador, "Planar posets have bounded Boolean dimension", conjecture-proofs, 1 January 2027, [doi:10.5281/zenodo.25907612](https://doi.org/10.5281/zenodo.25907612).

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Yes, the Boolean dimension is bounded |
| Source | [H. S. Blake, P. Micek and W. T. Trotter, "Boolean dimension and dim-boundedness: Planar cover graph with a zero", arXiv:2206.06942](https://arxiv.org/abs/2206.06942), Problems A and C; asked first by J. Nešetřil and P. Pudlák, "A note on Boolean dimension of posets" (1989) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 10,500 lines of Lean in 46 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by another instance of Claude, which did not write it (2 January 2027) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take a map of one-way streets that do not cross, with no way to drive in a circle. Say that x comes before y if you can drive from x to y. Is there a quick way to tell, for any two places, whether this is so?

Here is one. Write all places in a list, in some order, and do this for a few lists. For two places x and y look up, in each list, which of the two comes first. The answers are a few bits, and a fixed rule turns them into "yes" or "no". The smallest number of lists that works is called the *Boolean dimension*. For streets that may cross it can be as large as one likes. Nešetřil and Pudlák asked in 1989 whether a fixed number of lists is enough for all flat maps. It is.

The number in the proof, 3922, is far from the truth. It could be made smaller with more care, but we did not try.

**What it gives for networks.** Give each corner of the map its places in the lists as a label. Then two labels are enough to tell whether one corner can be reached from the other, and with n corners a label has only O(log n) bits. That is the best possible order. This holds for maps with circular drives too.

**What is not proved.** What the best constant is, or that it is small. The labels are short only for very large maps, as the constant in O(log n) is huge. Nothing is claimed about the time to compute or to read them.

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

The *cover graph* of a finite poset joins x and y if x < y and nothing lies between them. [`Statement.lean`](Statement.lean) defines three things and states two theorems.

- `Planar G`: the vertices of the digraph G can be placed at different points of the plane such that the straight segments of two different edges meet at most in common ends. By the theorem of Wagner and Fáry every planar graph has such a drawing, so straight segments are no restriction. This theorem is not in the Lean files; it is needed only to read the statement.
- `BooleanDimensionLE α d`: there are d linear orders on α and a function Φ of d truth values such that, for all x ≠ y, x < y holds exactly when Φ gives "true" for the d answers to "does x come before y in the i-th order?". The orders need not respect the poset, and Φ may depend on it. (The source asks for the same with ≤, and for x = y too. For d ≥ 2 that is equivalent.)
- **`BoundedBy 3922`**: every finite poset whose cover graph is planar has Boolean dimension at most 3922. This is Problem A. A poset with a planar diagram has a planar cover graph, so it contains the question of 1989.
- **`LogLabels`**: there are a constant C and one rule D such that the vertices of every planar digraph with n vertices can be given labels of at most C(log₂ n + 1) bits, and D tells from the labels of u and v alone whether u reaches v. Directed cycles are allowed. This is Problem C.

[`Facts.lean`](Facts.lean) has two tests of the definitions: no constant is enough for all finite posets, and chains of every length have a planar cover graph.

## Idea of the proof

Say that a question *costs k* if k comparisons of numbers, one number for each place and comparison, and a rule for the answers decide it. The plan is to cut the question into a fixed number of questions of bounded cost. [`PROOF.md`](PROOF.md) has all details, in the order of the Lean files.

**1. Layers.** Cut the poset into layers, alternately up and down, starting from one minimal element in each component. Only two questions are left: inside one layer, and from one layer to the layer before. In both, the edges can be turned such that one new vertex reaches everything, without crossings.

**2. One source.** If one vertex x₀ reaches everything, search the graph from x₀ depth first, once always trying the left edge first and once the right. Most pairs are decided by the order of the two searches. The pairs left over are sorted by how often both searches enter a vertex from different sides, and then the first vertex that each place reaches in the two searches decides. This costs 20. It is a new proof of the theorem of Blake, Micek and Trotter, who have the better constant 10.

**3. From one layer to the layer before.** Let B be the part that x₀ reaches first, and A the rest. Does a path from B to a in A start above b in B? Either it starts above b in one of the two search trees, or one of three vertices that depend only on a reaches b. The second is the case of one source again.

**4. Arcs over a line.** Cut the plane open along a search tree of B. The edges from B to A become points on a line, and every such point has an *arm*, an interval on the line. Arms are nested or disjoint. The question becomes: is b under an arm of one of the points that reach a? The sets of points that reach the different a are not arbitrary, as paths do not cross. After splitting each set into three parts, a simple rule (AX) holds for them, and from there on only numbers are left.

**5. Colours.** Which arms disturb each other is a question about two families of intervals on a line, each without crossings. 54 colours are always enough to separate those that do. For one colour the answer is a comparison of two lists of numbers, as in a dictionary.

**6. Adding up.** Inside a layer the cost is 20 for each direction, from one layer to the next it is 954, and all layers can share their comparisons, as one may put copies of the map side by side. With the comparisons that tell the layers apart this makes 1961, and each comparison is given by two linear orders. For a digraph with cycles, first contract edges on cycles until none is left.

**No drawing is used after the first step.** In the Lean proof a plane map is a graph with the clockwise order of the edges at each vertex, and one property says that there are no crossings: if a set of edges is even at every vertex, the corners of the map can be coloured with two colours that change exactly at these edges. This is proved from the drawing with straight edges.

## Machine check

**The whole theorem is checked in Lean, with no hypotheses.** The checker ([`tools/check_lean.sh`](../../tools/check_lean.sh)) was run on 2 January 2027, in the repository where the work was done, on the Lean files that are copied here unchanged, and printed:

```
ACCEPTED  slug=boolean_dimension_planar  result : Claim  (Claim as defined in conjectures/boolean_dimension_planar/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 2eef465745a08ce4   proof sha256: 26910d02a4b2929c   files:Statement Search Claims Rule OneSource PMap Contract Words Tree Arc ArcB Map Curve Entry Mid Cover Contour Star Slots Forest Fam Layer Pieces Colour Ports Cost RightArms LeftArms Arms Family StarMap Four Glue Hub Draw DrawB DrawC DrawD Zero Layers Copies Orders Quot Labels Facts Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 9885a208779c78e5 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The run took about three minutes on a computer with 4 processors. (`REVIEW.md` in the last line is the review file of the repository where the work was done.) The output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement, made by reading [`Statement.lean`](Statement.lean) next to the source.

| Files | What they prove | [`PROOF.md`](PROOF.md) |
|---|---|---|
| [`Search.lean`](Search.lean), [`Claims.lean`](Claims.lean), [`Rule.lean`](Rule.lean), [`OneSource.lean`](OneSource.lean) | one source, for two search trees | part A |
| [`PMap.lean`](PMap.lean), [`Words.lean`](Words.lean), [`Tree.lean`](Tree.lean), [`Arc.lean`](Arc.lean), [`ArcB.lean`](ArcB.lean), [`Map.lean`](Map.lean) | plane maps and their search trees; one source, for maps | C4, part A |
| [`Slots.lean`](Slots.lean), [`Forest.lean`](Forest.lean), [`Fam.lean`](Fam.lean), [`Layer.lean`](Layer.lean), [`Pieces.lean`](Pieces.lean), [`Colour.lean`](Colour.lean) | the colouring lemma | part B |
| [`Ports.lean`](Ports.lean), [`Cost.lean`](Cost.lean), [`RightArms.lean`](RightArms.lean), [`LeftArms.lean`](LeftArms.lean), [`Arms.lean`](Arms.lean) | arcs over a line | C1 to C3 |
| [`Curve.lean`](Curve.lean), [`Entry.lean`](Entry.lean), [`Mid.lean`](Mid.lean), [`Cover.lean`](Cover.lean), [`Family.lean`](Family.lean) | closed curves, and the sets of points with the rule (AX) | C4, C5 |
| [`Four.lean`](Four.lean), [`Contour.lean`](Contour.lean), [`Star.lean`](Star.lean), [`StarMap.lean`](StarMap.lean), [`Glue.lean`](Glue.lean) | from one layer to the layer before | C6, C7 |
| [`Draw.lean`](Draw.lean), [`DrawB.lean`](DrawB.lean), [`DrawC.lean`](DrawC.lean), [`DrawD.lean`](DrawD.lean) | from a drawing to a map | D1 |
| [`Hub.lean`](Hub.lean), [`Zero.lean`](Zero.lean), [`Layers.lean`](Layers.lean), [`Copies.lean`](Copies.lean), [`Orders.lean`](Orders.lean) | layers, and the number of orders | D2 |
| [`Contract.lean`](Contract.lean), [`Quot.lean`](Quot.lean), [`Labels.lean`](Labels.lean) | digraphs with cycles, and labels | D3 |
| [`Facts.lean`](Facts.lean) | two tests of the definitions; not used in the proof | |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | |

**An earlier proof on paper.** On 1 January 2027 this page had a longer proof, not checked in Lean, with 17854 in place of 3922. It took the case of one minimal element from Blake, Micek and Trotter. It is kept in [`FIRST_PROOF.md`](FIRST_PROOF.md).

## Is it new?

**Fairly sure.** Searched on 22 December 2026, three times on 1 January 2027 and again on 2 January: arXiv and other literature databases, the web, GitHub, and the public catalogues of results found by machines. The papers that cite the source and all other hits that could matter were opened. None answers the question for all planar posets, or has labels of O(log n) bits for all planar digraphs.

What was known:

- a unique minimal element, or a unique maximal one: at most 10 (Blake, Micek, Trotter);
- cover graphs of bounded treewidth (Felsner, Mészáros, Micek 2020);
- the bound for a poset follows from the one for the blocks of its cover graph (Mészáros, Micek, Trotter 2019).

One public collection of Lean statements, [open-math-agents](https://github.com/lefttosolve2/open-math-agents), lists Problem C as open. On 2 January 2027 it had a reduction of it to two cases, similar to the first step here, and no proof of either.

One query to Zenodo, about reachability labels, got no answer. The paper of 1989 and Thorup's paper were not read; what is said about them here is taken from Blake, Micek and Trotter. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean) and the 44 other Lean files in the table above.
- [`PROOF.md`](PROOF.md): the written proof, in the order of the Lean files.
- [`FIRST_PROOF.md`](FIRST_PROOF.md): the first proof, on paper.
- [`code/`](code/): programs that tested both proofs on random examples before they were finished; `sh run_all.sh` runs each of them for 50 seconds (Python 3 with `networkx`). Those for the proof in Lean are in [`code/short_proof/`](code/short_proof/), those of the second reader of the first proof in [`code/second/`](code/second/), and what one such run printed is in [`code/out/`](code/out/).
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
