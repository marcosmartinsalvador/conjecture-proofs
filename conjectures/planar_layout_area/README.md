# Every planar network with n nodes has a grid layout of area O(n log n) (a question of Leighton, 1981)

**Theorem.** There is a constant K such that every planar graph with n ≥ 2 nodes, all of degree at most 4, can be laid out on the square grid in a rectangle of area at most K·n·log₂ n. Nodes are grid points, wires run
along grid lines, and wires may cross but never share a piece of a line.

**The whole theorem is checked in Lean.** The best bound before was O(n log² n) (Leiserson 1980, Valiant 1981). Leighton showed in 1981 that some planar graphs need area of order n log n, and asked whether that is always
enough; it is problem 1 of Bhatt and Leighton (1984). So the order is now exact. K is enormous (above 10⁴⁰ in this proof), so this is a theorem about growth and not a recipe for chips. The proof was found with Claude, which also wrote the Lean version.

**Read:** [idea of the proof](#idea-of-the-proof) · [outline with the files](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Every planar network with n nodes has a grid layout of area O(n log n)", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/planar_layout_area>.

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved: area O(n log n) for every planar graph with n nodes and degrees at most 4. With Leighton's lower bound this is the right order |
| Source | S. N. Bhatt and F. T. Leighton, "A framework for solving VLSI graph layout problems", [J. Comput. System Sci. 28 (1984), 300–343](https://doi.org/10.1016/0022-0000(84)90071-0), section 9, problem 1; first asked in F. T. Leighton, "Layouts for the shuffle-exchange graph and lower bound techniques for VLSI", thesis, MIT/LCS/TR-274 (1982), pages 53 and 97 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 19,600 lines of Lean in 101 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the two source reports by a separate session that did not write it (24 December 2026). It says what the source asks |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A chip is a flat piece of silicon with processors on it and wires between them. In the model of C. D. Thompson (1980) the chip is a square grid: processors sit on grid points, wires run along the grid lines, and a horizontal wire may cross a
vertical one, but two wires never run along the same piece of a line. The price of a chip is its area. Given a network of n processors, how much area does it need?

A network is *planar* if it can be drawn in the plane without crossings. One might hope that such a network needs little more than n. In 1980 and 1981 Leiserson and Valiant showed that n log² n is enough, by cutting the network into halves again and again.
Leighton then found a planar network, the tree of meshes, that needs n log n. The gap of one factor log n stayed open, and the Handbook of Discrete and Computational Geometry (3rd edition, 2017) lists it as an open problem.

**This page closes the gap: n log n is always enough.**

Crossings are needed for this. Without them some planar networks need area of order n² (Valiant 1981).

A theorem of Leighton (thesis, Theorem 7-2) carries this over to networks that are not planar: if a network with n nodes, all of degree at most 4, can be drawn in the plane with c crossings, turn every crossing into a node. So it has a layout of area
O((c + n) log(c + n)). That step is not part of the Lean proof.

## The statement as printed

From section 9 of the report version of Bhatt and Leighton's paper (MIT/LCS/TR-305, 1983, page 41):

> 1. How much area is needed to lay out an N-node planar graph? The best universal upper bound is O(N log² N) [26, 45] while the best existential lower bound (for the tree of meshes) is Ω(N log N) [19, 20].

From the last page of Leighton's thesis:

> In particular, it would be of great interest to know whether or not every N-node planar graph can be laid out in O(N log N) area

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there is a natural number K such that for every n ≥ 2 and every planar simple graph G on n nodes, all of degree at most 4, there are W and H with W·H ≤ K·n·⌊log₂ n⌋ and a layout of G in the grid of width W and height H.

- **Planar.** Around each node the outgoing edges can be put in a cyclic order such that Euler's formula V − E + F = 2C holds, where F counts the faces that the orders give and C the connected parts. This is the usual combinatorial description of a
  drawing without crossings. Nodes without edges do not count.
- **Layout.** Different nodes are different grid points. The wire of an edge is a path along grid lines, without repeated points, from one end of the edge to the other, and it meets no other node. If two wires meet in a point that is not a common end, then one of them passes straight
  through it horizontally and the other one vertically.
- **Area.** The number of columns times the number of rows. Degree at most 4 is part of the model: a grid point has four neighbours.

[`Checks.lean`](Checks.lean) proves three small facts that would fail if the definitions were wrong: the complete graph on 4 nodes is planar, the one on 5 nodes is not, and two wires of a layout never share a piece of grid line.

Leighton's lower bound is not part of the Lean proof.

## Idea of the proof

**Where the old proof loses.** A planar graph can be cut into halves through O(√n) wires. The old layout puts the halves side by side, with a channel between them for the cut wires. Each of the log n rounds of cutting makes the side of the chip longer by a multiple of √n, so the side is √n·log n, and
the area n log² n. But a graph that is hard to cut at every scale is spread evenly, like a mesh, and a mesh should be copied to the chip as it is.

**1. A picture.** Send an electrical current through the graph, after a small change that gives each node three wires. By a theorem of Brooks, Smith, Stone and Tutte (1940) the network becomes a rectangle cut into rectangular tiles, one for each wire. Give a tile of height h the weight w = 1/h. The sum of w² over all cells
of the picture is O(n), and a line in the picture is crossed by O(1 + the sum of w along it) wires. The tiles can be exponentially small, so the picture can have exponentially many cells, and no later step may use their number.

**2. Even pictures.** Suppose that a square of the picture is cut into dyadic squares ("tiles") and that the area needed per unit of picture is nearly the same everywhere. Lay out the square as a quadrilateral with a slight kink in each side; cut it into four such quadrilaterals with exactly the areas that are needed;
and so on. The distortion of the shapes shrinks from one level to the next, and what the unevenness adds is bounded by a sum of variances, which telescopes. So the loss does **not** depend on the number of levels. This is where the factor log n is saved.

**3. Uneven pictures.** For a rectangle R with A cells let s be the sum of w, and m the sum of w² plus the number of nodes, and let L = log₂ n. The potential

```math
P(R)=\sqrt L\,\Bigl(m-\frac{s^2}{A}\Bigr)+s\sqrt{\frac mA}+\frac{8\,m\log_2(1+m)}{\sqrt L}
```

is at most a constant times √L·m, and it falls whenever R is cut into parts that are uneven, or all much smaller. In every rectangle, the places where the picture stops being even pay in this way for the loss of step 2.

**4. Dense spots.** The last term falls only if no part keeps nearly all of m. That can fail exponentially many times in a row, when the weight sits in smaller and smaller spots. Then the proof jumps straight to the spot where half of the weight is, and keeps everything that was cut off on the way as a single item, a "train" of rectangles, with a
reserve that pays for breaking it later.

By induction, a set of rectangles with total size N and G outgoing wires fits in area (λ√N + ΓG)² + λM·(sum of the potentials), where λ is a constant times √L. For the whole picture this is O(n log n).

[`PROOF.md`](PROOF.md) says which file holds each step.

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this
repository on 24 December 2026 (`tools/check_lean.sh planar_layout_area --trusted-ref main --require-sandbox`, 12 to 25
minutes on four processors), printed:

```
ACCEPTED  slug=planar_layout_area  result : Claim  (Claim as defined in conjectures/planar_layout_area/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: fbcea4bbe626fc5f   proof sha256: 9b6d9f88af9b2af8   files:Statement Basic Mesh Mesh2 Mesh3 Dya Region Area Track Ring Split Glue Cut Fits Shell Wrap Piece RingUp Leaf Quad Bend Frame FrameReg KidReg Canon Frame2 Frame3 Frame4 Scale World World2 Rect Halve Pieces Tree World3 World4 Rider Cont Bord Tre Rou Cells Line Fine Win Zone Pay Pot Pay2 Pay3 Pay4 Make Boxes Near Own Tasks Tasks2 Fall Fall2 Itm Loads Trees Stage Base Bag Half Cen Seq Seq2 Core Jump JumpP Ms TileNum TileBag TileNeed Bal NodeB NodeA Jit PayA Xs Wfin Wjump Wire Stp Stp2 Clm Const Gem Gem2 Tld Tld2 Tld3 Net Dual Flag Pict PicOf Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review
file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

## Is it new?

**Fairly sure.** No proof of O(n log n) for all planar graphs, and no claim of one, was found anywhere.

**What was searched**, on 24 December 2026, before the work started and three times after the Lean proof was finished, once by the session that reviewed it:

- arXiv, zbMATH Open, OpenAlex and Zenodo, by topic; the works that cite Leighton's papers, Valiant's and Leiserson's;
- GitHub (code, commits, issues, pull requests and repositories), and the public collections and registries of machine-found proofs listed in
  [the prior-art note](../../docs/prior-art.md), among them `1337isnot1337/solved-conjectures` and `hexagonmath.org`;
- general web searches.

**Who calls it open.** Bhatt and Leighton (above). E. Di Giacomo, G. Liotta and R. Tamassia, [chapter 55, "Graph drawing"](https://www.csun.edu/~ctoth/Handbook/chap55.pdf), of the Handbook of Discrete and Computational Geometry (2017), open problem 5 of section 55.2: "Determine the area requirement of
orthogonal (or, more generally, polyline) nonplanar drawings of planar graphs. There is currently an O(log n) gap between the known upper and lower bounds".

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The grid model | C. D. Thompson | 1980 |
| Area O(n log² n) for planar graphs of degree at most 4 | C. E. Leiserson; L. G. Valiant | 1980, 1981 |
| Without crossings, area of order n² can be needed | L. G. Valiant | 1981 |
| A planar graph that needs area of order n log n, the tree of meshes | F. T. Leighton | 1981 |
| Rectangles cut into rectangles from electrical networks | R. L. Brooks, C. A. B. Smith, A. H. Stone and W. T. Tutte | 1940 |

The Lean proof does not take any of these results for granted: what it uses of them is proved in it.

**Not readable from the machines used here:** the papers of Sherlekar and JáJá (1988) and Sherlekar (1991) on layouts of planar graphs, known here only from their abstracts, which speak of near-optimal layouts; Leiserson's thesis; Lengauer's book of 1990. The Handbook is later than all of these. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`Checks.lean`](Checks.lean): three small tests of the definitions; not used in the proof.
- [`PROOF.md`](PROOF.md): an outline of the proof for a reader, with the file that holds each step.
- [`result.json`](result.json): the data for the front page.
