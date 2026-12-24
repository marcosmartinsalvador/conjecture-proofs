# Six perfect matchings on the plane, the torus and the Klein bottle

In Lean: `Statement.lean`, `Proof.lean` (section 6). `Claim` has both theorems for graphs without parallel edges; with them they are
`BFS.main_zero` and `BFS.main_c` in `Main.lean`.

**Theorem 1.** Let G be a connected bridgeless cubic graph (parallel edges allowed) embedded in a closed surface with
V vertices and F faces, and 2F >= V (that is, Euler characteristic V - E + F >= 0). Then G has six perfect matchings that
together contain every edge exactly twice.

**Theorem 2.** Let G be such a graph of Euler characteristic chi < 0 without six such matchings, with V least possible for that chi or
larger ones. Then V <= 120 |chi|. So on every closed surface the Berge-Fulkerson conjecture is a finite check.

The same in the words of cycle covers: a connected bridgeless cubic graph with closed walks that together use every edge twice
(never turning back), of average length at most 6, has the six matchings.

No use is made of the four colour theorem.

## 0. Conventions

A **BF colouring** gives each edge a pair of the colours 1..6 so that the three pairs at a vertex use all six colours. Colour i then
is a perfect matching, and conversely. A **face system**: every edge has two sides, every vertex has three corners (one for each two of its
three edges), a corner joins a side of the one edge with a side of the other, each side of an edge at its one end is joined with a side at
its other end; faces are the classes that this generates. The length of a face is its number of corners. The sum of the lengths is 3V.
Every embedded cubic graph gives one, and nothing else about surfaces is used.

Class K_c (c >= 0): connected bridgeless cubic graphs with a labelling of the corners, constant on faces, that uses m labels, 2m >= V - 2c.
Theorem 1 is c = 0, Theorem 2 is c = |chi|. Let G be a graph in K_c without a BF colouring, V least.

**Deleting a matching.** Let S be a set of s >= 1 pairwise disjoint edges of G such that G - S is connected and bridgeless. Suppress its 2s vertices of
degree 2. This is in K_c: merge the labels on the two sides of each edge of S; at least m - s labels are left, and V drops by 2s. (If nothing but a circle is left, there is a colouring anyway.)
So G - S has a BF colouring: a labelling of the edges outside S, the same pair on the two edges at an end of S.

## 1. Small cuts and short cycles

**(1) No 2-edge cut.** Suppose there is one, sides A, B. Among the sides of 2-edge cuts contained in B take a least one, B'. It has an even number of vertices, so
at least 2, and an inner edge e. If e were in a 2-edge cut {e, e'} with sides C, D, then (submodularity) one of B' n C, B' n D would be a smaller side of a
2-edge cut. So G - e is bridgeless and has a BF colouring, which labels all edges outside B. In the same way there is a labelling of all edges outside A. On the two cut edges
every colour occurs an even number of times, so in each labelling the two cut edges have the same pair. Permute the colours, glue.

So G - e is connected and bridgeless for **every** edge e.

**(2) A 3-edge cut is the star of a vertex.** Otherwise both sides have an inner edge, so both sides have a labelling; on the three cut edges each
colour occurs an odd number of times, so exactly once. Permute and glue.

**(3) No cycles of length 2, 3, 4.** V = 2 and V = 4 are 3-edge-colourable. Else a 2-cycle gives a 2-edge cut, a triangle a 3-edge cut with three vertices on one side and at least three on the other.
A 4-cycle v1 v2 v3 v4 has no chord. S = {v1v2, v3v4}: a bridge f of G - S or its disconnection would give a cut inside {f, v1v2, v3v4}, against (1), (2). Take the BF colouring of G - S; the new edge through v4, v1 has a pair P, that through v2, v3 a pair Q.
There is a pair R disjoint from P and Q. Give v1v2 and v3v4 the pair R, v4v1 the rest of P + R, v2v3 the rest of Q + R: a BF colouring of G.

**(4) Two disjoint edges can always be deleted.** If S = {s, s'} are disjoint then G - S is connected and bridgeless: the cut would lie in {f, s, s'}, against (1), (2).

(5) Every face has length at least 5, and a face of length at most 7 is a cycle: a closed walk that never turns back contains a cycle, and a repeated vertex splits it into two such walks, one of length at most 3.

## 2. Patches

A patch D is a connected subgraph of G (not necessarily induced) with all degrees 2 or 3; its ends are its vertices of degree 2, each with one more edge going out. Two ends may be joined by an edge
of G outside D. Let k be the number of ends. A *type* is a k-tuple of pairs of colours, each colour in a number of places congruent to k mod 2, up to
renaming the colours. (There are 10, 56, 701, 8421, 119610, 1718536 types for k = 4, ..., 9.) Let Phi be the set of types of the labellings of the edges of G outside D that are correct at all vertices outside D.

**Switching.** Let phi be such a labelling and ab|cd|ef a splitting of the colours into three pairs. The edges with exactly one of a, b form disjoint cycles and paths outside D; the
paths join in pairs the ends whose edge has exactly one of a, b. Changing a and b along any of these paths gives another such labelling; the same for c, d and for e, f, and changes of the one kind do not touch the edges of the paths
of the other kinds. So there are three pairings (one for ab, cd, ef) such that all combined switches give types of Phi.

**Rule.** Call a type *good* if it extends to a labelling of D (correct at all vertices of D), or if for some splitting ab|cd|ef, for every choice of the three pairings, some combined switch gives a good type (generated in rounds).
If Phi contains a good type then Phi contains a type that extends to D, and G has a BF colouring. So **all types of Phi are bad**.

(6) Phi is not empty (delete one edge of D).
(7) If S is a set of disjoint edges of D and G - S is connected and bridgeless, then Phi contains a type that extends to D - S (degree 2 vertices: same pair on both edges).

**Computed facts** (`programs/red4.cpp`, checked by a second program written independently).

| patch | ends | fact |
|---|---|---|
| W: 5-cycles 0 1 2 3 4 and 0 5 6 7 1, and a vertex 8 joined to 4 and 7 | 5 | every type is good |
| Z66: 6-cycles 0 1 2 3 4 5 and 0 1 6 4 3 7 (they share 0-1 and 3-4) | 4 | every type is good |
| Z67: cycles 0 1 2 3 4 5 and 0 1 6 4 3 7 8 (they share 0-1 and 3-4) | 5 | every type is good |
| P55: 5-cycles 0 1 2 3 4 and 0 5 6 7 1 | 6 | S = {12, 34, 05, 67}: every type that extends to D - S is good |
| P566: cycles 0 1 2 3 4; 0 5 6 7 8 1; 0 4 9 10 11 5 | 8 | the same for S = {12, 11 5} |
| P666: cycles 0 1 2 3 4 5; 0 6 7 8 9 1; 0 5 10 11 12 6 | 9 | the same for S = {12, 12 6} (the edges 1-2 and 12-6) |
| P567: cycles 0 1 2 3 4; 0 5 6 7 8 1; 0 4 9 10 11 12 5 | 9 | the same for S = {05, 18} |

By (6), W, Z66, Z67 are not in G. By (4), (7), P566, P666, P567 are not in G.

## 3. Two 5-faces do not share an edge

Let two 5-cycles share an edge and go on along different edges at both of its ends (as two faces do). They share nothing else, by the argument of section 4. Names: x y the shared edge, cycles x a1 a2 a3 y and x b1 b2 b3 y;
S = {x a1, a2 a3, y b3, b1 b2}. (In P55: x = 1, y = 0, a = 2 3 4, b = 7 6 5.) Left of the patch in G - S: the paths a1 a2, b2 b3 and a3 y x b1.

**Claim: G - S is connected and bridgeless.** Otherwise V = U + W, both not empty, with at most one edge f outside S between U and W. Write "third edge" for the edge of a_i or b_i that is not in D. We use only (1) and (2): a set of
vertices, neither empty nor everything, is left by at least 3 edges, and by exactly 3 only if it or its complement is one vertex.

*f is not in D (or there is no f).* The three paths are each on one side, a3 y x b1 in U say. x a1 crosses iff a2 a3 does, y b3 iff b1 b2 does. If neither pair crosses, at most one edge crosses, impossible. If just one pair crosses,
two disjoint edges and perhaps f cross, against (1), (2). So both cross: W contains a1 a2 b2 b3. Let U' = U - {a3, y, x, b1}. a3 b1 is not an edge (4-cycle), so the third edges of a3 and b1 are two edges, each either f or going to U'. If U' is empty, both are f, impossible.
So U' is not empty and is left by at most three edges (the two third edges and f), hence by exactly three, and U' is one vertex w, joined to a3 and b1: the patch W, impossible.

*f is in D.* Then no third edge and no edge outside D crosses. Let N be the number of a's and b's in U (each has a third edge that stays in U): these third edges join two of them or go to U' = U - D.
So a side with one of them: U' would be left by one edge, impossible. A side with exactly three of them: U' is not empty (parity) and is left by one or three edges, so it is one vertex joined to all three of them.
- f = a1 a2: a3, y, x, b1 are in U, one of a1, a2 (call it a) in W, b2 b3 on one side. W has a, or a, b2, b3; the second would give a triangle b2 b3 w. Impossible. f = b2 b3: symmetric (turn the patch around: x y, a1 b3, a2 b2, a3 b1).
- f = a3 y: a3 in U; y, x, b1 in W. Exactly one of x a1, a2 a3 crosses. If b2, b3 are in W, two edges cross, impossible. So b2, b3 in U. If a1, a2 are in U, then W has only b1. If a1, a2 are in W, then U has a3, b2, b3 and a triangle. Impossible. f = x b1: symmetric.
- f = x y: exactly one of x a1, a2 a3 and exactly one of y b3, b1 b2 cross: a 3-edge cut with two disjoint edges. Impossible.

So by (7) and the table, P55 is not in G.

## 4. Two faces along an edge

Let e = uv be an edge and C1, C2 the faces on its two sides, of lengths l1 <= l2 <= 7. They are cycles by (5), different because a cycle passes e once. At u and at v they go on along different edges. Suppose
they share a vertex z other than u, v. Let P1, P2 be the rest of the cycles, from u to v, z at distance p from u on P1 and q on P2. P1 and P2 begin with different edges at u, so the closed walk from u to z along P1 and back along P2 contains a cycle: p + q >= 5. In the same way
at v: (l1 - 1 - p) + (l2 - 1 - q) >= 5. So l1 + l2 >= 12: so the lengths are 5-7, 6-6 or 6-7 (7-7 is not needed below). As z has degree 3, C1 and C2 share an edge z z', z' at p + 1 on P1. By the bounds
it is at q - 1 on P2 (q + 1 would make the sum grow by 2, possible only for l1 + l2 >= 14). The cycles u P1 z P2 v u and u P2 z' P1 v u have lengths 1 + p + (l2 - 1 - q) >= 5 and 1 + (q - 1) + (l1 - 2 - p) >= 5.
- 5-7: p + q = 5, q - p <= 2, q - p >= 2: impossible by parity.
- 6-6: p + q = 5, q - p = 1: p = 2, q = 3. This is Z66.
- 6-7: p + q = 5 or 6, 1 <= q - p <= 2: (2, 3) or (2, 4), the same graph with u and v exchanged. This is Z67.
Both are impossible by section 2. So two faces along an edge, of lengths 5-5, 5-6, 5-7, 6-6, 6-7, share only this edge and its ends.

## 5. The end

Let a <= b <= c be the lengths of the three faces at a vertex v (at its three corners). All are at least 5. Then **1/a + 1/b + 1/c < 1/2, even <= 59/120**: the triples (>= 5) for which this fails are
5 5 c, 5 6 6, 5 6 7, 6 6 6. In 5 5 c two 5-faces share an edge at v: P55. In the other three the three faces are cycles that two by two share just the edge at v (section 4), so their union is the patch P566, P567, P666. All impossible.

Sum over all vertices: each face of length l is counted l times 1/l. So F <= 59/120 V, F the number of faces. As m <= F and 2m >= V - 2c, we get V - 2c <= 59/60 V, V <= 120 c. For c = 0 this is a contradiction. QED

## 6. The proof in Lean

Everything above is in Lean, with no `native_decide`: the kernel itself goes through all lists.

| files | what |
|---|---|
| `Statement.lean`, `Simple.lean`, `Sanity.lean` | the statement; from its simple graphs and drawings to graphs with darts and back; the Petersen graph in the projective plane as a test |
| `Defs.lean`, `NetBasic`, `NetDelete`, `NetContract`, `NetToCubic` | darts, corners, labels; deleting a matching, contracting one side of a cut, both stay in the class |
| `Cuts`, `Short`, `Embed`, `Five`, `FiveFin` | sections 1 to 3: small cuts, short cycles, two 5-faces |
| `Walk`, `Flags`, `Corner`, `Main` | sections 4 and 5: the way around a face, two and three faces at a vertex, the count, the induction |
| `Patches`, `Pairing`, `Outer` | the nine patches; the switches of section 2 in any graph around a patch |
| `Check` | the program that goes through the lists; it asks where a path from an end goes and stops at a type that is known to be good |
| `SoundA` to `SoundE` | if the program says yes, the types in the list are good |
| `Tab*`, `Run*`, `Red*` (one group for each patch) | the lists, the runs, and the theorem that the patch is not in a smallest graph |

A triangle (C3) and a 4-cycle (C4) are done in the same way as the other patches, instead of the argument in (3). The lists have 332,000 types
and 1.8 million leaves in all; the kernel needs about ten minutes for them. `programs/` has the programs that wrote them.
