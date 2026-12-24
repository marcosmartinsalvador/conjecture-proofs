# Planar networks in area O(n log n)

**Theorem.** There is a constant K such that every planar graph with n >= 2 nodes, all of degree at most 4, has a layout in the Thompson grid of area at most K n log2 n.

This answers open problem 1 of Bhatt and Leighton (1984) with "yes". The bound before was O(n log^2 n) (Leiserson 1980, Valiant 1981), and Leighton's tree of meshes needs n log n, so the order is best possible.
The whole proof is in Lean (`Proof.lean`, `theorem result : Claim`). This page explains the idea and says which file holds each step. No effort was made to get a small K; it is astronomically large.

## Why the old proof loses a factor log n
Cut the graph in two, lay out both halves, and pay for the wires between them. A planar graph with n nodes can be cut through O(sqrt n) wires, and each of the log n rounds of cutting makes the side of the chip longer
by O(sqrt n): side sqrt n log n, area n log^2 n. This is wasteful, because a graph that is hard to cut at every scale is spread evenly, like a mesh, and a mesh should be laid out as it is and not be cut in two.
The proof makes this precise. It draws the graph in a rectangle first, and then either the picture is even, and is copied to the chip square by square with almost no loss, or it is uneven, and then a potential falls.

## 1. A picture (Gem to PicOf; `planar_pic`)
Replace every node by a ring and every edge by a ribbon (the flag graph of the plane embedding): a planar graph H with three edges at each node and 4 |E| nodes. Send an electrical current through H, with one battery in each
connected part and conductances between 1 and 2. By Brooks, Smith, Stone and Tutte (1940) this gives a rectangle cut into rectangular tiles, one for each edge: height = voltage, width = current. Euler's formula gives the
positions from left to right. Conductances are chosen so that no edge is without current (`live_ex`). Give each cell of a tile the weight w = 1/height. Then
- the sum of w^2 is the sum of the conductances, so at most 48 n;
- if every wire of G runs along H, a grid segment I is crossed at most 8 (sum of w over I + 1) times.
For a set Z of cells write s(Z) for the sum of w, and n(Z) for the sum of w^2 plus the number of nodes in Z. The tiles can be exponentially small, so the number of cells is not bounded by a power of n. The rest must not use it.

## 2. What it means to fit (Region to Base; `Fits`, `rule1`, `rule2`)
A *near-rectangle* is a region of the chip between four nearly straight curves, with bounded ratio of its sides. A set S of nodes *fits* in area A if in every near-rectangle of area at least A its nodes and wires can be drawn with
bounded load, whatever the places on the border where the outgoing wires must end. Bounded load is enough: a constant factor then makes it a strict layout (`layout_of_load`).
- Rule 1: m nodes fit in area O(m^2).
- Rule 2: if S1 and S2 fit in A1 and A2 (of similar size), S1 and S2 together fit in A1 + A2 + O(b sqrt(A1 + A2)), where b counts the wires that leave S1 or S2.

## 3. The coarse world (Frame to Rider; `Wld.world`)
Suppose a square is cut into dyadic squares ("tiles") of different sizes, the density of area that the tiles need is nearly constant, and few wires cross each side. Then the whole square fits with a loss that does **not**
depend on the number of levels. A square of the picture is laid out as a quadrilateral with a kink in the middle of each side, its quarters get exactly the areas they need, and so on. The distortion of the shapes contracts from
one level to the next (a finite computation), and what the uneven needs add to it is bounded by a sum of variances, which telescopes. This is where the logarithm is saved.

## 4. The count (Cells to Const; `all_fit`)
Let L = log2 n. A *bag* B is a set of disjoint rectangles of the picture (and "trains", see below). N is the sum of the n(R), G the number of wires that leave the rectangles plus the number of rectangles, and Pi the sum of the potentials

> P(R) = sqrt(L) (n - s^2/A) + s sqrt(n/A) + 8 n log2(1 + n) / sqrt(L), where A is the number of cells of R, and P(R) = 0 as soon as n(R) <= c5 L.

**Claim** (`Cst.claim`). The nodes of B fit in area (lam sqrt N + Gamma G)^2 + lam M Pi, where lam = K0 sqrt(L) and K0, Gamma, M are constants.

By induction on the size of the rectangles:
1. N <= C L: rule 1.
2. No rectangle has more than 3/4 of the bag: split the bag in two and use rule 2. The square (lam sqrt N + Gamma G)^2 is larger than the sum of the squares of the two parts by enough to pay (`half`).
3. The bag has many wires, Gamma G >> lam sqrt N: cut the heavy rectangle; the new wires are few compared with G (`wire`).
4. Few wires and a heavy rectangle R. Look at dyadic squares of R. A square is *bad* if s or n in it is not what its area predicts, or n is at most c L in it, or too many wires leave R through it.
   Stop at the bad squares and make the sizes of the tiles change slowly between them (`Dya`). Every tile is then even at its own scale, and few wires cross its sides (`Boxes`, `Loads`).
   - If R is not split at all, a bad square fills a fixed share of R. Cut R into boundedly many parts and use the claim for the finer bag (`stepA`).
   - Otherwise lay out the tiles by the coarse world (`stepB`). The loss is O(lam (s sqrt(n/A) + n/sqrt L)), and the bad squares fill a fixed share of R, so the potential falls by at least a constant times s sqrt(n/A) + n/sqrt L (`Pay4`).
     A large M pays the loss.
5. *A dense spot.* The third term of P only falls if no part keeps nearly all of n. It fails if a tiny rectangle Z inside R holds half of n(R), and since cells can be exponentially small, this can happen exponentially deep. Then make one
   jump: cut R down to Z along good lines, and keep everything that was cut off as one item, a *train* of rectangles. A train that is heavy later is broken at its median, and it carries a reserve that pays for this
   (`Core`, `Jump`, `jumpA`, `breakA`).

The potential is at most a constant times sqrt(L) N. For the whole picture N <= 49 n and G = 1, so the area is O(L n).

## 5. The end (`Proof.lean`)
Take the picture of part 1, the claim for the bag that holds the whole rectangle, and a square of area O(n log n).

## What is standard and what is new
Known: the model, rules 1 and 2 in some form, tilings from electrical networks. New, as far as we know: the coarse world with a loss that does not depend on the number of levels, the potential, and the trains.
