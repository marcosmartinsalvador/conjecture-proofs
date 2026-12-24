# The crossing number of C_m □ C_n is (m−2)n for all 3 ≤ m ≤ n

This is the proof for a reader. The same proof is checked in Lean ([`Proof.lean`](Proof.lean) and the files it imports).

A *drawing* puts the vertices of a graph at different points of the plane and draws the edges as curves that do not run through other
vertices; two edges meet in finitely many points, where they cross, and no three edges cross in one point. The *crossing number* cr(G) is
the least number of crossings in a drawing of G. Two edges are *independent* if they have no common end.

## 1. The grid

The vertices are (i,j) with i in Z_m and j in Z_n. There are two kinds of edges:

- red: r(i,j) joins (i,j) and (i+1,j);
- blue: b(i,k) joins (i,k) and (i,k+1).

**Upper bound** (Harary, Kainen, Schwenk 1973). Draw the m blue cycles as concentric circles 0, 1, …, m−1. For each j draw the red path
(0,j), (1,j), …, (m−1,j) along a ray, and the last red edge, from (m−1,j) back to (0,j), as an arc close to that ray. The arc crosses the
circles 1, …, m−2 once each, and nothing else crosses. That is (m−2)n crossings.

The rest of this page is the lower bound.

## 2. The one fact from topology

A subdivision of K_{3,3} consists of six branch vertices, three on each side, and nine paths that join each vertex of one side to each of
the other. Call two of the paths *remote* if they have no common end.

**Fact.** In every drawing of a subdivision of K_{3,3}, some edge of one path crosses some edge of a remote path.

This is the non-planarity of K_{3,3} in its strong form (van Kampen, Hanani, Tutte). The Lean proof ([`Kuratowski.lean`](Kuratowski.lean)) is short. Suppose
that the nine curves γ_{ij} from a_i to b_j never meet a remote curve. For remote curves the difference γ_{ij}(s) − γ_{kl}(t) is a complex number that is never
0, so it has a continuous logarithm on the square of all (s,t), and the changes of the logarithm along the four sides of the square add up to 0.
This is one equation between integers for each of the 18 remote pairs. Adding all 18 gives "9 = an even number".

## 3. The family of subdivisions

For 1 ≤ x ≤ m−2 and 2 ≤ y ≤ n−1 let K(x,y) be the subdivision of K_{3,3} with branch vertices

    p = (0,0),  s = (1,1),  u = (0,y)      and      q = (0,1),  t = (1,0),  w = (−x,1)

and these nine paths:

| | to q | to t | to w |
|---|---|---|---|
| from p | b(0,0) | r(0,0) | r(−i,0) for i = 1..x, then b(−x,0) |
| from s | r(0,1) | b(1,0) | r(−i,1) for i = x+1..m−1 |
| from u | b(0,k) for k = 1..y−1 | r(0,y), then b(1,k) for k = y..n−1 | r(−i,y) for i = 1..x, then b(−x,k) for k = 1..y−1 |

The nine paths meet only at their ends. Take K(x,y) for every x and y, move it to all mn places of the grid, and reflect it by i → −i, by j → −j and
by both. This gives 4mn(m−2)(n−2) subdivisions, some perhaps equal; count them all.

**Claim.** If 3 ≤ m ≤ n, every pair of independent edges lies on remote paths of at most 4m(n−2) of these subdivisions.

**The claim gives the theorem.** In a drawing with c crossings at most c pairs of independent edges cross. By the fact, each subdivision
contains such a pair on two remote paths. By the claim, each pair serves at most 4m(n−2) subdivisions. So

    4mn(m−2)(n−2) ≤ 4m(n−2)·c,   that is   c ≥ (m−2)n.

## 4. The count

For a pair of edges let N be the number of subdivisions, before reflecting, that have the pair on remote paths. Moving the pair along the grid does not
change N, so N depends only on the relative position. The claim says that the average of N over the four reflections of the pair is at most m(n−2).

**A red and a blue edge**, r(i₀,j) and b(i,k). Let D = i − i₀ in {0,…,m−1} and H = j − k in {0,…,n−1}. The edges are independent unless D and H are both in
{0,1}. A path pair is written as in "pq·sw"; each term is the number of (x,y) for which the pair, in one place of the grid, lies on these two paths.

- D ≥ 2, H = 1: pq·sw (D−1)(n−2), pw·sq (n−2), pw·ut (m−D)(n−2). Sum N = m(n−2).
- D ≥ 2, H = 0: pw·st (m−D)(n−2), sq·uw (n−2), sw·uq (D−1)(n−2). Sum N = m(n−2).
- D = 0, H ≥ 2: pq·ut (m−2), pt·uq (H−1)(m−2), sw·ut (n−H)(m−2). Sum N = n(m−2).
- D = 1, H ≥ 2: pq·uw (m−2), pw·uq (H−1)(m−2), sq·ut (n−H)(m−2). Sum N = n(m−2).
- D ≥ 2, H ≥ 2: pq·uw (m−1−D), pt·uw (H−1), pw·uq (m−1−D)(H−1), pw·ut (m−D)(n−H−1) + 1, sq·uw (H−2), st·uw (m−D), sw·uq (D−1)(H−2), sw·ut (D−2)(n−H).
  Sum N = n(m−2) + 2H − 2D. The reflections replace D by m+1−D and H by n+1−H, so the average is n(m−2) + (n+1) − (m+1) = mn − m − n.

Since m ≤ n, both n(m−2) = mn − 2n and mn − m − n are at most mn − 2m = m(n−2).

**Two blue edges**, b(i,k) and b(i+D,k+H). For D = 0 they are never on remote paths. For D ≠ 0 let a = H − 1 and b = n − 1 − H, so that a + b = n − 2 when H ≥ 1.

- H = 0: N = (m−1)(n−2) if D = 1 or D = m−1, and 2(n−2) otherwise.
- H ≥ 1, D = 1: N = (2m−3)a + 3b. The reflection j → −j exchanges a and b, so the average is m(n−2). The case D = m−1 is the same with a and b exchanged.
- H ≥ 1, 2 ≤ D ≤ m−2: N = 4(n−2). Here m ≥ 4, so this is at most m(n−2).

**Two red edges**, r(i,j) and r(i+D,j+H). For H = 0 they are never on remote paths. For H ≠ 0:

- D = 0: N = (m−2)(n−1) if H = 1 or H = n−1, and 2(m−2) otherwise.
- D ≥ 1, H = 1: with a = m−1−D and b = D−1, N = 2a(n−2) + a + 3b. The reflection i → −i exchanges a and b, and a + b = m−2, so the average is n(m−2). The
  case H = n−1 is the same with a and b exchanged.
- D ≥ 1, 2 ≤ H ≤ n−2: N = 4(m−2). Here n ≥ 4, and m(n−2) − 4(m−2) = m(n−6) + 8 is at least 0 for n ≥ 6; for n = 4 and n = 5 it is 8 − 2m and 8 − m, which are at
  least 0 because m ≤ n.

All these are at most m(n−2). ∎

## 5. Remarks

- In a drawing of a subdivision of K_{3,3} the number of crossings between edges on remote paths is odd. So the same count bounds the number of pairs of
  independent edges that cross an odd number of times: that number is at least (m−2)n in every drawing. This remark is not in the Lean files.
- The counts of section 4 were compared with a direct count for 3 ≤ m ≤ 12 and 3 ≤ n ≤ 14 by [`code/check_counts.py`](code/check_counts.py), and the claim was checked
  on 22 sizes up to 11 × 12 by a separate program, [`code/final_check.cpp`](code/final_check.cpp). The proof does not depend on either.
- The family was found by linear programming: small grids were solved with weights on many kinds of subdivisions, and the kinds were then
  thinned out until one family with equal weights was left.
