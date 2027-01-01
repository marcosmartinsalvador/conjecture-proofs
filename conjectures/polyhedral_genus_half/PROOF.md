# Closed surfaces of flat triangles with about n²/24 holes: the proof

**Theorem.** (a) For every m ≥ 2 there is a closed, connected, orientable surface in R³, made of flat triangles and without self-intersections, with 12m vertices and genus 6m(m−1) + 1.
(b) A closed orientable triangulated surface with n vertices has genus at most (n−3)(n−4)/12.

With n = 12m the genus in (a) is n²/24 − n/2 + 1, and counting allows about n²/12. The earlier bounds are about (1/8) n log₂ n (McMullen, Schulz and Wills 1983) and n²/36
([24 December 2026](../polyhedral_surface_genus/), built on triangles found by Igor Pak, Hexagon 2612.06757). Coordinates with powers of a large q are Pak's idea too.
Everything below is proved in Lean, with the same notation. Part (b) is well known (three edges a triangle, two triangles an edge, at most one edge a pair).

## 1. The surface

The vertices are A_i, X_j, Y_j with 0 ≤ i, j < 4m. X_j and Y_j are "twins": they will lie very close together. The triangles are

1. A_i X_j Y_l with i + j + l = 6m − 1 or 6m, if j < l or j ≥ l + 3;
2. A_i X_{l+1} Y_l with i + 2l = 6m − 3 or 6m;
3. A_i X_j Y_j with i + j = 2m or 6m;
4. X_p Y_j Y_l with j < l, j + l = 2m or 6m, and p = j or p = l;
5. X_p Y_{l−1} Y_l with l = m or l = 3m, and p = l or p = l + 1.

**Where it comes from.** The triangles i + j + l = 6m − 1 or 6m on three groups of 4m points form a sheet with a boundary. The surface is the skin of this sheet: the front uses X_j and Y_l, the back
Y_j and X_l, and the strips 3, 4 and 5 join front and back along the boundary. The triangles 2 repair the place where the two roles of X and Y meet.

**Every edge is in exactly two triangles.** The third corners are (Lean: `Edges.lean`, `Pattern.lean`)

| Edge | Third corners |
|---|---|
| A_i X_j | Y_{6m−i−j}, Y_{6m−1−i−j}; but Y_j, Y_{4m−1} if i+j = 2m; Y_j, Y_0 if i+j = 6m; Y_{j+1}, Y_{j−1} if i+2j = 6m−1; Y_{j−1}, Y_{j−3} if i+2j = 6m+2 |
| A_i Y_l | X_{6m−i−l}, X_{6m−1−i−l}; but X_l, X_{4m−1} if i+l = 2m; X_l, X_0 if i+l = 6m; X_{l+1}, X_{l+3} if i+2l = 6m−3; X_{l−1}, X_{l+1} if i+2l = 6m |
| X_j Y_l | A_{6m−j−l}, A_{6m−1−j−l}; with other values if j = l, j = l+1, j+l = 2m or j+l = 6m |
| Y_j Y_l | X_j, X_l if j+l = 2m or 6m; X_l, X_{l+1} if j+1 = l and l = m or 3m |

**Around every vertex the triangles form one ring.** Every vertex of the link other than one starting vertex has a neighbour in the link that comes earlier, for an explicit order (`Links.lean`). So the link is
connected, and as every edge is in two triangles it is one cycle. In the same way all vertices are joined to A_{2m}.

**Two sides.** Direct A_i X_j Y_l this way round if i+j+l = 6m in 1, if i+2l = 6m in 2, if i+j = 2m in 3, and the other way round in the other cases; similarly for 4 and 5. Then the two triangles at an edge always run through it
in opposite directions (`Orient.lean`).

**Genus.** For given i the number of Y_l joined to A_i is 2m + i − 1 if i ≤ 2m and 6m − i if i > 2m. Each such edge is in two triangles, which gives 24m² − 4m − 2 triangles with a corner A. There are 4m + 2
others. So F = 24m², E = 36m², V = 12m, and 2 − 2g = 12m − 12m² (`Counting.lean`).

## 2. The points

Let L = 8(14m + 1) and q = 24L + 1. Each vertex gets a whole number x:

    A_i: 8i + 4,    X_j: 8(4m + j) + 3,    Y_j: 8(4m + j) + 5,

and the point P(x) = (q^(2L−x) + q^(2x), q^(L+x) + q^(2L−2x), x). Every x is 3, 4 or 5 modulo 8 and L is a multiple of 8, so no sum of three of them is L. And every x is less than 2L/3.

**Sign rule** (`Signs.lean`). For a < b < c < d among these numbers, the determinant of (1, x, first, second coordinate) at a, b, c, d is positive if
a + b + d > L and negative if a + b + d < L. In particular no four of the points are in one plane.

## 3. When a triangle and a segment cross

**Lemma.** Let t₁ < t₂ < t₃ and e₁ < e₂ be five different numbers as above. The triangle P(t₁)P(t₂)P(t₃) and the segment P(e₁)P(e₂) can only cross in one of these cases:

1. t₁ < e₁ < t₂ < e₂ < t₃, and t₁ + e₁ + e₂ > L or e₁ + t₂ + t₃ < L;
2. e₁ < t₁ < e₂ < t₂ and e₁ + t₁ + t₂ < L < e₁ + t₁ + t₃;
3. e₁ < t₁, t₂ < e₂ < t₃ and e₁ + t₁ + t₃ < L < e₁ + t₂ + t₃;
4. t₂ < e₁ < t₃ < e₂ and t₁ + e₁ + e₂ < L < t₂ + e₁ + e₂.

*Proof.* Let p₁ < … < p₅ be the five numbers. Five points in space have one affine dependence, and its coefficient at p_k is (−1)^k D_k up to a common factor, where D_k is the determinant of the other four. By the sign rule the
signs of D₁, …, D₅ are those of p₂+p₃+p₅ − L, p₁+p₃+p₅ − L, p₁+p₂+p₅ − L (twice) and p₁+p₂+p₄ − L. These go down, so the signs are +…+ and then −…−, and D₃, D₄ have the same sign. That leaves five sign patterns; the triangle and
the segment cross exactly if the coefficients have one sign on the triangle and the other on the segment. These are the cases listed. ∎ (`Five.lean`)

**No edge of the surface crosses a triangle of the surface** if they have no common corner. For each kind of triangle and each kind of edge, put the numbers of section 2 into the four cases: they contradict the
equations of section 1. These are linear inequalities in whole numbers (`Free.lean`, solved by `omega`).

## 4. Two triangles meet only in common corners or a common edge

Suppose a point lies in two triangles S and T of the surface. The difference of its weights is an affine dependence c on the corners of S and T, with c ≥ 0 on the corners only in S and c ≤ 0 on those only in T. We show c = 0, so the
weights agree and the point lies in the common face (`Pair.lean`, `Key.lean`).

- **Two or three common corners.** These are at most four points, and they are independent.
- **One common corner v.** There are five points. If one coefficient is 0, all are. Otherwise c(v) > 0 or c(v) < 0, and then the three corners of S, or of T, have one sign and the other two the other sign. So a triangle is crossed by an edge of the other
  one, against section 3.
- **No common corner.** There are six points. Leave one out, take a dependence of the other five, and add a multiple of it to c until one more coefficient becomes 0 and no sign has changed. Then one triangle is crossed by
  an edge of the other, or everything is 0. ∎

## 5. Other numbers of vertices

Not in the Lean file. A new vertex inside a triangle, joined to its three corners, keeps the genus. So every n ≥ 24 has such a surface with genus 6m(m−1) + 1, m = ⌊n/12⌋, which is still about n²/24.
