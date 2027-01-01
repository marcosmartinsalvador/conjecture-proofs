# The proof in short

Everything up to the last heading is in Lean ([`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean)); this page is for reading.

**Theorem.** For every n some n points in R^3 span at least n(n-3)/6 pairwise almost disjoint triangles, and no n points span more than n(n-1)/6.

**Upper bound.** Two almost disjoint triangles have no common edge, so the triangles use different pairs of points.

**The points.** Let L = 2n, q > 24L, and for each odd x < L put

    P(x) = ( q^(2L-x) + q^(2x),  q^(L+x) + q^(2L-2x),  x ).

Point number i is P(2i-1). The triangles are {i, j, k}, all different, with i + j + k = n + 1 or 2n + 1. For such a triangle the odd numbers add up to L - 1 or 2L - 1.

**Signs (`Signs.lean`).** For odd a < b < c < d < L let D(a,b,c,d) be the determinant with rows (1, x, first, second coordinate). Expanding, its largest terms are

    + (c-b) q^(3L+d-a),   - (d-c) q^(4L-2a-b),   - (b-a) q^(L+c+2d),

and every other term is at most L q^(E-1), where E is the largest of the three exponents. Hence **D > 0 if a+b+d > L and a+c+d < 2L, and D < 0 if a+b+d < L or a+c+d > 2L.** Equality cannot happen, since a sum of three odd numbers is odd.

**Five points (`Five.lean`).** Five points x1 < ... < x5 have one affine dependence up to scaling, with coefficients proportional to (-1)^i D_i (D_i omits x_i). If three coefficients have one sign and two the other, the segment of the two crosses the triangle of the three.
Going through the 10 choices of three, the sign rule never allows this when the three numbers add up to L ± 1 or 2L ± 1. (Linear inequalities over the integers; Lean's `omega` does the cases.)

**Two triangles (`Key.lean`, `Pair.lean`).** A common point of two triangles gives an affine dependence that is ≥ 0 on the corners of one and ≤ 0 on the corners of the other.
If they share one corner this is a dependence of five points, excluded above unless it vanishes, and then the common point is the shared corner.
If they share none, it is a dependence of six points; move it along a second dependence, one that omits a chosen point, until another coefficient vanishes. That leaves five points with the same signs, excluded as before.

**Counting (`Count.lean`).** Ordered pairs (i, j) determine k. Pairs with i = j, k = i or k = j number at most 3n, so at least n(n-3) ordered pairs remain, and each triangle comes from six.

## More that the argument gives (not stated in Lean)

The five-point step works for all four sums L ± 1, 2L ± 1. So the triangles with i + j + k = n + 1, n + 2, 2n + 1 or 2n + 2 together never cross each other, and almost every pair of points lies in exactly two of them.
