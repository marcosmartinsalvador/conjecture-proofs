# Polyhedral surfaces of quadratic genus: the proof

**Theorem.** (a) For every m ≥ 1 there is a closed, connected, orientable surface in R³, made of flat triangles and without
self-intersections, with 6m vertices and genus (m−1)².
(b) A closed orientable triangulated surface with n vertices has genus at most (n−3)(n−4)/12.

So the largest genus of a polyhedral surface with n vertices has order n².

Part (b) is well known. Part (a) starts from the array of triangles of I. Pak, "Quadratically many almost disjoint triangles in three
dimensions" ([hexagon:2612.06757](https://hexagonmath.org/abs/2612.06757), 23 December 2026). In the notation below, his triangles are those with I + k = J + 1 and e = 0, with
other powers of q. No two of them share an edge. Here a second family (I + k = J) is added that fills the gaps between them, so that together they form a surface with a
boundary; then a second, shifted copy of this surface (e = 1) is joined to the first along the boundary. Everything below except section 9 is also proved in Lean, with the same notation.

## 1. The vertices and the triangles

Fix m ≥ 1 and put N = 8m, q = 64m. So q > 4N. Points of R³ are written as rays in R⁴, with coordinates (w, s, x, z) and w + x > 0: the ray
through (w, s, x, z) stands for the point (s, x, z)/(w + x) of R³, which is where the ray meets the hyperplane w + x = 1.

| Vertex | Range | (w, s, x, z) | Exponent |
|---|---|---|---|
| A_I | 0 ≤ I ≤ 2m−1 | (0, 0, 1, q^α) | α = 4I |
| B_J^e | m−1 ≤ J ≤ 2m−2, e = 0, 1 | (1, −(ζ+1), 0, q^ζ) | ζ = 4J + 2 + e |
| C_k^e | 0 ≤ k ≤ m−1, e = 0, 1 | (1, ξ+1, q^ξ, 0) | ξ = 4k + e |

These are 6m vertices. All the numbers ζ+1 and ξ+1 are at most N. The triangles are

- **main triangles:** A_I B_J^e C_k^e with I + k = J or I + k = J + 1;
- **closing triangles:** A_I B_J^0 B_J^1 with I = J + 1 or I = J + 1 − m, and A_I C_k^0 C_k^1 with I = m − 1 − k or I = 2m − 1 − k.

All indices I that occur here are in the range 0, …, 2m−1. For given J, k, e there are two main triangles, so there are 4m² main triangles, and there are 4m
closing ones.

## 2. The triangles form a closed orientable surface

**Every edge lies in exactly two triangles.**

- B_J^e C_k^e: I = J − k and I = J + 1 − k.
- A_I B_J^e: main triangles with k = J − I and k = J + 1 − I. Both values are in the range 0, …, m−1, except that only the second is if I = J + 1, and only
  the first if I = J + 1 − m. In these two cases, and only then, there is a closing triangle.
- A_I C_k^e: main triangles with J = I + k and J = I + k − 1. Both are in the range m−1, …, 2m−2, except that only the first is if I + k = m − 1, and only the second if
  I + k = 2m − 1. In these two cases, and only then, there is a closing triangle.
- B_J^0 B_J^1 and C_k^0 C_k^1: the two closing triangles.

**Around every vertex the triangles form one cycle.** The neighbours of B_J^e, in cyclic order, are

    A_{J+1}, C_0^e, A_J, C_1^e, …, C_{m−1}^e, A_{J+1−m}, B_J^{1−e},

and those of C_k^e are

    A_{m−1−k}, B_{m−1}^e, A_{m−k}, B_m^e, …, B_{2m−2}^e, A_{2m−1−k}, C_k^{1−e}.

For A_I, take first the neighbours with one fixed e. They form a path

    …, C_k^e, B_{I+k}^e, C_{k+1}^e, B_{I+k+1}^e, …

If I ≤ m−1, its first point is C_{m−1−I}^e and its last is B_{I+m−1}^e. If I ≥ m, its first point is B_{I−1}^e and its last is C_{2m−1−I}^e. The closing triangles at A_I
join the two first points, for e = 0 and e = 1, and the two last points. So the neighbours of A_I form one cycle.

**Connected.** For each e every B_J^e is joined to every C_k^e, and every A_I has neighbours with e = 0 and with e = 1.

**Orientable.** Every triangle has exactly one corner A_I. So it is enough to direct the cycles around the points A_I in such a way that every edge that contains no A is
run through once in each direction. Run through the path of A_I from the last point to the first for e = 0, and from the first to the last for
e = 1. In a main triangle with e = 0 the opposite edge is then directed from B to C if I + k = J, and from C to B if I + k = J + 1; for e = 1 it is the other way
round. So the two triangles at B_J^e C_k^e give it opposite directions. The edge B_J^0 B_J^1 joins two first points for I = J + 1 and two last points for
I = J + 1 − m, so it also gets both directions; the same for C_k^0 C_k^1.

**Genus.** V = 6m, F = 4m² + 4m, and 3F = 2E gives E = 6m² + 6m. So 2 − 2g = V − E + F = 4m − 2m², and g = (m−1)².

## 3. What has to be shown in space

> **Main lemma.** Let f and f' be two functions ≥ 0 on the vertices, each of them zero outside one triangle, T for f and T' for f'. If Σ f(v)·v = Σ f'(v)·v in
> R⁴, then f = f'.

This is all that is needed. A point of a triangle in R³ is an average of its corners, and so its ray in R⁴ is a sum of its three vectors with weights ≥ 0. With T = T' the lemma says that the three vectors of a triangle are linearly independent, so the triangle is not degenerate. And a point in two triangles T and
T' has only one system of weights, which is zero outside T ∩ T'; so the point lies in the common face. (That different vertices are different points of space is
clear from the coordinates.)

**Two tools.**

*(D) The largest power wins.* Let U > 0, t ≥ U/(2N), 0 ≤ u, v ≤ U, and let the exponent τ be larger than the exponents n₁ and n₂. Then t·q^τ > u·q^{n₁} + v·q^{n₂}. Indeed the right side is at most
2U·q^{τ−1} ≤ 4N·t·q^{τ−1} < t·q^τ.

*(F) The exponents fit.* In a main triangle, α + ξ − ζ = 4(I + k − J) − 2 is 2 or −2. Let α', ζ', ξ' be the exponents of a main triangle and let α be any multiple of 4.
Then α + ξ' − ζ' = (α − α') ± 2, and α − α' is a multiple of 4. So

- α + ξ' ≠ ζ';
- if α + ξ' < ζ' then α ≤ α';
- if α + ξ' > ζ' then α ≥ α'.

Dashes always belong to T'. The weights of A, B, C are written a, b, c.

## 4. Two main triangles

The four coordinates give

    (w)  b + c = b' + c' =: W
    (s)  −b(ζ+1) + c(ξ+1) = −b'(ζ'+1) + c'(ξ'+1)
    (x)  c·q^ξ + a = c'·q^ξ' + a'
    (z)  b·q^ζ + a·q^α = b'·q^ζ' + a'·q^α'

If W = 0, only a = a' and a·q^α = a'·q^α' are left, and f = f'. So let W > 0. From (w) and (s):

    (S1)  c'(ζ'+ξ'+2) = b(ζ'−ζ) + c(ζ'+ξ+2)
    (S2)  b'(ζ'+ξ'+2) = b(ζ+ξ'+2) + c(ξ'−ξ)

The factor on the left is at most 2N. So

- if ζ < ζ' then c' ≥ W/(2N);
- if ξ < ξ' then b' ≥ W/(2N).

Subtracting q^α times (x), or q^α' times (x), from (z) gives

    (E1)  b·q^ζ + c'·q^(α+ξ') + a'·q^α = b'·q^ζ' + c·q^(α+ξ) + a'·q^α'
    (E2)  b·q^ζ + c'·q^(α'+ξ') + a·q^α = b'·q^ζ' + c·q^(α'+ξ) + a·q^α'

By symmetry let ζ < ζ', or ζ = ζ' and ξ ≤ ξ'.

**ζ < ζ' and ξ < ξ'.** Both b' and c' are at least W/(2N). If α + ξ' < ζ', then α ≤ α' and (E1) gives b'·q^ζ' ≤ b·q^ζ + c'·q^(α+ξ'), against (D). If α + ξ' > ζ', then
α ≥ α' and (E1) gives c'·q^(α+ξ') ≤ b'·q^ζ' + c·q^(α+ξ), against (D).

**ζ < ζ' and ξ = ξ'.** Then α − α' = ζ − ζ' + (0 or ±4) ≤ 3, so α ≤ α'. Also α + ξ < ζ': otherwise α + ξ' > ζ' by (F), so α ≥ α', so α = α' and α + ξ = ζ' + 2 > ζ + 2, which is
impossible. Now c' − c = b − b', and (E1) becomes

    b'·q^ζ' + b'·q^(α+ξ) + a'(q^α' − q^α) = b·q^ζ + b·q^(α+ξ).

By (S2), b'(ζ'+ξ+2) = b(ζ+ξ+2), so b' ≥ b/(2N). If b > 0, this contradicts (D) with U = b. So b = b' = 0, then c = c', a = a' by (x), and a·q^α = a·q^α' by (z). Hence f = f'.

**ζ < ζ' and ξ > ξ'.** Then α − α' = (ζ − ζ') − (ξ − ξ') + (0 or ±4) ≤ 2, so α ≤ α'. Next, α + ξ' < α + ξ ≤ ζ + 2 ≤ ζ' + 1, so α + ξ' ≤ ζ', and α + ξ' < ζ' by (F). And
α' + ξ > α' + ξ' ≥ ζ' − 2 ≥ ζ − 1, so α' + ξ ≥ ζ, and α' + ξ > ζ by (F) for the first triangle. From (S2),

    b'(ζ'+ξ'+2) + c(ζ+ξ+2) = W(ζ+ξ'+2) ≥ 2W,

so b' or c is at least W/(2N). In the first case (E1) gives b'·q^ζ' ≤ b·q^ζ + c'·q^(α+ξ'), against (D). In the second case (E2) gives c·q^(α'+ξ) ≤ b·q^ζ + c'·q^(α'+ξ'), against (D).

**ζ = ζ' and ξ = ξ'.** By (S1) c = c', so b = b', a = a' by (x), and a·q^α = a·q^α' by (z).

**ζ = ζ' and ξ < ξ'.** Then α − α' = (ξ' − ξ) + (0 or ±4) ≥ −3, so α ≥ α'. Also α + ξ' > ζ: otherwise α + ξ' < ζ' by (F), so α ≤ α', so α = α' and α + ξ' = ζ − 2, and then α + ξ < ζ − 2, which
is impossible. Now b − b' = c' − c, and (E1) becomes

    c'·q^(α+ξ') + c'·q^ζ + a'(q^α − q^α') = c·q^(α+ξ) + c·q^ζ.

By (S1), c'(ζ+ξ'+2) = c(ζ+ξ+2), so c' ≥ c/(2N). If c > 0, this contradicts (D) with U = c. So c = c' = 0, then b = b', and the rest follows as before.

## 5. A closing triangle A_I B_J^0 B_J^1 and a main triangle

Let ζ = 4J + 2, and let b₀, b₁ be the weights of B_J^0, B_J^1, whose exponents are ζ and ζ + 1. Now W = b₀ + b₁ = b' + c'; again let W > 0. The coordinates give a = c'·q^ξ' + a' and

    (S3)  c'(ζ'+ξ'+2) = b₀(ζ'−ζ) + b₁(ζ'−ζ−1)
    (S4)  b'(ζ'+ξ'+2) = b₀(ζ+ξ'+2) + b₁(ζ+ξ'+3)
    (E3)  b₀·q^ζ + b₁·q^(ζ+1) + c'·q^(α+ξ') + a'·q^α = b'·q^ζ' + a'·q^α'

- **ζ' < ζ.** The right side of (S3) is negative and the left side is not.
- **ζ' = ζ.** (S3) gives c' = b₁ = 0. Then b₀ = b', a = a', a·q^α = a'·q^α': the weights are the same.
- **ζ' = ζ + 1.** (S3) says c'(ζ'+ξ'+2) = b₀. Suppose b₀ > 0. Then c' ≥ b₀/(2N), and c' ≤ b₀/3, so also b₀ − c' ≥ b₀/(2N). As b' = b₀ + b₁ − c', (E3) becomes
  c'·q^(α+ξ') + b₀·q^ζ + a'·q^α = (b₀ − c')·q^ζ' + a'·q^α'. If α + ξ' > ζ', then α ≥ α' and c'·q^(α+ξ') ≤ b₀·q^ζ', against (D). If α + ξ' < ζ', then α ≤ α' and
  (b₀ − c')·q^ζ' ≤ b₀·q^ζ + c'·q^(α+ξ'), against (D). So b₀ = c' = 0, b₁ = b', and the weights are the same.
- **ζ' ≥ ζ + 2.** By (S3) and (S4), c' and b' are at least W/(2N). If α + ξ' > ζ', then α ≥ α' and c'·q^(α+ξ') ≤ b'·q^ζ', against (D). If α + ξ' < ζ', then α ≤ α' and
  b'·q^ζ' ≤ W·q^(ζ+1) + c'·q^(α+ξ'), against (D).

## 6. A closing triangle A_I C_k^0 C_k^1 and a main triangle

Let ξ = 4k, and let c₀, c₁ be the weights of C_k^0, C_k^1, whose exponents are ξ and ξ + 1. Now W = c₀ + c₁ = b' + c' > 0, a·q^α = b'·q^ζ' + a'·q^α' and

    (S5)  b'(ζ'+ξ'+2) = c₀(ξ'−ξ) + c₁(ξ'−ξ−1)
    (S6)  c'(ζ'+ξ'+2) = c₀(ζ'+ξ+2) + c₁(ζ'+ξ+3)
    (E4)  c₀·q^(α+ξ) + c₁·q^(α+ξ+1) + b'·q^ζ' + a'·q^α' = c'·q^(α+ξ') + a'·q^α

- **ξ' < ξ.** The right side of (S5) is negative.
- **ξ' = ξ.** (S5) gives b' = c₁ = 0, and the weights are the same.
- **ξ' = ξ + 1.** (S5) says b'(ζ'+ξ'+2) = c₀. Suppose c₀ > 0. Then b' ≥ c₀/(2N), and b' ≤ c₀/3, so also c₀ − b' ≥ c₀/(2N). As c' = c₀ + c₁ − b', (E4) becomes
  c₀·q^(α+ξ) + b'·q^ζ' + a'·q^α' = (c₀ − b')·q^(α+ξ') + a'·q^α. If α + ξ' > ζ', then α ≥ α' and (c₀ − b')·q^(α+ξ') ≤ c₀·q^(α+ξ) + b'·q^ζ', against (D). If α + ξ' < ζ', then α ≤ α' and
  b'·q^ζ' ≤ c₀·q^(α+ξ'), against (D). So c₀ = b' = 0, and the weights are the same.
- **ξ' ≥ ξ + 2.** By (S5) and (S6), b' and c' are at least W/(2N). If α + ξ' > ζ', then α ≥ α' and c'·q^(α+ξ') ≤ W·q^(α+ξ+1) + b'·q^ζ', against (D). If α + ξ' < ζ', then α ≤ α' and
  b'·q^ζ' ≤ c'·q^(α+ξ'), against (D).

## 7. Two closing triangles

If W = 0 the two weights a, a' are the same, as before. Let W > 0. The quotient s/w of the sum is an average of the values of s at the points B or C of the triangle. It is negative for A B B and positive for A C C. For
A_I B_J^0 B_J^1 it lies between −(4J+4) and −(4J+3), and for A_I C_k^0 C_k^1 between 4k+1 and 4k+2. These intervals are disjoint for different J and for different k. So
the two triangles have the same pair of points B or C, and w and s give the same weights on this pair. Then (x) gives a = a' and (z) gives a·q^α = a'·q^α'. This proves the
main lemma, and with it part (a). ∎

## 8. The upper bound

Every triangle has three edges and every edge lies in two triangles, so 3F = 2E and 2 − 2g = V − E + F = n − E/3. Two vertices are joined by at most one edge, so E ≤ n(n−1)/2. Hence
12g = 12 − 6n + 2E ≤ n² − 7n + 12 = (n−3)(n−4). ∎

## 9. Other numbers of vertices

This remark is not in the Lean file. A new vertex in the interior of a triangle, joined to its three corners, gives a surface with one vertex more and the same genus. So for every n ≥ 6 there is such a
surface with n vertices and genus (⌊n/6⌋ − 1)².
