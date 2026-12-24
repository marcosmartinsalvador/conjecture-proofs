# Splitting complete graphs into d-cubes: the proof

**Theorem.** Let d >= 1 and n >= 2. The edges of K_n can be split into copies of the d-cube Q_d if and only if
n >= 2^d, d | n-1 and d 2^d | n(n-1).

Necessary: K_n has an edge, so there is a cube, so n >= 2^d; every vertex has degree d in each cube through it, so d | n-1;
Q_d has d 2^(d-1) edges, so d 2^(d-1) | n(n-1)/2.

Sufficient. Put q = d 2^(d-1). If n is odd, then n is prime to d 2^d, so n = 2qx + 1. If n is even, then d is odd (d | n-1), so
n = 2^d t with 2^d t = 1 (mod d).

## 1. Labels (Kotzig, Rosa, Maheo): n odd, and K_{2q,2q}

*alpha-labelling*: numbers f(v) in [0,q], different at different vertices, with the edge differences exactly 1, ..., q, and a bound l with
f <= l on the even side, f > l on the odd side. Q_d has one, with the extra property that the 2^(d-1) edges of the last direction have the differences
h+1, ..., h+2^(d-1), where 2h = (d-1) 2^(d-1). For d = 1: 0 and 1. From d to d+1 let s flip coordinate d, K = q - h, and take
f(v) on the even side and f(v) + q + 2^d on the odd side of the first copy, f(s v) + K on the second copy. The differences are [q+2^d+1, 2q+2^d]
in copy one, [1,q] in copy two, and [q+1, q+2^d] on the new direction, because the edge {v, s v} with difference h+j gives h+j+K = q+j and
h+j+q+2^d-K = q+2^(d-1)+j. (Note 2K = q + 2^(d-1).)

- n = 2qx+1: for j < x and z in Z_n put v at f(v) + z (even side), f(v) + qj + z (odd side).
- K_{q,q}: sides Z_q, put v at f(v) + z on its side, z in Z_q. Hence K_{2q,2q}.

## 2. The splitting lemma

**Lemma.** Let S be a set of k d nonzero vectors of F_2^d with k(d-1) >= 2^(d-1) - 1. Then S splits into k bases.

(For all vectors outside a subspace this is Theorem 6 of El-Zanati and Vanden Eynden 2006.) By Edmonds' (Rado's, Horn's) theorem it is enough that each J in S has |J| <= k dim span J. For e = dim span J < d we have |J| <= 2^e - 1 <= k e,
because (2^e - 1)/e grows; for e = d it is |S| = k d.

*Affine form.* If S is a set of k d vectors, w not in S, then S splits into d-sets B with (B, 1) independent in F_2^(d+1): use the Lemma for S + w.

## 3. Orbits

Points F_2^d x levels. For M(p,q) = M(q,p) in F_2^d (0 not in M(p,p)) let G(M) join (v,p) and (w,q) when v + w is in M(p,q). If b_1, ..., b_d are independent in
F_2^d x F_2^k and F_2^k is mapped one to one into the levels, the graph joining z and z + b_i is a disjoint union of d-cubes (cosets of the span).
k = 0: a basis at one level. k = 1: a set A at levels p and q and a set B between them, A u B independent. k = 2: a set U on the pairs (1,2), (3,4) and a set W on the
pairs (1,3), (2,4), U u W independent.

## 4. n even

Let d >= 3 be odd, r = 2^d mod d (so 0 < r < d), c = d - r, t0 the number in 1, ..., d-1 with t0 r = 1 (mod d). By the Lemma there are
floor((2^d - 1)/d) disjoint bases D_i of F_2^d, this is >= d when d >= 5, and 2 when d = 3. Split D_i = U_i u W_i, |U_i| = r, |W_i| = c.

**4a. K_{2^d t0}.** Levels Z_{t0}. For levels p /= q use the k = 1 block with A = W_i, B = U_i, i = p + q mod t0. At one level (t0 - 1) c = r - 1 (mod d) nonzero vectors
are used, on each pair r. The rest splits by the Lemma, as (t0-1) c <= (d-2)(d-1) <= (d-1)^2 <= 2^(d-1).

**4b. K_{2^d (t0+d)} minus K_{2^d t0}, d >= 5.** (The new part.) Levels: the hole x' for x = 0, ..., t0 - 1, and s in Z_d.

- For x < t0 and s in Z_d, s /= x, let y = 2x - s: a k = 2 block with U_y on the pairs x's and x y, W_y on the pairs x'x and s y.
- For p /= q in Z_d let m = (p+q)/2, and split D_m = A u B with |A| = r([p < t0] + [q < t0] - 2 [m < t0] - 1) mod d, in 0, ..., d-1:
  a k = 1 block with A at p and q, and B between them.

No class is used twice: x's has only U_(2x-s); x'x has the W_y, y /= x; the pair p q has U_q if p < t0, U_p if q < t0, W_p and W_q if m < t0, and part of D_m, and
m, p, q are different (d is odd); level p has parts of the D_m with m = (p+q)/2, different for different q.

What is left is 0 mod d everywhere: on x's, 2^d - r; on x'x, 2^d - (d-1) c = r + c; on p q the used classes are r[p] + r[q] + 2c[m] + d - |A| = r (mod d);
at level p the sum of |A| over q /= p is r( (d-1)[p] + (t0 - [p]) - 2(t0 - [p]) - (d-1) ) = r(1 - t0) = r - 1 (mod d), as is 2^d - 1.

Enough is left: at most (d-1)^2 classes are used at a level and on x'x, at most 3d on p q, and for d >= 7
(d-1)(2^d - 1 - (d-1)^2) >= d(2^(d-1) - 1). For d = 5 (r = 2, t0 = 3) the used numbers are 6 at each level and at most 12 on a pair, and 25 and 20 are enough.
So the Lemma splits the rest.

**4c. d = 3**: K_40 minus K_16, an explicit list (known for d = 3: Adams, Bryant, El-Zanati, Vanden Eynden 1997).

**4d. All n.** t = t0 + d m. Split the points into X, |X| = 2^d t0, and Y_1, ..., Y_m, |Y_i| = d 2^d = 2q. K_n is the edge-disjoint union of K_X, the graphs K_(X u Y_i) minus K_X, and
the K_(Y_i,Y_j). These are 4a, 4b or 4c, and section 1. QED

## What was known, and what is new

Sections 1 (Kotzig 1981, Maheo 1980; K_{2q,2q}: El-Zanati and Vanden Eynden 1996) and 2 (Edmonds 1965) are classical, and Q_d-decompositions by directions in F_2^d are in El-Zanati and
Vanden Eynden 2006. **Daniel Huang** (Zenodo 24635265, 28 November 2026) has 4a (his Lemma 4, with the same use of matroid partition) and the theorem for every odd d for which
p(h+L-d-1) <= 2^d - 1, where s is the order of 2 mod d, h = 2^(s ceil(d/s) - d), L = h(2^s - 1) and p = d - (2^d mod d) (his Theorem 7): d = 7, 9, 15, 21, 27, 31, 33, 35, ..., 141 of the
197 odd d from 7 to 399. His hole and whole are both powers of two, and this loses d = 11, 13, 17, 19, 23, 25, 29, 37, ... New here: 4b, a hole of any admissible size, so every odd d.

## Check by program

`hole_step.cpp d` builds 4b and checks each edge once and each block a cube: d = 5 (n = 256), 7 (n = 1408), 9 (n = 8704), 11 (n = 34816, 47,103 cubes, 530,568,192 edges), all OK.
