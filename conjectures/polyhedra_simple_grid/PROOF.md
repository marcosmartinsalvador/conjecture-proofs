# Polyhedra with three faces at each corner fit on a polynomial grid

**Theorem.** There is a constant C such that every convex polyhedron with n corners and exactly three faces at each corner has a combinatorially
equivalent one whose corners have whole-number coordinates between 0 and n^C.

It starts from the theorem for triangular faces ([`../steinitz_polynomial_grid/PROOF.md`](../steinitz_polynomial_grid/PROOF.md), "the earlier theorem" below), used for the dual polyhedron. The new part is arithmetic: how to
make *all* corners whole at once without the sizes growing along the way. The Lean version of this proof has C = 3360 * 2^50052 + 1, far too large to mean anything as an estimate.

Notation. det(x,y,z) = determinant of three vectors of Z^3. "Prime" = prime number. V = the faces of the polyhedron, N = |V|, 4 <= N <= 3n.

## 1. Down to the dual

Let p be the polyhedron, o a point inside, n_f . (v - o) <= 1 its faces (f in V), I(i,f) for "corner i lies on face f", F(i) = the three faces at i.
- (1.1) *A point v with n_f.(v-o) <= 1 for all f is in conv(p).* If not, let y = o + s(v-o), 0 < s < 1, be the last point of the segment in conv(p); a supporting plane at y meets the corners in a
  face; put it in a maximal proper face f. Then n_f.(y-o) = 1 and n_f.(v-o) = 1/s > 1.
- (1.2) *The points n_f are the corners of a polyhedron with triangular faces, and its triangles are exactly the sets F(i).* Corner: use u = (mean of the corners on f) - o. A proper face A of the dual is given by u with u.n_f <= 1, equality on A;
  by (1.1) o + u is a mixture of corners p_i, and A lies in F(i) for every i in the mixture. So |A| <= 3.
- (1.3) *A non-empty set S of corners is a face of p exactly when S = {i : A inside F(i)} for some set A of faces.* If u exposes S, u is a mixture of the n_f (else separate and use (1.1)); A = the f in the mixture.
The earlier theorem gives whole points q_f, 0 <= q_f <= N^2281, with the same triangles, oriented: T(x,y,z), and vol(q; x,y,z,w) >= 1 for every triangle and every other w.
Put b_f = N q_f - sum of all q. Then vol(b; x,y,z,w) >= 1, and vol(b; x,y,z,0) = N^2 sum_w vol(q; x,y,z,w) >= 1, that is det(b_x,b_y,b_z) <= -1.

## 2. What has to be found

Whole vectors n_f and whole numbers d_f, of polynomial size, such that
- (2.1) n_f = K b_f + (at most E), with K large against E, and d_f = L (S + (between 0 and M)), S large against M;
- (2.2) for every triangle xyz the point v with n_x.v = d_x, n_y.v = d_y, n_z.v = d_z is whole.
By (2.1) det(n_x,n_y,n_z) < 0 and n_w . v < d_w for every other w: both are polynomials in the data that are nearly K^3 (S) times those of b. So the points v_i (i a corner of p, xyz = F(i)) satisfy n_f.v_i <= d_f, with equality exactly for I(i,f).

**(2.3) Then the v_i have the same faces as p.** Let u expose S, i in S, F(i) = {x,y,z}, u = a n_x + b n_y + c n_z. The edge xy of the triangulation has a second triangle, that is, a corner j on x and y but not on z. u.(v_j - v_i) = c (n_z.v_j - d_z), so c >= 0; likewise a, b >= 0.
So S = the corners on those of x, y, z that have a positive coefficient. The converse (sum the n_f over A) is clear. Compare with (1.3).

## 3. Few earlier neighbours

**(3.1) Every non-empty set A of faces contains one with at most six neighbours in A.** The three orders of the earlier proof give each f at most three parents, and every edge but the outer three joins a face to one of its parents; the outer corners need no parent. So A spans at most 3|A| edges.

So V can be built up one face at a time so that each new f has at most six earlier neighbours, hence at most six triangles f g h with g, h earlier (g determines h). The number of sides of f plays no part.

## 4. Small primes: seven colours

Let Y be a number to be chosen, L = 60^3, P = L * (product of the primes up to Y). Give each new f a colour c_f in {0,...,6} different from its earlier neighbours', and ask

- (4.1) n_f = (1, c_f, c_f^2) mod P.

For a triangle, D = det(n_x,n_y,n_z) = V + P m with V = (c_y-c_x)(c_z-c_x)(c_z-c_y), a non-zero divisor of L. So D = V e, where **e = 1 modulo every prime up to Y**: all prime factors of e are larger than Y ("big").

## 5. Big primes: the step

Suppose n_g, d'_g are chosen for the earlier faces, with |n_g| <= H, and
- (5.1) any two and any three of the n_g are independent;
- (5.2) no big prime divides all of n_g; if g, h are neighbours, no big prime divides all of n_g x n_h.
Let f be new, beta = K b_f + (1, c_f, c_f^2), where K is a multiple of P, so that (4.1) holds for beta. Consider the matrices A: the identity; v -> n_g x v for the at most 6 earlier neighbours; v -> (w.v, w'.v) for two different triangles fgh, fg'h' with w = n_g x n_h, w' = n_g' x n_h'.
At most 43. By (5.1), (5.2) each is non-zero modulo every big prime, and of rank >= 2. **We need n_f = beta mod P, near beta, with**
- (5.3) *A n_f is non-zero modulo every big prime, for all these A*, and det(n_g,n_h,n_f) != 0 for all earlier g, h, and det(n_g,u_g,n_f) != 0 for every earlier g, where u_g is a fixed vector not parallel to n_g.
Then (5.1), (5.2) are kept, and for two triangles at f the numbers e, e' have no common prime factor.

*Three choices of one number each.* For a number r write c(r) = (r, r^2, r^3).
1. beta' = beta + P c(r1), such that A beta' != 0 for all A and det(n_g,n_h,beta') != 0 for all g, h.
2. u = c(r2), such that A beta' x A u != 0 (possible: rank >= 2), and A u is non-zero modulo each big prime that divides A beta'.
3. n_f = beta' + r3 P u, such that det(n_g,n_h,n_f) != 0, and A n_f is non-zero modulo each big prime that divides A beta' x A u.
In 3 all other big primes are harmless: if p divides A n_f = A beta' + r3 P A u, it divides A beta' x A u. And in 3, A beta' + r P A u = 0 mod p for all r is excluded by 2.

**(5.4) Such r exist below B = Y + (a multiple of N^2), if B^14 H^9, say, is at most 2^(cY) and Y >= 2^(c'c).** Each condition says that a non-zero polynomial of degree <= 3 does not vanish at r (at most 3 N^2 + 3 N + 43 polynomials), or that
a polynomial of degree <= 3 that is non-zero mod p does not vanish mod p at r: each p forbids at most 3(B/p + 1) values. The primes in question are > Y and divide one of 43 given non-zero numbers of size at most 2^(cY), so there are k with Y^k <= 2^(cY) for each of these:
k <= cY / log2 Y. For Y large enough, 43 * 3 * k (B/Y + 1) <= B/2.
**No circle:** r is below B whatever the size of the n_g, so |n_f - K b_f| <= E for one E = E(P,B) and all f, and H = 2 K max|b|, K = poly(E, N), are fixed in advance. log2 H <= (constant) (Y + log2 N), so Y = (large constant) * log2(2N) will do, and 2^Y is a power of 2N.

## 6. The right-hand sides

At the new f choose d'_f in [S, S+M), M = (6H^3)^6, as follows. For a triangle f g h with g, h earlier and w = n_g x n_h, D = V e as in 4. By (5.2) there is a whole vector a with a.w = 1 mod e. Ask
- (6.1) d'_f = - a . (d'_g n_h x n_f + d'_h n_f x n_g) mod e.
At most six congruences with coprime moduli: solvable. Then X = d'_f w + d'_g n_h x n_f + d'_h n_f x n_g is 0 mod e: a.X = 0 by choice; n_g.X = d'_g D = 0, n_h.X = d'_h D = 0, so w x X = 0; and X = (a.w) X = w (a.X) - a x (w x X) = 0.
So with d = L d' the corner is L X / D = (L/V) X / e, whole. Its size is at most 6 L (S+M) H^2, a power of N. QED
