# Every tree has a planar straight-line grid drawing of linear area

**Theorem.** There is a constant C such that every tree with n vertices can be drawn with its vertices on distinct points of a
W x H integer grid, W H <= C n, edges straight, no two edges meeting except at a common end.

The whole claim is proved in Lean (`Statement.lean`, `Proof.lean`). This file is the same argument for a reader; where the two
differ in a detail, the Lean files count. Which file holds which section: 2.1 `Tri`, 2.2 `Subdiv`, 2.3 `BoxTri`, 3 `Stack`,
4 `Greedy` and `Scale`, 5 `Star`, 6 `Path`, `Fill` and `Final`, 1 `Main`; `Num` has the powers, `Graph` turns a tree graph into a
rooted tree. The constant is not computed; it is astronomically large.

## 0. Conventions
Rooted trees; w(T) = number of vertices; a *forest* F is a list of trees, w(F) the sum. x to the right, y downwards.
Powers of h or D below are rounded to integers where needed. gamma = 0.01. C0 is a large constant, chosen last.
g(x) = 2x - x^(1-gamma). A tree of weight s has *mass* x = C0 s and *need* g(x). Always x >= C0. g is increasing and x <= g(x) <= 2x.

**Hang(F; R).** For a region R of points with x, y >= 1: the tree with root O = (0,0) and child forest F has a planar drawing with root at O and all
other vertices in R. Box(F; L, d): R = {1 <= x <= L, 1 <= y <= d}. Tri(F; p, q): R = {x, y >= 1, x/p + y/q <= 1}, p, q > 0 real.
Box is symmetric in L and d. An integer matrix of determinant +-1 carries planar drawings to planar drawings.

**Chain(F_0..F_{k-1}; l, h)**, k >= 2: the caterpillar with path v_0..v_{k-1} and forest F_i hanging from v_i has a planar drawing in
0 <= x <= l, 0 <= y <= h, v_0 = (0,0), v_{k-1} = (l, 0) or (l, h), and no other vertex in the column x = l.

## 1. Main induction
**Proposition.** Let h <= l <= h^4, h >= h_0.
(T) If g(C0 (1 + w(F))) <= h l then Box(F; l, h).
(P) If k >= 2 and g(C0 (k + sum w(F_i))) <= h l then Chain(F_0..F_{k-1}; l, h).
By strong induction on h l. The theorem is (T) with h = l about sqrt(2 C0 n) + 1.

**Base, h < C0.** Then s < l (g(x) >= x), and log2 l + 2 < h. The standard drawing works: path vertices in one row, from left to right; the other
children of a vertex side by side below it, roots in the next row, each drawn the same way along its heavy path; w(T) columns and log2 w(T) further rows.
For (P) the last vertex goes to the corner (l, 0) and its children to the left of it.
From now on h >= C0, so h is as large as we like.

## 2. Triangles
**2.1 Split.** Let 1/r = 1/p + 1/q. If Tri(F1; p, r) and Tri(F2; r, q) then Tri(F1 + F2; p, q).
*Proof.* Use (x,y) -> (x+y, y) and (x,y) -> (x, x+y). The images lie in the open cones 0 < y < x and 0 < x < y; the functional x/p + y/q pulls
back to x/p + y/r and x/r + y/q. Edges at O of the two parts have different directions. []

**2.2 Subdivision.** Let D' >= 1, K' >= 4, p, q >= D' K'. There are finitely many triangles (p_j, q_j) with p_j, q_j in [D', D' K'], total area at least
(1 - 4/K') pq/2, such that Tri(F_j; p_j, q_j) for all j implies Tri(sum F_j; p, q).
*Proof.* Write a = 1/p, b = 1/q, phi = 1/(D' K'). Split (a, b) into (a, a+b), (a+b, b) while a + b <= 1/D'. It stops, since a + b grows by at least the
least starting value. A final triangle has a, b <= 1/D' < a + b; keep it if a, b >= phi, else drop it. The dropped area is at most V(a,b), where
V = 2 D' phi/(ab) if a, b < phi; V = D'/a if a < phi <= b; V = D'/b if b < phi <= a; V = 0 if a, b >= phi.
Indeed V(a,b) >= V(a,a+b) + V(a+b,b): if a + b < phi, equality since 1/(ab) is additive; if a, b < phi <= a+b, the right side is D'(1/a + 1/b) = D'(a+b)/(ab) <= 2 D' phi/(ab);
the other cases are equalities. A dropped final triangle has say a < phi, then b > 1/D' - phi >= 1/(2D') and its area 1/(2ab) <= D'/a. (Both < phi is impossible.)
At the start V = 2/(K' a b) = (4/K') pq/2 (for a or b = phi use V <= the same bound). []

**2.3 From a box to triangles.** Let g0 >= 1 and P = floor(L/g0), Q = floor(d/g0) >= 1. There are finitely many triangles with all legs >= g0 and total area
P Q g0^2, such that Tri(F_j; p_j, q_j) for all j implies Box(sum F_j; L, d).
*Proof.* Cut the box P g0 x Q g0 by the diagonal through (P, Q). On the part below, the functional is y/(Q g0), on the other x/(P g0). Both are <= 1/g0 at
(1,0) or (0,1) and at (P,Q). A cone with linear functional f splits into unimodular cones at lattice points of the closed triangle spanned
by its two generators (Euclid: shear (x,y) -> (x-y, y) or (x, y-x) lowers P + Q; the new ray (1,1) is a convex combination of the generators, up to a factor <= 1), so f <= 1/g0 on every ray used. []

## 3. Children in one triangle
Let D be large, K = D^0.05, sigma(D) = D^1.85, D' = D^0.77 (so sigma(D') = D^1.4245 and D'K(D') <= D), eps = D^-0.05, eta = D^-0.024.

**3.1.** Let p, q in [D, D K] and let F have masses x_i in [sigma(D'), sigma(D)] with sum (1 + eps) g(x_i) <= (1 - 2 eta^2) pq/2. If (T) holds for strips of area
<= 2 D^2 K^2, then Tri(F; p, q).
*Proof.* Stack the children along the column x = 1. A(y) = p y - p y^2/(2q) = (pq/2)(1 - (1 - y/q)^2) is the area above row y. Start at y = 1. Child i with its root at (1, y),
t = 1 - y/q: give it t_i = ceil((1 + eps/2) g(x_i)/(p t)) rows and l_i = floor(p (t - t_i/q)) - 1 columns, that is the rectangle [1, 1 + l_i] x [y, y + t_i],
root in the corner. The next child starts at y + t_i + 1. Its corner (1 + l_i, y + t_i) lies in the triangle.
As long as A(y) <= (1 - eta^2) pq/2 we have t >= eta, so t_i/(q t) <= 5 D^-0.102 and l_i t_i >= (1 + eps/2)(1 - eps/4) g(x_i) >= g(x_i); also
D^0.37 <= t_i <= D and D^0.95 <= l_i <= D^1.05, so (T) applies. And A grows by at most (t_i + 1) p t <= (1 + eps/2) g(x_i) + 2p <= (1 + eps) g(x_i),
since p <= D^1.05 is far below eps sigma(D'). With A(1) <= p <= eta^2 pq/2 the condition on A(y) holds throughout.
The edges from O to (1, y_i) lie in 0 <= x <= 1 and meet x = 1 only at their ends. []

## 4. Many triangles, all sizes
G_D(x) = 2x - x^(1-gamma)/2 - x D^-0.03.

**4.1.** Let D >= D_0. Triangles (p_j, q_j) have legs in [D, D K]; a forest F has masses x_i <= sigma(D); sum p_j q_j/2 >= sum G_D(x_i) + 2 D^2 K^2; (T) holds for strips of area
<= 2 D^2 K^2. Then F is a union of F_j with Tri(F_j; p_j, q_j).
*Proof.* Induction on D. Call a child big if x_i > sigma(D'). (If D' < D_0 all children are big, since x_i >= C0 > sigma(D_0).)
Put big children into the triangles, one triangle after the other, as long as 3.1 allows. A triangle that is closed because the next child does not fit has
(1 + eps) sum g(x_i) >= (1 - 2 eta^2) pq/2 - 3 sigma(D), so pq/2 <= (1 + 4 eta^2) sum g(x_i) <= sum G_D(x_i) over its children:
the last step needs x^-gamma/2 >= D^-0.03 + 8 D^-0.048 for x <= D^1.85, true as x^-gamma >= D^-0.0185. So the triangles do not run out. One more triangle is partly used;
its area is <= D^2 K^2/2. The untouched ones have area >= sum over small children of G_D(x_i) + 1.5 D^2 K^2. Subdivide them (2.2 with D', K' = K(D')).
The new area is >= sum G_D(x_i)(1 - 4/K') + D^2 K^2 >= sum G_{D'}(x_i) + 2 D'^2 K'^2, because G_D(x) - G_{D'}(x) = x (D'^-0.03 - D^-0.03) >= 8 x D'^-0.05. Use 4.1 for D'. []

## 5. One vertex with small children
Let h >= C0, lambda = 2 - h^-0.019, m = 6 log2 h + 4, d = h - m.

**5.1.** Let all masses in F be <= h^1.32, total x, and assume the Proposition for smaller areas than h l. If h^0.25 <= L <= l and L >= lambda x/d + h^0.25 then Box(F; L, d).
*Proof.* *Narrow, L <= h^0.8.* By (T) for the strip d x L: L <= d <= L^4, and g(C0 + x) <= 2 C0 + (2 - h^-0.018) x <= L d, since x <= L d <= h^1.8 and h^0.25 d >= 2 C0.
*Wide.* 2.3 with g0 = h^0.76, then 2.2 with D = h^0.72, K = h^0.036, then 4.1 (sigma(D) = h^1.332). The area left is at least
L d (1 - 3 h^-0.03) and 2 D^2 K^2 = 2 h^1.512 <= L d h^-0.2. Enough, since sum G_D(x_i) <= (2 - h^-0.0132/2) x <= (1 - 4 h^-0.03) lambda x. []

## 6. Filling a strip
X0 = h^1.3 (mass of a *large* tree), X1 = h^1.34, B = h^0.25 + 2. A *state* is a column x, a side (top or bottom) and margins j1, j2: only the rows
j1..h-j2 may be used, and the current path vertex sits in the first or last of them. All statements are symmetric in top and bottom.
Level t: every hanging tree has weight < 2^t, and j1 + j2 + t <= m.

**6.1 (vertex).** A vertex v in state (x, side) with forest F of mass W, level t. All of F can be drawn in columns x+1..x+c, in the rows of the state except the row of v,
c <= lambda W/d + B (1 + n), n = sum of n(T) over the large trees T in F, n(T) as in 6.2 at level t - 1.
*Proof.* Small trees: 5.1, a box right of and below v (above, if v is at the bottom), width ceil(lambda x/d + h^0.25). Then the large trees one after the other, each with its root in the row next to
the row of v and drawn by 6.2 along its heavy path with that margin raised by 1. v sees all these roots between the two rows. []

**6.2 (path).** A path v_0..v_k with forests F_i, total mass X, level t, state (x, side), v_0 at this place. It can be drawn in columns x..x+c in the rows of the state;
c <= lambda X/d + B n with n <= 5 (t+1) X/X0 + 1; and a further path vertex in column x + c + 1, on the side where the path has ended, can be joined to v_k by an edge along that row.
*Proof.* v_i is *big* if F_i has mass >= X0. (a) v_0 big, or alone in its block: 6.1, then the rest from the next free column on, same side.
(b) Otherwise take the longest v_0..v_i without big vertices with total mass <= X1, i >= 1: by (P) it has a chain drawing in a turned strip of length h - j1 - j2
and width w = ceil(lambda x/d + h^0.25), from the side to the other side; the rest goes on from the next free column at the other side.
(P) applies: w <= d, h <= w^4 and g(x) <= (2 - h^-0.0134) x <= lambda x.
Count, by induction: for a big first vertex, with large trees of masses x_1, .. and small ones of total mass x', n <= 1 + sum (5 t x_i/X0 + 1) + 5(t+1)(X - W)/X0 + 1 <= 5(t+1) X/X0 - 2, as
1 <= x_i/X0 and W >= X0. A block is followed by nothing (n = 1), by a big vertex (n <= 1 + 5(t+1) X/X0 - 2), or it has mass > X1 - X0 - C0 >= X0 (n <= 1 + 5(t+1)(X - X0)/X0 + 1). []

**6.3 (end).** (T) is 6.1 for v = O, margins 0. (P): draw v_0..v_{k-2} by 6.2 from (0,0), put v_{k-1} in column l at the side where the path has ended, and draw F_{k-1} by 6.1 mirrored, to the left of it.
In both cases the columns needed are at most lambda X/d + B (5 (m+1) X/X0 + 4). This is <= l - 1: if X <= h^2/4 it is < 0.6 h; if X >= h^2/4, then
l >= (2 - X^-gamma) X/h >= (2 - 1.02 h^-0.02) X/h, while the bound is <= (X/h)(2 - h^-0.019 + h^-0.04). []

Here weights are < h l / C0 <= h^5, so level t <= 5 log2 h + 1 at the start and margins stay <= m.
