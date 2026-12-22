# Triangulated polyhedra fit on a polynomial grid

**Theorem.** There is a constant C such that every simplicial 3-polytope with n corners has a combinatorially equivalent one whose
corners have whole-number coordinates between 0 and n^C.

The whole proof is checked in Lean, with C = 2281; the Lean files follow the sections below. Conventions: V the corners, n >= 4; a0, a1, a2 the corners of one
facet, the *outer* one; inner = not one of a0, a1, a2; {i,j,k} = {0,1,2}; area2 = twice the signed area; a tripod, a leg and so on are sets of corners.

## 1. The polytope as an oriented triangulated sphere

T(x,y,z) means: xyz is a facet, seen counterclockwise from outside. From convexity alone (supporting functionals):
T is invariant under rotation; for an edge xy there is exactly one z with T(x,y,z), and T(y,x,w) for some w != z; the neighbours of x form one
cycle y -> z with T(x,y,z) (the *link*); the graph is connected.

**Counting (1.1).** For any linear order on V let s(v) = number of (y,z) with T(v,y,z), y < v < z. Going round the link, s(v) is also the
number with z < v < y, and s(v) >= 1 when v has a lower and a higher neighbour. Every facet has one middle corner, so 2 sum s(v) = #facets.
For the order of a generic linear functional on the polytope, s(v) <= 1 (the facets at v that cross the level of v give
vectors r in the plane of the level, each on a supporting line that has the others strictly on one side; there cannot be three) and
s(v) = 0 exactly for the top and the bottom corner (a local maximum is the maximum). So #facets = 2n-4 and

   sum_v s(v) = n-2 for EVERY linear order on V.                                          (1.2)

## 2. A good order of the corners

Fix a facet, the outer one, with corners a0,a1,a2. **There is an order v1=a0, v2=a1, ..., vn=a2 in which every corner but a0,a1 has at least two
lower neighbours and every corner but a2 has a higher one.**
Build it from below. U = corners placed, R = the rest, both connected. (R = V-{a0,a1} is connected: a component K has a0 or a1 as neighbour, then all of
link(a0)-a1, or link(a1)-a0; each link minus one point is connected, and it follows that K contains both.) Look for z in R, z != a2 (if R is not just {a2}), with at
least two neighbours in U and R-z connected.
- (a) *If K is a non-empty subset of R whose neighbours lie in K, U and at most one more corner z, then some corner of K has two neighbours in U.* If
  not, let k in K have a neighbour u in U. In link(u) the corner next to a corner k' of K is adjacent to k', so it is in K or is z, never in U
  (k' has only one neighbour in U). z occurs once in the link cycle, so all of link(u) is in K+z and u has no neighbour in U, against U connected with
  two or more corners. If no corner of K has a neighbour in U, then link(z) is inside K in the same way and K+z is closed under adjacency: impossible.
- (b) Suppose no z works. Then for each z in R with two neighbours in U there is a non-empty K in R-z, with no edge to the rest of R-z and a2 not in K.
  Take (z,K) with |K| smallest. By (a) some z' in K has two neighbours in U; z' != a2, so R-z' = A + B without edges between. One of A, B misses z, call it
  A. Then A∩K has neighbours in R only in itself and z', and misses a2; it is smaller than K, so it is empty. So A lies outside K+z and has no edge to K, and
  then none to the rest of R: against R connected.

By (1.2), as only v1 and vn are local extremes, s(v)=1 for every other v: the lower neighbours of v are consecutive in link(v), and so are the higher ones.

## 3. Three orders

**There are three linear orders <0,<1,<2 on V with a_i the largest in <i, such that**, writing
  y in C_i(x)  if  x <i y, y <j x, y <k x:
- (O1) no two corners x != y have x <i y for all three i. So for x != y exactly one of the six statements "y in C_i(x)", "x in C_i(y)" holds.
- (O2) every inner x has C_i(x) non-empty (a_i is in it). Let p_i(x) be its <i-smallest element (the i-parent).
- (O3) every edge except the three outer ones joins an inner corner x to some p_i(x).

*Proof.* <2 is the order of section 2. Insert the corners one by one in it into <0 and <1, starting with a0 <1 a1, a1 <0 a0. Let B be the corners already
placed that are a0, a1 or have a neighbour not yet placed. An edge between placed corners is a border edge if one of its facets has its third corner not yet placed. Invariants:
 (K1) for x in B and any placed u != x: u >0 x or u >1 x (so on B the orders <0 and <1 are opposite);
 (K2) no element of B lies between the two ends of a border edge in <1.
Add v, with lower neighbours L, |L| >= 2, a path in link(v). The edges of this path are border edges (their facet with v), all of L is in B, so by (K2) L is a run
of consecutive elements of (B,<1), its ends in <1 being the ends of the path, u' the smallest and u'' the largest. Insert v just above u' in <1 and just above u'' in <0. An inner
element x of L has both facets of the edge vx below v, so all its neighbours are now placed (s(x)=1) and it leaves B. (K1), (K2) are kept: x in B, x not strictly between u' and u'', is
<=1 u' or <=0 u''. If u <0 v and u <1 v, then u <=1 u' and u <=0 u'' <0 u', so u = u' (no) or (K1) fails for u'. This is (O1). p_0(v)=u': if u in C_0(v) then u <=1 u',
so by (K1) u >=0 u'. In the same way p_1(v)=u'', and p_2(x)=v for the inner elements x of L; later corners are higher in <2 and change nothing. QED

## 4. Sectors

P_i(v) = v, p_i(v), p_i(p_i(v)), ..., a_i. Along it <i goes up and <j,<k go down; C_i is transitive, so P_i(v)-v lies in C_i(v). Let
  L(v) = P_0(v)+P_1(v)+P_2(v),   S_i(v) = { u : C_i(u) meets P_j(v)+P_k(v) }.

- (4.1) *V is the disjoint union of L(v), S_0(v), S_1(v), S_2(v).* Cover: let u not in L(v). If v in C_i(u), u is in S_i(v). Else u in C_j(v); let w be the last corner of
  P_j(v) with u in C_j(w), w'=p_j(w). Then u >j w', u not in C_j(w'), so w' is in C_i(u) or C_k(u). Disjoint: w in C_i(u), w' in C_k(u), w in P_j+P_k(v), w' in P_i+P_j(v). If w is in P_k(v)
  then u >k w >=k v >=k w', no. If w' is in P_i(v) then w <=i v <=i w' <i u, no. Both on P_j(v): w >i u >i w' puts w' after w, w' >k u >k w puts it before. L(v) misses
  S_i(v) by the same comparisons.
- (4.2) *u in S_i(v), j != i: p_j(u) is in S_i(v) or in P_j(v).* Let w in C_i(u), w in P_j+P_k(v), u'=p_j(u). If u' in S_j(v), w' in C_j(u'), w' in P_i+P_k(v): w <j u <j u' <j w' <=j v gives
  w in P_k(v), w' <i u' <i u <i w <=i v gives w' in P_k(v), and w <j w' puts w after w', so w <i w', no. If u' in S_k(v), w' in C_k(u'), w' in P_i+P_j(v): w' <i u' <i u <i w <=i v gives w' in P_j(v), and w' after w if w is
  in P_j(v); so w' <k u, w' <i u, hence w' in C_j(u) and w' <j u'=p_j(u), no. If u' in P_i(v)-v: u' >i v >=i w >i u, no. If u' in P_k(v)-v: w <j u <j u' <j v, so w in P_k(v), w >i u >i u' puts w before u', then w >j u', no.
- (4.3) *u in S_i(v): p_i(u) is not in S_k(v), k != i.* Let u'=p_i(u), w in C_i(u) as before, so u' <=i w; w' in C_k(u'), w' in P_i+P_j(v). w' <i u' <=i w <=i v so w' in P_j(v), after w if w is in P_j(v); so w' <k u; w' <j u' <j u; so
  w' in C_i(u) by (O1), and w' <i u', no.
- (4.4) *No edge joins S_i(v) and S_k(v)*, by (4.2), (4.3), (O3).
- (4.5) *u in S_i(v) gives S_i(u) inside S_i(v)*, and u is not in S_i(u): by (4.2) P_j(u), P_k(u) lie in S_i(v)+P_j(v)+P_k(v), and C_i is transitive.
- (4.6) *If u is in S_i(v), then a path P_a(u) that has left S_i(v) never comes back*: for a != i by (4.2); for a = i because p_i(x) in S_i(v) gives x in S_i(v) (transitivity).
- (4.7) *If x_j in C_j(v), x_k in C_k(v), then x_j and x_k do not both lie on one path P_i(z).* If x_k is after x_j then x_k <k x_j <k v <k x_k.
- (4.8) *The three corners of a facet do not all lie on one path P_i(z)*: for x, y, w in this order, x and w are adjacent, w in C_i(x), so w = p_i(x) by (O3), but y comes in between.

## 5. The tripods

A region X is a set of inner corners; the first is the set of all of them, with threshold t = half its size, rounded down. For a region X choose v in X as below; Q = X∩L(v) is a
**tripod** with centre v; its three legs are the pieces of P_i(v) from v to the first corner x_i outside X (4.6), its *ends* x_0,x_1,x_2 are not in X. The regions of the
next depth are X∩S_i(v). *Choice of v:* if some |X∩S_i(v)| > t, take the pair (v,i) with this number smallest; otherwise any v. When a region has size <= t, replace t by half its size.
**Depth.** X∩S_i(v) and X∩S_k(v) cannot both be larger than t. If Y = X∩S_i(v) is, no u in Y has |Y∩S_i(u)| > t, by (4.5) and the choice. So after at most 4 steps the size is at most t, and the depth is
D <= 4 log2(n) + 4. Each inner corner x lies in exactly one tripod Q(x), of depth d(x) in 1..D; put d=0 for the outer corners.
- (5.1) an end of a tripod of region X lies in L(v') for the centre v' of a region containing X, so it has smaller depth;
- (5.2) if x, y are adjacent and d(y) <= d(x), then y is outer or x is in the region of Q(y) (by 4.4).

A *closed leg* is a leg with its end. Two different corners lie together on at most one closed leg.

**Climbing.** Call three different corners *good* if they are not all on one closed leg and there is an inner z such that each of them is outer or z is in the region of its tripod. A facet is good, except the outer one (4.8; z = its deepest corner).
Let d be the largest depth in a good triple. The corners of depth d are in one tripod Q. They can be moved, by disjoint paths inside Q, to different ends of Q such that the new triple is good:
- the three ends are different and not all on a closed leg (4.7). If three corners are in Q they are not all on one leg, and can go to the three ends.
- one corner p in Q, two others q, r: if q, r lie on a closed leg, take an end not on it; otherwise any end other than q, r.
- p, p' in Q, one other q. If p, p' are on different legs, any two ends can be reached, choose two that are good with q. If both are on leg 0, p further out, then q != x_0; p goes to x_0 and p' through the centre to x_1 or x_2: if q is one of these take
  the other; else if both choices were bad, x_0 and q would lie on one closed leg with x_1 and x_2.

## 6. The weights

Masses: m(x) = 1 + deg(x) + sum of m(Q') over the tripods Q' that have x as an end, m(Q) = sum of m(x) over x in Q (defined from the deepest tripods up). Each corner passes its mass to three ends, so
all masses are at most M0 = 7n 3^D, a fixed power of n.
On the leg v=y_0,y_1,...,y_s=x_i of Q put a(y_0)=a(y_s)=m(Q), a(y_t)=m(y_t) otherwise, and give the edge y_t y_(t+1) the conductance
  c = m(Q)^2 / (a(y_t)+a(y_(t+1))),  resistance r = 1/c.
All other edges get conductance 1 (4.8 shows that no edge is a leg edge twice: x -> p_i(x), with x in Q(x), determines it). Facts, for each tripod Q:
- (6.1) each leg has total resistance at most 4/m(Q); its first and its last edge have resistance at least 1/m(Q), so conductance at most m(Q);
- (6.2) for x in Q the edges at x that are not leg edges of Q have total conductance at most m(x) (an edge of a leg of Q' ending at x has conductance at most m(Q')); in all at most m(Q) for Q;
- (6.3) both edges of a leg at an inner corner p of the leg have resistance at least m(p)/m(Q)^2;
- all conductances lie in [1/2, M0^2] up to a constant.

## 7. The drawing has no small face

For positive conductances c on the edges let X_c : V -> R^2 be the drawing with a0,a1,a2 at (0,0),(1,0),(0,1) (orientation chosen so that inner facets should be positive) and each inner corner at the c-weighted
mean of its neighbours. D_f(c) = area2 of the facet f in it.

**(7.1) D_f(c) >= 0 for every inner facet f and all positive c** (Tutte). By continuity it is enough for c in a dense set. D_f is a rational function of c, and not zero, since by section 5 there
are disjoint paths from f to a0,a1,a2, and D_f tends to +-1 when their conductances go to infinity. So we may assume D_f(c) != 0 for all f. Let uv be an edge with u inner,
T(u,v,w), T(v,u,w'), and suppose w, w' are strictly on the same side of the line uv. Take a linear function h, equal on u and v and larger on w, w'; order V by h, ties broken so that v < u. Every inner corner x has
a neighbour with a different value (its facets are not flat), so by the mean property both a higher and a lower one; the middle one of a0,a1,a2 has both too. By (1.2) s = 1 for all inner corners. But around u the link reads w' (higher), v (lower), w (higher), and there
is another lower neighbour, so s(u) >= 2. So neighbouring facets have the same sign, and the facet at the edge a0a1 is positive.

**(7.2) One step.** Let e=xy be an edge, phi a function on V, zero on the outer corners, with phi(x)=1, phi(y)=0, and E = sum over edges other than e of c (difference of phi)^2. Then for M >= c_e, with c' = c except c'_e=M,
  D_f(c) >= c_e/(c_e+E) D_f(c')  for all inner f.
Let c^s be c with c_e replaced by s in (0,c_e). With u the solution of the equation L u = 1_x - 1_y for c^s (u = 0 on outer corners) and R = u(x)-u(y), X for the conductance s+t on e is X_(c^s) - t/(1+tR) u (X(x)-X(y)), so D_f is an affine
function of t/(1+tR). So D_f(c) = (1-q) D_f(c^s) + q D_f(c') with q >= (c_e-s)R/(1+(c_e-s)R), and R >= 1/(s+E) by Cauchy-Schwarz. Use (7.1) and let s go to 0.

**(7.3) Raising the paths.** Let f be an inner facet. Climb from it to the outer corners (section 5) and raise the conductances of all edges on the paths to a very large M, tripods of smaller depth first; the corners
already joined to a0,a1,a2 in this way are called *grounded*. In a tripod Q (all ends grounded), use (7.2) with functions phi supported on Q, zero on grounded corners. Raise each path from its grounded end inwards; at the step with edge e = xy, y grounded:
- *Constant cost.* If a piece J of legs contains x, no grounded corner, and is joined to the rest of the legs, apart from e, by at most two leg edges, each the first or last edge of a leg, take phi = 1 on J, 0 elsewhere: E <= 3m(Q). If this holds for all edges
  of a path inside at most two legs, the product of the factors 1/(1+rE) is at least exp(-3m(Q) * 8/m(Q)) = e^(-24).
- Paths in Q that go through the centre are raised first (there is at most one that needs it). From the end x_e to the centre: J = the part of leg e from x to the centre. From the centre out along the leg to p': J = the part from x to the last corner before the end of that leg.
  Then the paths that go straight out along their leg from p: J = the part from x to the centre, or if the centre is grounded, to the corner next to it.
- *The gap.* The one case left: p and p' on the same leg, p' (not the centre) grounded through the centre, p goes straight out. Let g_0 be the resistance between p' and p along the leg, g the resistance from p' to x. phi falls linearly in resistance from 1 at x to 0 at p': E <= 1/g + m(Q),
  and the factor is at least g/(g+r) * 1/(1+r m(Q)). The product telescopes: at least g_0/(4/m(Q)) e^(-4) >= m(p)/(4 m(Q)) e^(-4) by (6.3).

So a tripod costs at most a constant factor kappa and one factor m(p)/m(Q), for one of the corners p of the triple in Q. The new place of p has mass at least m(Q), or is outer. So with w = mass, or M0 for outer corners, the product of w over
the triple absorbs these factors, and by induction on the depth D_f(c) >= kappa^D M0^(-3) D_f(c^M), where c^M has the paths raised. For M large D_f(c^M) >= 1/2: the energy of X is bounded independently of M, so along raised edges X is nearly constant and the corners of
f are near three different outer corners (up to sign, and D_f >= 0). Hence

  **D_f(c) >= delta := kappa^D M0^(-3)/2, at least a fixed negative power of n, for every inner facet f.**

## 8. Lifting and rounding

Write p_x for X_c(x). For neighbouring inner facets f = (u,v,w), g = (v,u,w') look for affine functions A_f on the plane with
  A_g - A_f = - c_uv area2(u,v,.)      (*)
(positive on the side of g). Around an inner corner x the right sides add up to zero by the mean property. **(8.1) So A exists.** By linear algebra it exists unless there is an antisymmetric function z on directed edges, zero on
the outer ones, with z(x,y)+z(y,w)+z(w,x)=0 on inner facets, and not orthogonal to the right side. But such z is phi(y)-phi(x): define phi along the order of section 2, the lower neighbours of v being joined by facets at v. phi is constant on
the outer corners, and the pairing is the sum over inner x of phi(x)-phi(a0) times the sum around x, which is zero.
Around x all A_f(p_x), f at x, agree by (*); call this value h(x), and normalise h(a0)=h(a1)=h(a2)=0 by an affine function.

**(8.2) If p_x lies in the closed inner triangle f, then x is a corner of f.** Suppose it is not. Take a point b inside f, different from p_x, and q = (1-e) p_x + e b with e > 0 small. Let l be a linear
function that is zero on the line through p_x and b. For a directed edge (u,v) let chi(u,v) = 1 if l(u) < 0 <= l(v) and area2(u,v,q) > 0, chi(u,v) = -1 if l(v) < 0 <= l(u) and area2(u,v,q) < 0, and 0 otherwise. So
chi(v,u) = -chi(u,v), and for a triangle with positive area the sum of chi over its three edges is 0 or 1, and it is 1 if q is strictly inside. Over all facets, the outer one included, everything cancels, so the
sums of the inner facets add up to at most 1. The facet f contributes 1. Going round the link of x, l changes from negative to non-negative somewhere (for inner x by the mean property, for outer x because b is
inside the outer triangle); this gives an inner facet at x that also contributes 1 if e is small. It is not f: contradiction.

**(8.3) If x is not a corner of f, then A_f(p_x) <= h(x) - c_min delta.** By (8.2) p_x is strictly behind some edge uv of f. This is not an outer edge, so there is an inner facet g behind it, and A_g(p_x) > A_f(p_x) by (*). If x is a corner of g, the gain is c_uv D_g >= c_min delta
and A_g(p_x) = h(x). If not, go on from g; the values grow, so this ends. Each step gains at most 3 c_max, so also A_f(p_x) >= h(x) - 3 c_max n^3, and |h| <= 3 c_max n^3 follows with p_x = sum b_i a_i.

**(8.4) h(x) <= -c_min delta^2 for inner x.** Take a facet f at x and p_x = sum b_i a_i with b_i >= 0, sum b_i = 1. Then h(x) = sum b_i A_f(a_i), where A_f(a_i) is 0 if a_i is a corner of f and at most -c_min delta if not. Writing D_f as a determinant
and expanding it along x gives D_f <= sum of b_i over the a_i not in f.

So the points (p_x, h(x)) have all facets of T as facets, and det(u,v,w;x) is at least eta = c_min delta^2 (up to a constant) in absolute value, with the right sign, for every facet uvw and every other x. Multiply by K and round down: the determinant is at least K^3 eta - O(K^2 (n^3 c_max)^2), positive for K a fixed power of n.
Shift to make the coordinates non-negative. These are the integer points.

**(8.5) No other faces.** Let q be points in space for which every facet of T has all other corners strictly on its inner side. Then the faces are the empty set, the whole, and the subsets of facets. Subsets of facets are faces: facets are, an edge is the intersection of its two facets,
a corner is an intersection of edges. Conversely let S, not empty and not everything, be the set where a linear function l is largest, and x in S.
- *If xy is an edge of T with y in S:* let w, w' be the third corners of its two facets. Modulo the line xy every other corner is a positive combination of w and w'. So if w and w' are both in S, everything is; if at most one of them is, S is inside one of the two facets.
- *If no neighbour of x is in S,* then S = {x}. For take v that is not x and not a neighbour of x, and let N be the function of a facet at x, zero on that facet and positive elsewhere. Let y be the neighbour of x with N(y)/(l(x)-l(y)) largest, mu this value. Then mu (l(x) - l) - N is zero at x and y and
  not negative at the neighbours of y in the link of x, so it is not negative anywhere (by the same positive combinations), and mu (l(x)-l(v)) >= N(v) > 0.
This applies to the given polytope and to the new points, so they have the same faces. QED
