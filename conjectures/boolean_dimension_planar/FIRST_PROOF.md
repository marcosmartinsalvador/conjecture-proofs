# Planar posets have bounded Boolean dimension

**This is the first proof, of 1 January 2027, kept for the record.** The proof that Lean checks is [PROOF.md](PROOF.md): it is shorter, has the better constant 3922, and uses no theorem from the literature. Of the text below only section 7, the colouring lemma, is checked by Lean ([`Colour.lean`](Colour.lean)). The rest is a proof on paper, and it uses one published theorem (BMT, below). Section 9 says how it was tested.

The *Boolean dimension* of a finite poset P is the least d such that there are linear orders L_1, ..., L_d on P and a function φ: {0,1}^d → {0,1} with, for all x ≠ y:
x < y in P iff φ([x < y in L_1], ..., [x < y in L_d]) = 1. (Some authors also ask for this with ≤ and x = y. Then add the reverse of L_1 to the list: for x ≠ y the values are then never all 1, so φ(1,...,1) = 1 can be chosen freely.)

> **Theorem.** There is a constant d such that every finite poset with a planar cover graph has Boolean dimension at most d. (The proof gives d = 17854; no attempt was made to make it small.)

This answers the question of Nešetřil and Pudlák (1989) with yes; they asked it for planar diagrams, which is a special case.

> **Corollary.** The vertices of every planar digraph with n vertices can be given labels of O(log n) bits such that from the labels of u and v alone one can tell whether u reaches v.

*Proof.* Contract the strong components, take the d orders of the Theorem for the poset that is left, and give each vertex its d positions, the number of its component, and the 2^d values of φ. ∎ (Problem C of Blake, Micek and Trotter. Thorup's labels, J. ACM 2004, have O(log² n) bits.)

**One published theorem is used.**
- **BMT** (Blake, Micek, Trotter, *Boolean dimension and dim-boundedness: Planar cover graph with a zero*, J. Combin. Theory Ser. B 182, 325–369, refereed; arXiv:2206.06942, first main theorem): a poset with a planar cover graph and a unique minimal element has Boolean dimension at most 10.
  (10 is the number in version 3 on arXiv; versions 1 and 2 have 13. Only the constant d depends on it.)

Throughout, **c = 54**. This is the number of colours in Lemma 11.

## 0. Conventions

All graphs are finite. A digraph is *plane* if it is drawn in the plane without crossings. "u reaches v" means that there is a directed path, perhaps of length 0. H(v) is the subgraph of everything that v reaches.
An acyclic digraph D gives a poset (u ≤ v iff u reaches v), whose cover graph is a subgraph of D.

**Tests.** Let X, Y be disjoint sets. A *test* is a pair of maps α: X → ℝ, β: Y → ℝ with α(x) ≠ β(y) always; its answer for (x,y) is [α(x) < β(y)]. One linear order on X ∪ Y gives all its answers. A relation between X and Y *costs* k if
it is a Boolean function of k tests. (The function may depend on the instance.) The "or" of two relations of cost k and l costs k + l.

**Fact 0.** Let Q be a planar digraph, directed cycles allowed, with a vertex x0 that reaches every vertex. Let u: X → V(Q) and v: Y → V(Q) be maps such that u(x) and v(y) never lie in the same strong component. Then "u(x) reaches v(y)" costs 10.
*Proof.* Contract the strong components. Each is connected, so the graph stays planar; it is acyclic and has one source. Use BMT. ∎ By symmetry the same holds if every vertex reaches one vertex.

**The form (A,B).** A plane acyclic digraph D with a source x0; B is the set of vertices reached from x0, A is the rest, and every vertex of A reaches B.

## 1. Two reductions

**Lemma 1.** If "u reaches v" costs at most k on all digraphs of the form (A,B) (one set of k linear orders for all pairs u ≠ v), then every poset with a planar cover graph has Boolean dimension at most 2k.

*Proof.* Let P be connected, D its cover graph directed upwards. Let V_1 be the set of all elements ≥ z, for some minimal z. Let V_2 be the elements outside V_1 that lie below an element of V_1, V_3 those outside V_1 ∪ V_2 that lie above an element
of V_2, and so on, down and up in turn, until P is used up.

(1) *Let x ≤ y, x in V_i, y in V_j. If i is odd then j = i. If i is even then j is i−1, i or i+1.* Let i be odd. Then y lies above an element of V_{i−1} too (or above z), so j ≤ i. If j is even, x lies below an element of V_{j−1}, so i ≤ j; impossible, since i is odd. So j is odd, x lies below
an element of V_j, so i ≤ j+1, and i = j. Let i be even. Then j ≤ i+1. If j is even then i ≤ j as before, so j = i. If j is odd then i ≤ j+1.

(2) *If x ≤ w ≤ y and x, y are in V_i ∪ V_{i+1}, then so is w.* By (1): if w is in an odd layer, y is in the same one. If w is in an even layer, then x is not in an odd one, and so x and w are in the same one (or x ≤ w would join two even layers).

(3) Let i be odd. V_1 ∪ ... ∪ V_{i−1} is connected in the cover graph (by (2) and induction, as each element of V_j is comparable with one of V_{j−1}). Contract it to one vertex x0; for i = 1 add a new vertex x0 and an edge x0 → z instead. Delete all layers after V_{i+1}. This is a plane digraph D_i on {x0} ∪ V_i ∪ V_{i+1}.
By (1) edges between x0 and V_i leave x0, and there are none between x0 and V_{i+1}. So D_i is acyclic, x0 is a source, and D_i has the form (A,B) with B = {x0} ∪ V_i, A = V_{i+1}. By (2) it has the order of P on V_i ∪ V_{i+1}. For even i the same holds upside down.

(4) Glue all D_i with i odd together at x0. The result Q' is planar and of the form (A,B), and contains all of P. Do the same with the D_i with i even, and hang the elements of V_1 on x0 by single edges; Q'' is of the form (A,B) upside down. By (1), x < y in P iff x reaches y in Q' or in Q''.
If P is not connected, glue the digraphs of all its components at x0. ∎

From now on D has the form (A,B).

- *Pairs inside B:* Fact 0 on B, cost 10.
- *Pairs inside A:* no path leads from B to A, so a path between two vertices of A stays in A. B is connected. Contract B to one vertex; every vertex reaches it. Fact 0 upside down, cost 10.
- *From b in B to a in A:* never.
- *Which case a pair is in* is decided by three linear orders: A(σ)B(τ), A(σ)B(τ reversed), B(τ)A(σ).

What is left is the relation "a reaches b", a in A, b in B.

**Trees.** Fix a corner at x0, the *reference*. Let T be the tree of the left-first depth-first search of B: start at x0; at a vertex entered by an edge e try the out-edges that stay in B in clockwise order beginning at e (at x0: at the reference). Seen along the search, clockwise is from left to right. Let T' be the mirror image: counterclockwise, right-first.
The *contour* of T is the walk round T that starts and ends at the reference and meets the children of every vertex from left to right; it passes every corner of T once. The corners of the vertices of the subtree of v fill an interval of the contour, which begins and ends with corners of v; call it the interval of v.
For T' we also read the contour from left to right (so against the order of the search).
W(b) is the path from x0 to b in T, W'(b) the one in T'. "v is above w in T" means v ≠ w or v = w, and v lies on W(w).

- (F1) If q is on W(b), and q → r is an edge of B to the left of the edge of W(b) at q, then r does not reach b. (Otherwise b would have been found from r.) Mirrored for T' and the right side.
- (F2) If s reaches b and s is not above b in T, then all corners of b come before all corners of s in the contour of T. (When the search leaves s, b has been found; b is not above s.) For T': after.

For a in A let N(a) be the set of vertices t of B for which there is a path from a to t with all vertices before t in A.

**Lemma 2.** There are four vertices s_1(a), s_2(a), s'_1(a), s'_2(a) in N(a), for each a in A, such that: a reaches b iff a vertex of N(a) is above b in T, or a vertex of N(a) is above b in T', or b is reached from one of the four.

*Cost.* The last part costs 40 (Fact 0 on B; if b is one of the four, the answer does not matter, since then b is in N(a). For such a pair a test of Fact 0 would compare equal values; so move the value of a up by less than the distance to the next one, which changes no other answer).

*Proof.* "If" is clear. Let S be the set of minimal elements of {b in B : a reaches b}, an antichain contained in N(a). Contract the paths from a to S inside A: the plane drawing of B gets one more point, a, joined by one edge to each element of S.
These edges arrive at corners of T ("contacts") c_1 < ... < c_k, in the order of the contour. Let s_1(a), s_2(a) be the vertices of c_1 and c_k, and s'_1(a), s'_2(a) the same for T'.
Let a reach b. Then some s in S reaches b. Suppose that no element of S is above b in T or in T'. We show that s can be chosen among the four, more exactly that s is one of them.
b is not above an element s* of S in T, otherwise s ≤ b ≤ s*, so s = b = s*. So the interval of b contains no contact. The contacts cut the contour into *cells*: the open intervals between neighbours, and the outer cell, before c_1 and after c_k. All corners of b lie in one cell.

(a) *Cell rule. s is the vertex of a contact at the border of the cell of b.* Cut the sphere open along T. The contour becomes a line, with a in the half-plane above it; the star of a and the edges of B outside T become curves above the line that do not cross.
A corner that has a contact is not in the open cell, but in the closed cells on both sides of it. On a path from s to b let y be the last vertex that has a corner outside the open cell of b; it exists, since s has a contact. Let y → y' be the next edge. All corners of y' are in the open cell. If the interval of y' contains a contact, then the cell is the outer one and the interval contains c_1, so s ≤ y' ≤ s_1(a) and s = s_1(a).
Otherwise y has a corner in the closed cell: if y → y' is in T, the corner just before the interval of y'; if not, the corner at which the curve y → y' starts, since this curve does not cross the star of a. As y also has a corner outside the open cell, the interval of y contains a border point of the cell, a contact of some s*. So s ≤ y ≤ s*, s = s*.

(b) By (F2) b comes before all contacts of s in T, and after them in T'. If b is in the outer cell of T or of T', we are done by (a). So in T there is a contact just before b; let u be its vertex. By (F2) u does not reach b, so by (a) the contact just after b belongs to s. Mirrored: *in T' the contact just before b belongs to s.* We derive a contradiction.

(c) Write W = W(b), W' = W'(b). "Left of W" at a vertex q of W means: clockwise after the edge by which W enters q (at x0: after the reference) and before the edge by which W leaves q; the other edges at q are to the right. Left and right of W' are defined with the edges of W'.
Let c be the last common vertex of W and W' that reaches s (x0 is one), and d the next common vertex (c ≠ b, since s < b). So d does not reach s. Let e, e' be the edges by which W and W' enter c, and w, w' those by which they leave it. If c = x0 there are no such e, e'; then both stand for the reference.

*Claim.* *The edges that leave c and whose heads reach b all lie in the same of the two arcs between e and e'. In this arc, read clockwise, w is the first of them and w' is the last.* (If e = e' or c = x0 there is only one arc.)
If e ≠ e', let c_0 be the last common vertex before c. W[c_0,c] and W'[c_0,c] form a closed curve. W and W' do not meet it after c, so w, w' point to the side on which b lies. An edge from c to the other side cannot lead to b, since a path to b would meet the curve in a vertex that reaches c. This is the first sentence.
For the second: if the arc runs clockwise from e to e', then clockwise from e we meet w before all others by (F1), and counterclockwise from e' we meet w' before all others, by (F1) mirrored. If it runs clockwise from e' to e, then clockwise from e we first come to e' and then run through the arc from its beginning, and w is the first again; counterclockwise from e' we first come to e and then run through the arc from its end, and w' is the last again.

Take a path from c to s and let h be its last vertex on W ∪ W'. As h reaches s, h is not d and does not come after d. So h is on W or on W', from c to before d. The situation is its own mirror image (with the contact just after b in T' in the place of u), so let h be on W. Let g be the next edge of the path. It leads to s and then to b, and its head is not on W ∪ W'.
If h = c, then by the claim w, g, w' follow each other clockwise, all different. If h ≠ c, then h is an inner vertex of W[c,d] and not on W', so w ≠ w', and w comes before w' in the arc. In both cases e and e' (for c = x0: the reference) are not between w and w' (clockwise from w to w'), since w is the first and w' the last of its arc, and W[c,d] and W'[c,d] form a closed curve C. Let Ω be the side of C that lies to the right of W[c,d]
and to the left of W'[c,d]; at c these are the directions between w and w'. g points into Ω: for h = c we have just seen this, for h ≠ c it is to the right of W by (F1). So s lies in Ω.
The part of W before c, with x0 and the reference, lies outside Ω. The star of a does not meet W ∪ W' (no element of S is on it). So a and all of S lie in Ω.

(d) *W(u) passes through d.* u comes before b in T, so W(u) leaves W to the left, at a vertex p. Suppose p comes before d. Then the edge by which W(u) leaves p is outside Ω (if p comes before c, since p is outside; if p = c, since it lies clockwise between e and w; if p comes after c, since the left side of W[c,d] is outside). But u is in Ω, so W(u) meets C after p, in a vertex m. W(u) does not meet W again, so m is on W' and reaches b, against (F1).

(e) *u comes after b in T', and W'(u) passes through d.* By (d) d reaches u. Suppose u comes before b in T'. Then W'(u) leaves W' to the left at a vertex p'. If p' comes before d, then u would be found from d before the search takes this edge (F1 for u, mirrored). So W'(u) passes through d, and u and b are in the subtree of d in T'.
By (b) a contact of s lies between the contact of u and b in the contour of T', so in the interval of d, and s is in this subtree. But d does not reach s. So u comes after b in T', and the mirror image of (d) applies.

(f) *End.* The vertices of C reach d, and d reaches u. So no vertex reached from s lies on C (else s < u). So a path from s to b stays in Ω, and b is in Ω. A path from d that starts into Ω stays in Ω, and one that starts to the other side stays outside, as it does not meet C again. Let H be the union of all paths from d that start into Ω; so every vertex of Ω that is reached from d is in H. It contains u and b, as W(u), W'(u), W pass through d and end in Ω.
Let O be the face of H that contains C without d, and so everything outside Ω. At d all edges of H leave into Ω; so the edges of W and of W' that enter d lie in the same corner of H at d, and this corner is in O.
Let m be the first vertex of H on the path from s to b. So the vertices before m on this path are not reached from d, and neither are the vertices on a path from x0 to them. So these vertices lie in O, and m is on the border of O; also a is in O (joined to s), and u is on the border of O.
Choose a point ∞ in O and join it inside O to d (in the corner named above), to u and to m, by three curves that meet only in ∞ (at u and m in the corners where the edges from a and from the path arrive). Seen from ∞ these three curves have a cyclic order. m does not reach u, since s reaches m. So for every path Z from d to u in H, the vertex m lies on one side of the closed curve ∞ d Z u ∞,
and by the cyclic order it is the same side for all Z. Say it is the left side (the other case is the mirror image, with T' instead of T). Take Z = W(u)[d,u], and a path from d to m in H; let q be its last vertex on Z. q ≠ u, since u does not reach b. The next edge q → r is to the left of Z at q, and r reaches m and b.
W leaves W(u) to the right, at a vertex p that is d or comes after d. If q comes before p or q = p, then q → r is to the left of W at q, against (F1). If q comes after p, then the edge of W(u) at p is to the left of W, and its head reaches q, r and b, against (F1). ∎

So by Lemma 2 it remains to bound the cost of:

> **Tree relation.** "a vertex of N(a) is above b in T" (and the same for T').

## 2. The line form

Cut the sphere open along T. The contour becomes a horizontal line; A lies in the open half-plane above it, with its edges, and the edges from A to T end at corners of T, that is at points of the line. We call these end points *ports*; if several edges end at one corner, we take different points next to each other.
A port e at a corner of t stands for t. For every vertex t of T mark three points at its corners: at its first corner first(t) and then the point that represents t itself, before the ports of this corner; at its last corner last(t), after the ports. Then t is above b in T iff first(t) < b < last(t).
For a port e at a corner of t put f(e) = last(t), f*(e) = first(t). Then this says: e < b < f(e) or f*(e) < b < e.
The *arms* [e, f(e)] are nested or disjoint: if e < e' < f(e), then e' is a corner of a vertex t' of the subtree of t, and f(e') ≤ f(e). If several ports belong to the same t we move the right ends of their arms a little, the end of the left-most port being the right-most; so all ports, ends and points b are different, and arms stay nested or disjoint. The same holds for the arms [f*(e), e] in the mirror.

> **Line form.** A plane acyclic digraph D in the upper half-plane. Its sinks are the *ports*, points of the line with one edge each; every vertex reaches a port. Every port e has a right end f(e) > e, the arms [e, f(e)] are nested or disjoint, and all these points are different. R(v) is the set of ports that v reaches.
> For a vertex a that is not a port, and a point b of a finite set of further points of the line, a ⊲ b means: e < b < f(e) for some e in R(a).

The tree relation is the "or" of two relations a ⊲ b, one for the right halves and one, mirrored, for the left halves. (If a vertex of D does not reach a port we delete it; in the form (A,B) there is none.)

**Proposition 3.** In every line form a ⊲ b costs at most 56 + 40c.

*Rest of the proof of the theorem.* Tree relation: 2(56+40c). Relation from A to B: twice this plus 40. Form (A,B): plus 10 + 10 + 3. So the Boolean dimension is at most 2(287 + 160c) = 17854. ∎

**Words.** L = the line with the half-plane below it. At a vertex v above the line, the edges that leave v have a cyclic order; "from left to right" means counterclockwise (west, south, east). A subgraph of the form H(v) together with L is connected, and each of its bounded faces has at most one segment of the line on its border.

## 3. Two maps without inner edges

**Definition.** D has *no inner edges* if for every vertex v that is not a port: v lies on the border of the unbounded face of H(v) ∪ L, and all edges that enter v arrive in the corner of v at this face, the *outer corner*.
(v has only one corner there: from two edges that leave v there are paths to the line, so two such corners would separate the line.)
The edges that leave v then have an order u_1, ..., u_k from left to right, starting after the outer corner.

**Right normal form.** Go through the vertices of D that are not ports, heads before tails. Suppose that all heads of the edges that leave v have been treated, and that the treated vertices satisfy the condition of the definition. Let X = H(v) in the present graph.

*v lies on the border of the unbounded face F of X ∪ L.* Let n be a first vertex (in the acyclic order) on the border of F that is not a port. At a corner of n at F both border edges leave n. If n ≠ v then an edge of X enters n. It arrives in the outer corner of n with respect to H(n). As H(n) is in X, the corner of n at F is part of this outer corner,
and as both edges beside it leave n, and n has only one outer corner, it is all of it. But no edge of X lies in a corner of X. So n = v.

Let u_1, ..., u_k be the edges that leave v, from left to right from this corner. Replace v by a *row* v_1 → v_2 → ... → v_k, drawn from left to right in a small disc at v, where v_i gets the edge u_i. An edge that entered v in the outer corner now enters v_1; an edge that entered v between u_i and u_{i+1} enters v_{i+1}.
This is possible without crossings, and the v_i satisfy the condition: H(v_i) contains only u_i, ..., u_k, and between u_k and u_i, over the outer corner, arrive the row edge into v_i and the edges that entered between u_{i−1} and u_i. Nothing changes for vertices treated before.

At the end we have the *right normal form* D^r, without inner edges. Every path of D^r gives a path of D (leave out the row edges). A vertex a of D stands for the node a_1 of D^r. Let R^r(a) be the set of ports that a_1 reaches in D^r; so R^r(a) ⊆ R(a). The *left normal form* D^l and R^l(a) come from the mirror image.

**Pockets.** A vertex a is *pocketed* if there are a vertex z ≠ a reached from a, a vertex x, and two paths from z to x without common inner vertices that form a closed curve with a strictly inside. Then R(a) = R(z): z is reached from a, and a path from a to the line meets the closed curve in a vertex reached from z.
Replace a by z, and repeat this as long as possible; it ends, since z comes after a. So every a has a vertex a° that is not pocketed, with R(a°) = R(a).

**Lemma 4.** If v ≠ a is reached from a, and a lies inside a cycle C of the graph H(v) (directions forgotten), then a is pocketed.
*Proof.* Take a directed spanning tree of H(v) with root v. C is the sum mod 2 of the fundamental cycles of its edges outside the tree. A point off the curves lies inside C iff it lies inside an odd number of them. So a lies inside the fundamental cycle of some edge p → x. It consists of the two tree paths from the last common vertex z of the paths to p and to x, and of p → x.
As H(v) is acyclic, z ≠ x; so these are two paths from z to x without common inner vertices. z is reached from v, so from a, and z ≠ a. ∎

**Lemma 5.** If a is not pocketed then R(a) = R^r(a) ∪ R^l(a).
*Proof.* Let e be in R(a), on a path p from a to e, and suppose that e is neither in R^r(a) nor in R^l(a).
The port e itself reaches e. So p has an edge y → v such that in D^r e is reached from v_1 but not from y_1. (v is not a port, otherwise y_1 would reach e = v: each edge of D leaves a node of the row of its tail, and y_1 reaches the whole row.) The edge y → v enters v_{i+1} for some i ≥ 1, and v_{i+1} does not reach e.
Let P be a path from v_1 to e in D^r; it leaves the row by an edge u_j with j ≤ i. Let Q be the row from v_j to v_{i+1}, followed by any path to a port e_2. P from v_j on and Q have only v_j in common, as v_{i+1} does not reach e. P starts to the left of Q at v_j (at the outer corner of v_j, from left to right, u_j comes before the row edge), and v_j is on the unbounded face of H(v_j) ∪ L. So e < e_2, and P, Q and the segment from e to e_2 enclose a
bounded region Σ, whose closure meets the line in [e, e_2]. Σ lies below the row from v_j to v_{i+1}, and the edge y → v arrives at v_{i+1} from below the row, between u_i and u_{i+1}; so it arrives from inside Σ. The path p from a to y does not meet H(v) in D, since D is acyclic. So a lies in Σ.
Mirrored: on the same path p there is an edge y' → v' which gives in D^l a region Σ' that contains a and whose closure meets the line in [e_2', e], e_2' < e.
Let w be the earlier of the vertices v, v' on p. Apart from the small discs at vertices of H(w), the borders of Σ and Σ' above the line lie on H(w) in D. a does not lie on H(w). If a did not lie inside a cycle of H(w), there would be a curve from a to a point of the line that is not a port, and outside H(w) and its small discs: in the plane without H(w), a lies in the unbounded face, and so
does the lower half-plane. The first point of this curve on the line lies in [e, e_2] and in [e_2', e], so it is e, which is a port. Contradiction. So a lies inside a cycle of H(w), and by Lemma 4 it is pocketed. ∎

By Lemma 5, a ⊲ b in D iff a°_1 ⊲ b in D^r or a°_1 ⊲ b in D^l. So Proposition 3 follows from:

**Proposition 6.** In a line form without inner edges a ⊲ b costs at most 28 + 20c.

## 4. Worlds

Let D be a line form without inner edges. We write "node" for a vertex that is not a port.

A **world** Z is an open region Ω_Z in the upper half-plane, bounded by a directed path L_Z from a node z (the *apex*) to a point s_Z of the line (the left wall), a directed path R_Z from z to a point t_Z (the right wall), and the segment from s_Z to t_Z, s_Z < t_Z; the walls have only z in common. Such that
- (W1) no edge of D that leaves a vertex of a wall has a point in Ω_Z (so none leads to a node in Ω_Z or to a port between s_Z and t_Z, and none runs through Ω_Z from wall to wall);
- (W2) no edge leads from Ω_Z to z.

The *root world* is the whole upper half-plane, without walls, s = −∞, t = ∞, where the unbounded region at infinity plays the part of the corner at z. Write I_Z for the nodes in Ω_Z and the ports between s_Z and t_Z.

Let F be the face, in Ω_Z, of the graph formed by the walls, the segment of the line from s_Z to t_Z (for the root world: the line) and all edges that leave nodes of I_Z, at the corner of z. Let V_Z be the set of nodes of I_Z on the border of F. Let H_Z be the set of nodes and ports of I_Z that are reached from V_Z by paths in I_Z. An edge that leaves a node of H_Z ends in H_Z or on a wall. By (W1) a path that has left Ω_Z does not come back.

If Ω_Z contains a node then V_Z is not empty: from every node a path leads to the border of Ω_Z, so the graph in the definition of F is connected, and if F had no node on its border, F would be all of Ω_Z.

Put a new vertex x_Z into F close to z, and join it by edges in F to the nodes of V_Z, at every corner of theirs in F. Let G_Z be the plane graph of x_Z, H_Z, these edges and the edges that leave nodes of H_Z, where the border of Ω_Z (and all outside) is contracted to one vertex λ. Ports in H_Z count as part of λ.

**Lemma 7.** *(i)* For every node n in Ω_Z the point x_Z lies in the unbounded face of H(n) ∪ L. *(ii)* Every face of G_Z has on its border one *apex*, where both border edges leave, and one *bottom*, where both enter; so it is bounded by two directed paths. *(iii)* A face with apex x_Z contains no node.

*Proof.* (i) Root world: clear. Otherwise it is enough to show this for z: x_Z is joined to z inside F, and z is not on H(n): a path from n to z would leave Ω_Z at a vertex of a wall, not at z by (W2), but z reaches all vertices of its walls. By the definition n is on the border of the unbounded face of H(n) ∪ L, so there is a curve δ from n to infinity which meets H(n) ∪ L only in n. It leaves Ω_Z at a point q of a wall, say L_Z. (q is not on H(n).)
If z were not in the unbounded face, then L_Z would meet H(n) between z and q, in a vertex. From there on all of L_Z belongs to H(n), and so does q. Contradiction.
(ii) By (i) the edges from x_Z arrive at a node n of H_Z in its outer corner. So at every node of H_Z the edges that enter are next to each other; there is at least one that enters and one that leaves. G_Z is connected, acyclic, x_Z is its only source and λ its only sink. Count the corners: at a corner (vertex, face) either one edge enters and one leaves, this happens twice at each node of H_Z and never at x_Z and λ; or both enter, or both leave.
A face has equally many corners of the last two kinds, k(f) ≥ 1 each, as G_Z is acyclic. So 2E = 2|H_Z| + Σ_f 2k(f), with |H_Z| the number of nodes, and Euler's formula (|H_Z| + 2) − E + #faces = 2 gives Σ_f (k(f) − 1) = 0. So k(f) = 1 for all f.
(iii) All nodes on the border of F are in V_Z. So the part of F between two edges at x_Z that follow each other is bounded by these two edges, edges that leave nodes of V_Z ⊆ H_Z, and the border of Ω_Z. So it is a whole face of G_Z, and it contains no node. ∎

Let n be a node of I_Z that is not in H_Z. It lies in a face f of G_Z; by (iii) its apex is a node z_f of H_Z. Now undo the contraction of λ. Of the two directed paths from z_f that bound f, the *left* one is the one whose first edge is further to the left at z_f, seen from the outer corner of z_f.
- *The bottom is a node of H_Z.* Then f is a region bounded by two directed paths from z_f to the bottom.
- *The bottom is λ.* The two paths end in points p (left) and p' (right) of the border of Ω_Z, and f is bounded also by the part of this border from p to p', counterclockwise. This part does not contain z: no edge enters z (W2), and the corner at z belongs to F. Walls are directed downwards. So if this part has no segment of the line, then it is a piece of one wall, and with it
  f is again bounded by two directed paths from z_f to one point, the lower one of p and p'. If it has a segment of the line, then the left path, continued along L_Z to s_Z if p is on L_Z, and the right path, continued along R_Z to t_Z if p' is on R_Z, are two directed paths to points s_f < t_f of the line.

The two paths have only their ends in common. [At z_f an edge of G_Z enters, in the outer corner. So f lies at z_f in another corner, a bounded region of H(z_f) ∪ L. If the paths met in an inner vertex m, the first one, they would enclose a bounded region at this corner, with f inside. The rest of the border of f, from m to the bottom, would be in this region too. But a vertex in it that is reached from m has a path to the line, which would leave the region at a vertex that reaches m.]
No edge leads from a node in f to z_f: it would arrive in a bounded region of H(z_f) ∪ L, and z_f has no inner edges. No edge that leaves a vertex of the border of f has a point in f: the edges that leave nodes of H_Z belong to G_Z, of which f is a face, and from the walls of Z there is none by (W1).

So in the second case, if f meets the line, f is again a world, a *child* of Z. In all other cases we call f a *closed pocket* and the nodes in it *blind*. We treat the children in the same way, and so on. This ends, as the nodes of H_Z are not in the children. So *every node is blind or belongs to H_Z for exactly one world Z*, and no node on a wall is blind.

**Lemma 8.** *(i)* For every blind node n there are one or two nodes w, not blind, with R(n) = union of the R(w).
*(ii)* A node of L_Z other than z reaches only ports ≤ s_Z, a node of R_Z other than z only ports ≥ t_Z.
*Proof.* (i) A closed pocket lies above the line, and there is no port on its border (a port is the end of one edge only, and the bottom is either a node or the end of two edges or of an edge and a wall). So the paths from n to ports leave it at nodes of its two border paths, but not at the apex. Let w be the highest vertex of the left one that n reaches, w' the same on the right. All others are reached from w or w'.
(ii) Let r ≠ z be on R_Z and reach a port e ≤ s_Z (by (W1) it reaches no port strictly between s_Z and t_Z). Let r' be the last vertex of R_Z on the path to e. This path from r' on, the part of R_Z from r' on and the segment [e, t_Z] bound a region. Ω_Z does not meet its border, and Ω_Z lies directly above the segment from s_Z to t_Z; so Ω_Z is in this region, and so are z and the part of R_Z before r'
(these vertices are not reached from r'). So the edge of R_Z that enters r' arrives in a bounded region of H(r') ∪ L. But D has no inner edges. Mirrored for L_Z. ∎

**The two graphs.** Let U be the set of nodes that are not blind, together with the ports. Heads of edges from U are in U.

G^r: all edges that leave nodes of U, except those that lead from a node of H_Z to L_Z, for every world Z. For every world Z a vertex x_Z on the line, just to the right of s_Z (for the root world: to the left of everything), with an edge to every node of V_Z.
These edges can be drawn: from x_Z go up in Ω_Z along L_Z as far as z and on in F. No edge of G^r is crossed: no edge starts at L_Z into Ω_Z (W1), none ends at z from there (W2), and none ends at L_Z from there. (If the tail is not in H_Z but in a descendant Z' of Z, its head is on a wall of Z'; the right wall of Z' never runs along L_Z, so this is L_{Z'}, and the edge is deleted.)
If L_{Z'} runs along L_Z in its lower part, then s_{Z'} = s_Z; put x_{Z'} to the right of x_Z, and its edges to the right of those of x_Z.

G^l: the mirror image. Without the edges from nodes of H_Z to R_Z, and with x_Z just to the left of t_Z.

**Lemma 9.** Let n be a node of H_Z. In G^r it reaches exactly the ports e of R(n) with e > s_Z, in G^l exactly those with e < t_Z. So x_Z reaches only ports to its right in G^r, and only ports to its left in G^l. And as s_Z < t_Z, the ports that n reaches in G^r and in G^l together are all of R(n).
*Proof.* A path in G^r from n either stays in Ω_Z, and ends at a port > s_Z, or it leaves Ω_Z at a vertex of R_Z, and ends at a port ≥ t_Z by Lemma 8. For the converse we show by induction on the depth of Z: a path in D from n to a port e > s_Z has no deleted edge. Suppose it has one, the first one, from m in H_Y to L_Y. By Lemma 8 e ≤ s_Y. If the path from n to m stays in Ω_Z, then m is in H_Z, so Y = Z
and e ≤ s_Z, no. Otherwise let r be the first vertex of this path on a wall of Z. It is not on L_Z, by Lemma 8. So it is on R_Z, and belongs to H_{Z'} for a world Z' that contains Z and is not Z. As e > s_Z ≥ s_{Z'}, by induction the path from r to e has no deleted edge, no. ∎

## 5. The right part

We show: *in G^r the relation "x reaches a port e with e < b < f(e)", for nodes x of U and points b, costs at most 2 + 10c.*

For a node x let P(x) be the set of ports that it reaches in G^r. We call the points x_Z on the line *gaps*. By Lemma 9 a gap reaches only ports to its right. Arms: [e, f(e)], f(e) is not a port.
For a port e put l(e) = the left-most gap that reaches e, N(e) = the maximum, over all nodes y that reach e and reach a port to the right of f(e), of the first port of P(y) to the right of f(e) (−∞ if there is no such y).

**The crossing rule.** If a gap g reaches a port e', then the line segment from g to e' and a path from g to e' form a closed curve. If a node x reaches a port strictly between g and e' and also a port outside [g, e'], then x reaches e'. (One of the two paths meets the path from g to e' in a vertex, or x is on it.)

**The graph K.** Its vertices are the ports. Ports e < e' are joined iff l(e') < f(e) < e' < N(e).

(K1) *Then e < l(e').* Otherwise l(e') < e < e' < N(e). Some y reaches e and N(e) but no port between f(e) and N(e). By the crossing rule y reaches e', which is between f(e) and N(e). Contradiction.

(K2) *The ports can be coloured with c = 54 colours such that ports joined in K have different colours.*
The intervals (l(e), e) are pairwise nested or disjoint, or they begin at the same gap. Otherwise l(e) < l(e') < e < e' for some e, e'. The gap l(e) reaches e, which is between l(e') and e', and it starts outside the closed curve of a path from l(e') to e' and the segment between them. So its path to e meets this path, l(e) reaches e', and l(e') ≤ l(e). Contradiction. The arms (e, f(e)) are nested or disjoint, or they end at the same point.
Move the numbers a little so that all of l(e), e, f(e) are different: where several intervals begin at one gap let the longer one begin first, and where several arms end at one point let the longer one end last; if no gap reaches e, put l(e) just to the left of e. Then the intervals, and the arms, are nested or disjoint, and by (K1) any two ports e < e' joined in K satisfy e < l(e') < f(e) < e'. So Lemma 11 (section 7) applies.

**The graphs Q_i.** For a colour i take G^r, and below the line: a vertex x0, and for each port e of colour i an edge to every point in (e, f(e)) that is not in a smaller arm of colour i; "points" are here the ports of colour i, the gaps and the points b. Join x0 to all points of these three kinds that are in no arm of colour i. This is plane. Delete what is not reached from x0
(ports of other colours that no gap reaches; each node of U is reached from a gap). Q_i has the source x0, so "x reaches b in Q_i" costs 10 by Fact 0.

**Rule.** Let x be a node with P(x) not empty, r the last port of P(x), F the maximum of f(e) for e in P(x). *There is an e in P(x) with e < b < f(e) iff: b > r and b < F; or b < r and x reaches b in some Q_i.*
*Proof.* Let b > r. If e < b < f(e) for an e in P(x), then b < F. If b < F = f(e), then e ≤ r < b. Let b < r. If e < b < f(e) and e has colour i, then x reaches b in Q_i. Conversely let x reach b in Q_i. The path goes from x in G^r to a port e_1 of colour i, in the arm of e_1 (perhaps through smaller arms) to a gap g_1, in G^r to a port e_2 of colour i, and so on, and in the arm of the last port e_k to b.
We have e_1 < g_1 < e_2 < g_2 < ... < e_k < b < r. We show by induction on j that e_j is in P(x) or in an arm of colour i of a port e ≤ e_j of P(x). For j = 1 this is clear. Suppose it holds for j, with e in P(x) such that e = e_j or e < e_j < f(e). Then g_j is in the arm of e, too, as arms are nested. If e_{j+1} < f(e), it holds for j+1. Let e_{j+1} > f(e).
As e_{j+1} < r, x reaches ports to the right of f(e); let p be the first one. If p ≤ e_{j+1}: x reaches e, to the left of g_j, and p, so it reaches e_{j+1} (crossing rule, or p = e_{j+1}). If p > e_{j+1}: then N(e) ≥ p > e_{j+1} > f(e) > g_j ≥ l(e_{j+1}), so e and e_{j+1} are joined in K, but both have colour i. Contradiction.
So for the last port e_k: b is in its arm, and so in the arm of a port of P(x). ∎

The rule uses two tests (b against r(x) and F(x)) and the c relations. If P(x) is empty put r(x) = F(x) = −∞.

## 6. The left part

We show: *in G^l the relation "x reaches a port e with e < b < f(e)", for nodes x of U and points b, costs at most 12.*

Now P(x) is the set of ports that x reaches in G^l, and a gap (a point x_Z just to the left of t_Z) reaches only ports to its left. The crossing rule holds in the same form.
For a node x let γ(x) be the left-most gap that reaches x. (x is in some H_Z, so x_Z reaches it.) All ports of P(x) are to the left of γ(x). Let g(x) be the left-most port e of P(x) with f(e) > γ(x), if there is one; otherwise put g(x) = f(g(x)) = ∞. Let P°(x) be the set of ports of P(x) to the left of g(x).

(L1) *For e in P°(x) we have f(e) < g(x), and f(e) < γ(x).* By the choice of g(x), f(e) < γ(x). If f(e) > g(x) then the arm of e contains that of g(x), and so γ(x), no.
(L2) *x reaches a port e with e < b < f(e) iff g(x) < b < f(g(x)), or such an e is in P°(x); the second is possible only for b < g(x).* Let e be in P(x), not in P°(x), e ≠ g(x). Then g(x) < e < γ(x) < f(g(x)), so the arm of e is inside that of g(x).

**Lemma 10.** There is a plane graph G* with the following properties. It contains the gaps; the gap x_Z reaches in G* the same ports as in G^l; and for every node x there is a vertex σ(x) that reaches in G* exactly the ports of P°(x), provided P°(x) is not empty.

*Construction.* For a world Z let D_Z be the graph of x_Z, the nodes and ports of H_Z, the edges from x_Z to V_Z, and the edges of G^l between them. Let T_Z be the tree of the left-first depth-first search of D_Z from x_Z. Here the edges that leave a node are ordered from left to right from its outer corner. For the order at x_Z think of x_Z at its first place, in F next to z (section 4): its edges go down from there, from left (next to L_Z) to right (next to R_Z); the strip that leads from there to the place of x_Z on the line leaves to the right of all of them, along R_Z, so the order is the same.
T_Z contains all of D_Z.

(T1) *If p → n is the edge of T_Z that enters the node n of H_Z, then every other edge of G^l that enters n arrives to the right of it* (that is: seen from above n, in the outer corner; going counterclockwise from the edges that leave n, the edge p → n comes last). Let y → n be another edge.
First let y be x_Z or in H_Z. Let q be the last common vertex of the tree paths from x_Z to p and to y. For this step put x_Z at its first place, in F next to z, joined to z by a curve η inside F. All edges of D with a point in Ω_Z leave nodes of I_Z (W1), so none of them crosses η or an edge of x_Z there. The paths from q over p and over y to n form a closed curve in Ω_Z. Let Σ be its bounded side; the curve and Σ are in Ω_Z, as Ω_Z has no holes.
The edges that enter q are not in Σ, and for q = x_Z neither is η: the curve η and the tree path from x_Z to q lead from z, which is not in Ω_Z, to q and do not meet the closed curve before; and all edges that enter q arrive in one corner. The edges of D that leave n are not in Σ either: a path of D from n that starts into Σ would have to leave Σ on its way to the line, at a vertex of the closed curve; but this vertex reaches n. So the path that is the left one of the two at q is also the left one at n. (For the root world take for z a point far up, outside Σ.)
If this were the path over y, then the search would have gone into this branch first, and found n there, before the edge p → n. 
Now let y be in a descendant of Z. Then n is on the left wall of a child f of Z and not its apex. (On right walls these edges have been deleted.) This wall enters n by an edge of D_Z and leaves it by an edge of G^l, f is to the right of both, next to them, and y → n arrives between them. So it is to the right of all edges of D_Z that enter n.

*Rows.* For a node n of H_Z let P_T(n) be the set of ports in the subtree of n in T_Z; for a port u let P_T(u) = {u}. Replace n by a row, a directed path drawn from right to left: first the vertex n* ; then, for the edges n → u that leave n in G^l, from right to left: a vertex that gets this edge, and, if the edge is in T_Z, after it one vertex (n,e) for every e in P_T(u), in decreasing order of e.
Every edge that enters n in G^l now enters n*; and if n → u is in T_Z and u is a node, there is an edge (n,e) → (u,e) for every e in P_T(u). In place of the tree edge n → u we so have a bundle of parallel edges, from right to left: n → u*, and (n,e) → (u,e) for decreasing e; they meet the row of u in the same order (T_Z is plane, so the sets P_T of the children of u from right to left lie on the line from right to left). By (T1) all other edges that enter u can be led to u* from the right. So G* is plane.
n* reaches in G* the ports of P(n).

(T2) *(n,e) reaches exactly the ports of P(n) to the left of e.* By induction, heads first. Let u_1, ..., u_k be the heads of the edges that leave n, from left to right, and e in P_T(u_j). (n,e) reaches: all that u_1*, ..., u_{j−1}* reach, all (n,e') with e' < e in P_T(u_j), and what (u_j,e) reaches, if u_j is a node. So it is enough to show: for i < j all ports of P(u_i) are to the left of e; and for i > j the ports of P(u_i) to the left of e are in P(u_j).
n is on the unbounded face of H(n) ∪ L. So if u_i reaches e' and (i < j and e' > e) or (i > j and e' < e), then the path from u_i to e' meets the tree path from u_j to e, in a vertex m. In the second case u_j reaches e'. In the first case u_i reaches e (and so does it if e' = e); as e is in H_Z and by (W1), the path from u_i to e stays in D_Z, and the search would have found e from u_i, before u_j. Contradiction.

*The vertex σ(x).* If g(x) = ∞ let σ(x) = x*. Otherwise e = g(x) is in H_Z for some world Z. Let τ be the path from x_Z to e in T_Z, and x' the first vertex of τ that x reaches in G^l; x' ≠ x_Z. If x' is a node, let σ(x) = (x',e). We show: *P°(x) is the set of ports of P(x') to the left of e*, and it is empty if x' = e. Clearly x reaches what x' reaches. Let x reach e' < e. If x is on τ, then x' = x. Let x not be on τ.
τ, drawn from the point x_Z on the line, and the segment from e to x_Z form a closed curve; let Σ be its bounded side. It lies to the right of τ, directly above this segment. *x is in Σ.* Let x be in H_Y. x reaches e, so Y = Z or Y is a descendant of Z.
– Y is a descendant: x is in a child f of Z. Its region does not meet τ. x reaches e, which is not in f nor at its inner line segment, so the path leaves f. If it left f at a vertex of R_f, then e ≥ t_f by Lemma 8; but by Lemma 9 x reaches in G^l only ports < t_Y, and t_Y ≤ t_f. So it leaves f through L_f, and e ≤ s_f by Lemma 8. f lies directly above the line next to s_f on the right, so f (without the strip next to R_Z that the connection uses; no node is there) is in Σ.
– Y = Z: let q be the last vertex of τ on the path from x_Z to x in T_Z. If x is not in Σ, then this path leaves τ at q to the left. A path from x to e meets τ at a first vertex m; m comes after q on τ. So the search has found m from the left branch at q, before the next edge of τ. Contradiction.
So x is in Σ and e' is outside. The path from x to e' meets τ in a vertex m, and not the connection of x_Z. x' reaches m, and so e'. ∎

**The graph Q.** Take G*, and below the line, as in section 5, a vertex x0 and the arms of all ports (one colour for all). Delete what is not reached from x0. Q is planar, x0 reaches everything. (Q can have directed cycles; Fact 0 allows them.) "σ(x) reaches b in Q" costs 10. (If P°(x) is empty, let σ(x) be a new vertex, joined only to x0 by an edge from x0.)

**Rule.** *x reaches a port e with e < b < f(e) iff: g(x) < b < f(g(x)); or b < g(x) and σ(x) reaches b in Q.*
*Proof.* By (L2) we have to show, for b < g(x): σ(x) reaches b in Q iff e < b < f(e) for some e in P°(x). "If" is clear. Let σ(x) reach b in Q, by ports and gaps e_1, g_1, e_2, g_2, ..., e_k, b: from σ(x) to e_1 in G*, in the arm of e_j to g_j (or, for the last, b), from g_j to e_{j+1} in G*, so also in G^l. We show by induction that e_j is in P°(x) or in the arm of a port of P°(x). For j = 1 this is Lemma 10.
Let e be in P°(x), e_j = e or e_j in the arm of e. Then g_j is in the arm of e. Let e' = e_{j+1}; e' < g_j. If e' ≥ e then e' is e or in the arm of e. Let e' < e. By (L1) g_j < f(e) < γ(x). So g_j does not reach x. Take the path from g_j to e' in G^l, and the closed curve of it and the segment [e', g_j]. e is strictly between e' and g_j.
If x is inside this curve: the gap γ(x), to the right of g_j, reaches x, on a path that meets the path from g_j to e' in a vertex; so g_j reaches x, no. So x is outside or on the curve, and as x reaches e, it reaches a vertex of the path from g_j to e', and so e'. As e' < e < g(x), e' is in P°(x).
So b, in the arm of e_k, is in the arm of a port of P°(x). ∎

The cost is 2 tests and 10.

## 7. The colouring lemma

This section is about intervals on a line only.

**Lemma 11.** *Let V be a finite set, and let every v in V have three real numbers l(v) < m(v) < f(v), all 3|V| numbers different. Let the intervals J_v = (l(v), m(v)) be pairwise nested or disjoint, and the intervals A_v = (m(v), f(v)) too. Write u → v if m(u) < l(v) < f(u) < m(v). Then the graph G with these edges can be coloured with 54 colours.*

(In section 5: m(e) = e.) We write v also for the number m(v). The *points* of v are l(v), v, f(v), its *span* is the interval from l(v) to f(v). "x is in J_v" is meant for numbers.
Since the J are nested or disjoint: *if l(v) is in J_w then v is in J_w.* In the same way: *if f(v) is in A_w then v is in A_w.* If u → v then u < v, so an edge has one direction only, and l(v) is in A_u, f(u) is in J_v.

(C0) *G has no triangle.* It would be u → v → w with u → w; then l(w) < f(u) < v < l(w).

(C1) *A graph on finitely many points of a line whose edges, drawn as arcs above the line, do not cross can be coloured with 3 colours.* It has a vertex with at most two neighbours: take a shortest edge among those that do not join neighbouring points, and a point between its ends; if there is no such edge, take any point. Remove the vertex and use induction.

If the line is cut at finitely many points, we call the pieces *slots* and use (C1) for the slots: for a family of intervals that are nested or disjoint join, for each interval, the slots of its two ends, if they are different. The arcs do not cross.

**(C2) One point.** *Let σ be a number, and W a set of elements w with f(w) < σ, each with a neighbour p(w) such that l(p(w)) < σ < f(p(w)). Then G[W] can be coloured with 9 colours.*
*Proof.* p = p(w) → w would give f(p) < w < σ. So w → p: l(p) is in A_w. Let P be the set of all p(w). Cut the line at all p in P with p < σ: the *long slots*. Cut it also at all l(p), p in P: the *short slots*.
– A_w contains no cut point p of the long slots: otherwise f(p) < f(w) < σ. So w and f(w) are in the same long slot.
– J_w contains no l(p) with p in P, unless it contains p as well, with p < w < σ, so a cut point of the long slots.
Let h_1 be a colouring (C1) of the long slots with the intervals J_w, w in W, and h_2 one of the short slots with the intervals A_w. Give w the pair of h_1(long slot of w) and h_2(short slot of w). Let u → w in W. As l(w) is in A_u, it is in the long slot of u.
If w is in another long slot, then J_w joins the two in h_1, and the first colours differ. If w is in the same long slot, then J_w is in this slot and contains no cut point at all. f(u) is in J_w, so f(u) and w are in the same short slot; u and f(u) are not, since l(p(u)) is between them. So the second colours differ. ∎
The mirror image (x ↦ −x exchanges the J and the A and turns the edges round) is the same for W with l(w) > σ.

**(C3) One layer.** *Let S ⊆ V be connected in G. Let W be a set of elements outside S without neighbours in S, each with a neighbour p(w) that has a neighbour in S. Then G[W] can be coloured with 27 colours.*
*Proof.* Cut the line at all points of elements of S. We use four different sets of colours.

*W_0: no point of S is in the span of w.* So the span is in one slot; if u → w in W_0, it is the same one. Let w be in the slot between a and b. p = p(w) is joined to w, so its span meets the slot; it is joined to an s in S, so the span of p contains l(s) or f(s), which is not in the slot. So it contains a or b, and not as an end, as p is not in S.
Colour the w of this slot for which it contains b with 9 colours by (C2), σ = b, and the others with 9 other colours by the mirror image, σ = a. The same 18 colours serve for all slots.

*W_1: J_w contains a point of S, A_w does not.* Take a colouring (C1) of the slots with the intervals J_w, and give w the colour of its slot. If u → w in W_1, then l(w) is in A_u, so in the slot of u, and the slot of w is another one, joined to it by J_w. 3 colours.
*W_2: A_w contains a point of S, J_w does not.* Mirror image, 3 colours.

*W_3: J_w and A_w both contain points of S.* We show that 3 colours are enough.
(i) *There is a q in S with l(w) < q < w and f(q) > f(w).* First, S has an element s in J_w: a point l(s) in J_w gives s in J_w; a point f(s) in J_w gives s in J_w, too, otherwise s < l(w) and s → w. In the same way S has an element in A_w, so one that is not in J_w.
S is connected, so there are neighbours s, x in S, s in J_w, x not in J_w. If f(s) < w, then: if s → x, then l(x) is in A_s, so in J_w, and so is x, no; if x → s, then f(x) is in J_s, so in J_w, and x is not, so x < l(w) and x → w, no. So f(s) > w, and w in A_s gives f(w) < f(s), as the A are nested or disjoint. Take q = s.
(ii) *Pieces.* The points of S cut the line into pieces. We count the two outermost ones as one piece, the *outer* one. So two numbers x < y that are not points of S lie in different pieces iff S has a point between x and y and also one outside [x, y]. For two pieces (or numbers in them) write
– x ~ y if for every s in S: x is in A_s iff y is in A_s;
– x ≈ y if for every v in S: x is in J_v iff y is in J_v; and if both are in J_v, then for every s in S with s → v: f(s) < x iff f(s) < y.
These are two equivalence relations on the set of pieces.

(iii) *A set X of pieces, not empty, cannot have an even number of elements in every class of ~ and in every class of ≈.* Suppose it has. For a point z of S let n(z) be the number of pieces of X to the left of z, without the outer one. For s in S the pieces of X in A_s are the elements of X in some classes of ~. So their number is even, and n(s) and n(f(s)) have the same parity. In the same way n(l(s)) and n(s) have the same parity, by the classes of ≈.
Let s → v with both in S. The pieces of X between f(s) and v are those in J_v to the right of f(s). They also are the elements of X in some classes of ≈, so n(f(s)) and n(v) have the same parity. As S is connected, all n(z) have the same parity. But if a piece of X is not the outer one, then n differs by 1 between its two ends. So X contains the outer piece only, and its class has one element in X. Contradiction.

Let 𝒯 be the graph whose vertices are the classes of ~ and the classes of ≈, and whose edges are the pieces; each piece joins its two classes. A cycle in 𝒯 (also one of length 2) would be a set X as in (iii). So 𝒯 is a forest. Choose a root in each of its trees. The *depth* of an edge is the distance of its nearer end from the root of its tree. Give w in W_3 the depth modulo 3 of the piece c(w) that contains w.

(iv) *This is a colouring.* Let u → w in W_3, and c(u), c(f(u)), c(w) the pieces of u, f(u) and w.
– *c(u) ~ c(f(u)).* Let s be in S. If u is in A_s then so is f(u). If f(u) is in A_s, then u is, too: otherwise u < s < f(u) < f(s).
– *c(f(u)) ≈ c(w).* Let v be in S. If w is in J_v, then J_w is in J_v, and f(u) is in J_w. If f(u) is in J_v and w is not, then v < w, so v is in J_w, so u < l(w) < l(v) < f(u) < v and u → v, no. Now let both be in J_v and s → v, s in S. If f(s) < f(u) then f(s) < w. If f(u) < f(s) < w, then f(s) is in J_w and s < l(v) < l(w), so s → w, no.
– *c(u) ≠ c(f(u)).* S has a point in A_u, and one in J_u.
– *c(f(u)) ≠ c(w).* S has a point in A_w. And the q of (i) is between f(u) and w: q > l(w) > u, and q is not in A_u, since f(q) > f(w) > f(u).
So c(u), c(f(u)), c(w) are three edges of 𝒯 that follow each other on a path: the first two have a class of ~ in common, the last two a class of ≈. On a path in a tree the depth of the edges first goes down by 1 with every edge, and then up; only the two edges at the turning point have the same depth. So the depths of the first and the third edge differ by 1 or 2, and not by a multiple of 3. ∎

**Proof of Lemma 11.** We may take G connected. Let r be in V, and L_i the set of elements at distance i from r. Edges lead only inside an L_i or from L_i to L_{i+1}. L_0 is one vertex, and L_1 has no edges by (C0). For i ≥ 2 use (C3) with S = L_0 ∪ ... ∪ L_{i−2} and W = L_i: S is connected, no element of L_i has a neighbour in S, and each has a neighbour in L_{i−1}, which has one in L_{i−2}.
So 27 colours are enough for the L_i with even i, and 27 others for those with odd i. ∎

(That some constant is enough also follows from a theorem of Rok and Walczak, *Coloring curves that cross a fixed curve*, Discrete Comput. Geom. 61 (2019), 830–851, since G is the intersection graph of curves that cross one line twice. We do not use it.)

## 8. Counting

Proposition 6: by Lemma 8 (i) a node n can be replaced by two nodes w(n), w'(n) (perhaps equal) that are not blind and together reach the same ports. For nodes that are not blind, by Lemma 9, sections 5 and 6 together give the whole relation ⊲, at cost (2 + 10c) + 12. So the cost is at most 2(14 + 10c) = 28 + 20c.
With Lemma 5: Proposition 3, 56 + 40c. With section 2: the Theorem. ∎

## 9. Programs

None of this is part of the proof. The programs use exact reachability where the proof uses Fact 0. So the theorem BMT itself is not tested, and no program builds the linear orders. All programs are in [`code/`](code/), with the output of one short run of each in [`code/out/`](code/out/).

- `full3.py` and `nasty.py` build random line forms and follow sections 3 to 6 step by step: both normal forms, pockets, worlds, the two graphs, K and its colours, the rows, and both rules. Most claims are asserts (not: (T1), Lemma 7 (i), Lemma 8 (ii), the crossing rule, (K2)), and the final answer is compared with the truth. For K they take a colouring by a search rule; it never needed more than three colours.
- `e2e.py` starts from a random planar digraph of the form (A,B) and adds the trees, Lemma 2 and the line form.
- Long runs of these three on 1 January 2027: 78,637 and 49,257 line forms with 2,172,816 points b, worlds up to 15 deep; 8,066 planar digraphs with 293,994 pairs "a reaches b". No failure.
- `own54.py` follows section 7 step by step on random families of intervals, every claim an assert: about 490,000 families. `grown.py` tests the part W_3, which is rare in random families, on families grown to contain it: more than ten million edges inside W_3, many of them alike. No failure.
- `second/` was written from the text alone, without the programs above. It builds every drawing as a rotation system, computes its genus, and tests the points that the first programs leave out: 10,497 line forms and 6,685 posets (Lemma 1 included), 23,509 pairs for Lemma 2 in which the four vertices are not already everything, 87,017 families and 2,464 grown families for section 7, 3,998 line forms for (K2). No failure, and mistakes put in on purpose were found.
