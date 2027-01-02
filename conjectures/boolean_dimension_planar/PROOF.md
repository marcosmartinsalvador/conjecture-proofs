# Planar posets have bounded Boolean dimension

**This is the proof that Lean checks.** The Lean files are the authority; this text says what they do, and their first lines say which part they belong to. It takes no theorem from the literature. An earlier proof on paper, longer, with 17854 in place of 3922 and with a theorem of Blake, Micek and Trotter, is in [FIRST_PROOF.md](FIRST_PROOF.md).

The *Boolean dimension* of a finite poset P is the least d such that there are linear orders L_1, ..., L_d on P and a function φ: {0,1}^d → {0,1} with, for all x ≠ y: x < y in P iff φ([x < y in L_1], ..., [x < y in L_d]) = 1.

> **Theorem 1.** Every finite poset with a planar cover graph has Boolean dimension at most 3922.

> **Theorem 2.** The vertices of every planar digraph with n vertices can be given labels of O(log n) bits such that one fixed rule tells from the labels of u and v alone whether u reaches v. Directed cycles are allowed.

**Costs.** A relation between two sets X and Y *costs* k if it is a Boolean function of k comparisons α(x) < β(y), with maps α, β to the integers. The function may depend on the instance. The "or" of relations of cost k and l costs k + l. "u reaches v" is written u ≤ v, and includes u = v.

**Plan.** Part D cuts the poset into layers, so that two questions are left: inside a layer, where everything hangs on one source (part A), and from one layer to the layer before (part C). Part C turns the second question into one about arcs over a line, which is solved with a colouring (part B).

**Maps.** No drawing is used after D1. A *map* is a graph with the clockwise order of the neighbours of every vertex, and "no crossing" is the property of C4.

# Part A. One source

**Theorem OS.** *20 comparisons f(u) < f(b), with a fixed rule, decide u ≤ b in every planar acyclic digraph with one source.* (Blake, Micek and Trotter proved first that the Boolean dimension is bounded here; they have 10 linear orders.)

## A1. Facts about the map

x0 is the source, ≤ is "reaches". T is the left-first search tree (at a vertex entered by e(y): out-edges clockwise from e(y); order τ_y), T' the right-first one (e'(y), counterclockwise, order τ'_y). We identify an out-edge of y with its head.
In T: `A a b` = a is an ancestor of b or a = b; `L a b` = a is left of b (visited before, not an ancestor); `a ≤_T b` = `A a b` or `L a b` (order of the visits). The same with a prime for T'. o_x(b) = the child of x in T on the way to b.

- (D1) For all a ≠ b exactly one of A a b, A b a, L a b, L b a. Ancestors form chains; L passes to descendants on both sides. If A h v, A h b (v, b ≠ h) and v ≤_T b then o_h(v) ≤_τ o_h(b).
- (D2) If a ≤ b then A a b or L b a.
- (D3) If A x b, x ≠ b, x → y and y ≤ b, then o_x(b) ≤_τ y.
- (R) *Rotation.* Every out-edge o of y has a class κ_y(o) ∈ {outer, inner}; inner means: clockwise from e(y), o comes after e'(y). There are no inner edges if y = x0 or e(y) = e'(y). In τ and in τ' all outer edges come before all inner ones; inside one class τ' is τ reversed.
  For an edge g = (x → y) call o ∈ Out(y) *T-behind g* if o comes after g clockwise from e(y); *T'-behind* the same counterclockwise from e'(y). So inner = T-behind e'(y) = T'-behind e(y). If o, o' are outer, o ≤_τ o', and g is not an edge of both trees, then not (o is T-behind g and o' is T'-behind g). (In Claim 4, g is an edge of neither tree.)
- (N) *No crossing.* A vertex u is *under* the edge x → y in T if L y u, u ≰ y, and either L u x or (A x u, x ≠ u, o_x(u) <_τ y). Then every z ≥ u satisfies L y z, or A y z, z ≠ y and o_y(z) is T-behind x → y.
  Also if e'(y) ≠ e(y), x = the tail of e'(y): (N2) if A y u, u ≠ y and o_y(u) is inner, then every z ≥ u satisfies L y z, or A y z, z ≠ y and o_y(z) is inner. (N3) If A y b, b ≠ y, o_y(b) is inner and u ≤ b, then u ≤ y or (y <_T u <_T ... : (L y u or A y u) and (L u x or A x u)).
- All this also for T' (left and right, e and e' exchanged).

(N) is the fact that in the walk round T the edges outside T are arcs that lead from right to left and do not cross.

λ(u) = the first vertex in ≤_T that u reaches, λ'(u) the same for T'.

## A2. Levels

S(b) = the common ancestors of b in T and T'. For x in S(b), x ≠ b: o_x(b) ≤_τ o'_x(b) and o'_x(b) ≤_τ' o_x(b) by (D3), so by (R) both have the same class. If it is inner, x is a *turn* of b. tr(b) = the set of turns of b; a chain. If d ∈ S(b) then tr(d) = {x ∈ tr(b): x < d}.

For u, b write J(u,b): L b u and L' b u. By (D2): **if u ≤ b, u ≠ b, then A u b or A' u b or J(u,b)**, and then λ(u) ≤_T b, λ'(u) ≤_T' b.

**Claim 1.** *Let J(u,b), λ(u) ≤_T b, λ'(u) ≤_T' b. Then tr(u) = {x ∈ tr(b): x ≤ u}.*
Let h ∈ tr(u), v = λ(u). By (N2) L h v, or A h v by an inner edge. L h v, v ≤_T b would give L h b and, with A h u, L u b. So A h v, and v ≤_T b, L b u give A h b with o_h(b) between o_h(v) and o_h(u): inner. Mirrored: A' h b. So h ∈ tr(b).
Let x ∈ tr(b), x ≤ u. If L u x then L u b. So A x u, and A' x u. As L b u, o_x(b) ≤_τ o_x(u), so this is inner too. ∎
(The second half does not need λ.)

**Claim 2.** *Let J(u,b), tr(u) ⊆ tr(b), λ(u) ≤_T b, and y ≤ u for all y ∈ tr(b). Then u ≤ b.*
Suppose not. On the path from x0 to b in T' there is an edge p → y with L y u, not L p u. u reaches neither. First: u is under p → y in T. If L u p, yes. Otherwise A p u; as p ≤ u and A' p b, J gives A' p u. y = o'_p(b) comes before o'_p(u) in τ'_p (they differ, y ≰ u by (D2)). If they have the same class,
then o_p(u) ≤_τ o'_p(u) <_τ y. If not, y is outer and p ∈ tr(u) ⊆ tr(b), so y = o'_p(b) is inner, contradiction.
By (N) for v = λ(u): L y v, or A y v by an inner edge (p → y is e'(y)). y ≤ b gives A y b or L b y; L b y and L y v do not go with v ≤_T b. So A y b, so A y v, v ≠ y, and o_y(b) ≥_τ o_y(v) is inner, b ≠ y. Also A' y b. So y ∈ tr(b), and y ≰ u. ∎ (Mirrored it is enough to have λ'(u) ≤_T' b.)

**Claim 3.** *Let J(u,b), u ≤ b, and let d, w ∈ tr(b), d < w, d ≰ u. Then u ≤ w.*
Let x be the tail of e'(w); A' d x, so d ≤ x. If u ≰ w then by (N3) u lies between w and x in T (w ≰ u, x ≰ u as d ≰ u), so L w u, L u x. d ≤ x gives A d x (L x d would put x before w). So d is above w and x in T, and so above u. Contradiction. ∎

## A3. One level further down

Let s = |tr(u)|. If J(u,b), λ(u) ≤_T b, λ'(u) ≤_T' b then by Claim 1 tr(u) consists of the first s elements of tr(b). **If |tr(b)| = s then u ≤ b** (Claim 2). Otherwise let w be the element number s + 2 of tr(b), and w = b if there is none. By Claim 3 **u ≤ b iff u ≤ w**. And J(u,w), as w ≰ u.

**Claim 4.** *Let |tr(w)| = s + 1, and let D be the set of all u' with J(u',w), λ(u') ≤_T w, λ'(u') ≤_T' w, |tr(u')| = s, u' ≰ w. Let J(u,w), |tr(u)| = s and u ≤ w. Then λ(u) <_T λ(u') for all u' ∈ D, or λ'(u) <_T' λ'(u') for all u' ∈ D.*
Suppose u1, u2 ∈ D, v1 = λ(u1) ≤_T λ(u), v2' = λ'(u2) ≤_T' λ'(u). Let d be the last element of tr(w). The sets tr(u), tr(u1), tr(u2), tr(d) are all equal to tr(w) without d; so d reaches none of u, u1, u2.
u ≰ d: otherwise v1 ≤_T λ(u) ≤_T d, J(u1,d), and Claim 2 gives u1 ≤ d ≤ w.
Let x → y be the first edge on a path from u to w with d ≤ y. So d ≰ x. As d ≤ y ≤ w: A d y, A' d y (D2). As x ≤ w: J(x,w), and tr(x) = tr(w) without d (Claim 1). λ(u) ≤_T λ(y) ≤_T y, so v1 ≤_T y, v1 ≤_T x; mirrored v2' ≤_T' y, x. L y u1, L y u2, L' y u1, L' y u2: otherwise d is above one of them.
(i) u1 is not under x → y in T, as v1 ≤_T y. So L x u1, or A x u1 and not o_x(u1) <_τ y.
(ii) *u1 is under x → y in T'.* If L x u1: L' x u1 would be J(u1,x), and Claim 2 with v1 ≤_T x gives u1 ≤ x ≤ w; A' x u1 would give x ≤ u1, against L x u1. So L' u1 x. If A x u1 and not A' x u1, then L' u1 x again. If both: x is not in tr(u1) = tr(x). So o_x(u1), o'_x(u1) are outer, and y comes before o_x(u1) in τ, so y is outer; if y came before o'_x(u1) in τ', then o_x(u1) ≤_τ o'_x(u1) <_τ y. So o'_x(u1) <_τ' y.
(iii) Mirrored: u2 is under x → y in T.
By (N) for v2 = λ(u2): L y v2 or A y v2 by an edge T-behind x → y. v2 ≤_T w and y ≤ w: so A y w and A y v2, and o_y(w) is T-behind x → y. Mirrored from u1 and v1' = λ'(u1) ≤_T' w: A' y w, and o'_y(w) is T'-behind x → y. So y ∈ S(w), y ≠ w, and y ≠ d as x ≤ y, x ≰ d. So y is not in tr(w), both edges are outer, and o_y(w) ≤_τ o'_y(w). This contradicts (R). ∎

## A4. The orders

A *weak order* on the set is given by a map to a linear order; "f(u) < f(b)" is decided by two linear orders (break ties in one way and in the other). Fix for every w with tr(w) not empty the set D(w) of Claim 4, β(w) = the minimum of λ(u') over D(w), β'(w) the minimum of λ'(u') (∞ if D(w) is empty).
For u ≠ b: u ≤ b iff
- A u b or A' u b (two weak orders for each tree: first and last visit); or
- J(u,b), and u comes before b in the order by λ and in the order by λ', where ties are broken by a linear extension of ≤; and
  – |tr(u)| = |tr(b)|, or
  – |tr(u)| < |tr(b)|, and with s and w as in A3: λ(u) ≤_T w, λ'(u) ≤_T' w, and (λ(u) < β(w) or λ'(u) < β'(w)).

The last line has four comparisons of a number of u with a number of w = w_s(b), which depends on s. *Each of them is given by two weak orders, one for even s and one for odd s.* Let α(u) < γ(w) be the comparison. For a vertex v with tr(v) = {ρ_0 < ... < ρ_{r−1}} put ρ_r = v. Key of v for the parity t: the list of γ(ρ_{i+1}) for all i < r with i ≡ t, in increasing order of i, and then α(v) if r ≡ t. Compare keys lexicographically.
If s ≡ t, the entries of u and b for i < s are the same (i ≤ s − 2, so ρ_{i+1} is the same for both). Then α(u) is compared with γ(ρ_{s+1}(b)) = γ(w). (Write α as 2α + 1 and γ as 2γ, or the other way round for ≤, so that they are never equal.)
The parity of |tr(u)| is decided by three more weak orders. ∎

Altogether 20 comparisons. (Without λ(u) ≤_T w, λ'(u) ≤_T' w the rule is false: there is a map made by hand in the program `rule.py`.)

# Part B. The colouring lemma

This part is about intervals on a line only.

**Lemma.** *Let V be a finite set, and let every v in V have three real numbers l(v) < m(v) < f(v), all 3|V| numbers different. Let the intervals J_v = (l(v), m(v)) be pairwise nested or disjoint, and the intervals A_v = (m(v), f(v)) too. Write u → v if m(u) < l(v) < f(u) < m(v). Then the graph G with these edges can be coloured with 54 colours.*

We write v also for the number m(v). The *points* of v are l(v), v, f(v), its *span* is the interval from l(v) to f(v). "x is in J_v" is meant for numbers.
Since the J are nested or disjoint: *if l(v) is in J_w then v is in J_w.* In the same way: *if f(v) is in A_w then v is in A_w.* If u → v then u < v, so an edge has one direction only, and l(v) is in A_u, f(u) is in J_v.

(B0) *G has no triangle.* It would be u → v → w with u → w; then l(w) < f(u) < v < l(w).

(B1) *A graph on finitely many points of a line whose edges, drawn as arcs above the line, do not cross can be coloured with 3 colours.* It has a vertex with at most two neighbours: take a shortest edge among those that do not join neighbouring points, and a point between its ends; if there is no such edge, take any point. Remove the vertex and use induction.

If the line is cut at finitely many points, we call the pieces *slots* and use (B1) for the slots: for a family of intervals that are nested or disjoint join, for each interval, the slots of its two ends, if they are different. The arcs do not cross.

**(B2) One point.** *Let σ be a number, and W a set of elements w with f(w) < σ, each with a neighbour p(w) such that l(p(w)) < σ < f(p(w)). Then G[W] can be coloured with 9 colours.*
*Proof.* p = p(w) → w would give f(p) < w < σ. So w → p: l(p) is in A_w. Let P be the set of all p(w). Cut the line at all p in P with p < σ: the *long slots*. Cut it also at all l(p), p in P: the *short slots*.
– A_w contains no cut point p of the long slots: otherwise f(p) < f(w) < σ. So w and f(w) are in the same long slot.
– J_w contains no l(p) with p in P, unless it contains p as well, with p < w < σ, so a cut point of the long slots.
Let h_1 be a colouring (B1) of the long slots with the intervals J_w, w in W, and h_2 one of the short slots with the intervals A_w. Give w the pair of h_1(long slot of w) and h_2(short slot of w). Let u → w in W. As l(w) is in A_u, it is in the long slot of u.
If w is in another long slot, then J_w joins the two in h_1, and the first colours differ. If w is in the same long slot, then J_w is in this slot and contains no cut point at all. f(u) is in J_w, so f(u) and w are in the same short slot; u and f(u) are not, since l(p(u)) is between them. So the second colours differ. ∎
The mirror image (x ↦ −x exchanges the J and the A and turns the edges round) is the same for W with l(w) > σ.

**(B3) One layer.** *Let S ⊆ V be connected in G. Let W be a set of elements outside S without neighbours in S, each with a neighbour p(w) that has a neighbour in S. Then G[W] can be coloured with 27 colours.*
*Proof.* Cut the line at all points of elements of S. We use four different sets of colours.

*W_0: no point of S is in the span of w.* So the span is in one slot; if u → w in W_0, it is the same one. Let w be in the slot between a and b. p = p(w) is joined to w, so its span meets the slot; it is joined to an s in S, so the span of p contains l(s) or f(s), which is not in the slot. So it contains a or b, and not as an end, as p is not in S.
Colour the w of this slot for which it contains b with 9 colours by (B2), σ = b, and the others with 9 other colours by the mirror image, σ = a. The same 18 colours serve for all slots.

*W_1: J_w contains a point of S, A_w does not.* Take a colouring (B1) of the slots with the intervals J_w, and give w the colour of its slot. If u → w in W_1, then l(w) is in A_u, so in the slot of u, and the slot of w is another one, joined to it by J_w. 3 colours.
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

**Proof of the lemma.** We may take G connected. Let r be in V, and L_i the set of elements at distance i from r. Edges lead only inside an L_i or from L_i to L_{i+1}. L_0 is one vertex, and L_1 has no edges by (B0). For i ≥ 2 use (B3) with S = L_0 ∪ ... ∪ L_{i−2} and W = L_i: S is connected, no element of L_i has a neighbour in S, and each has a neighbour in L_{i−1}, which has one in L_{i−2}.
So 27 colours are enough for the L_i with even i, and 27 others for those with odd i. ∎

(That some constant is enough also follows from a theorem of Rok and Walczak, *Coloring curves that cross a fixed curve*, Discrete Comput. Geom. 61 (2019), 830–851, since G is the intersection graph of curves that cross one line twice. We do not use it.)

# Part C. From outside to inside

**Theorem C.** *Let D be a planar acyclic digraph with one source x0, and B a set of vertices with x0 in B that is closed backwards: if x → y and y is in B, then x is in B. Let A be the rest. A* contact *of a in A is a vertex t in B with an edge t → a', a' in A, such that a' reaches a. The relation "some contact of a reaches b" (a in A, b in B) costs 954.*

C1 to C3 are about numbers only, C4 and C5 about curves in the map, C6 and C7 put them together.

## C1. Arch families

Ports are numbers. A family gives each node x a finite set P(x) of ports and a rank ρ(x) in a linear order.

> **(AX)** If p < e < q, p, q in P(x), e in P(n) but not in P(x), and z in P(n) lies outside [p, q], then z is in P(x), and ρ(n) < ρ(x).

It is its own mirror image. A *constraint* of n is such a triple (p, e, q) for some x, with p, q in P(x), e in P(n), and no port of P(x) in between p and q.

**Windows.** *For constraints (p,e,q) from x and (p',e',q') from x' on n: p < q'.* Otherwise, say, q ≤ p' (the other order is the same with names exchanged). By (AX) e' is in P(x), e is in P(x'). Apply (AX) to x, n := x', e, z := q': ρ(x') < ρ(x). And to x', n := x, e', z := p: ρ(x) < ρ(x'). ∎
So s(n) = max of all p (−∞ if none) is less than t(n) = min of all q.

**Right parts.** Q(n) = the ports of P(n) that are > s(n). Left parts: those < t(n). Together they are P(n). For nonempty Q(n) let the *gap* γ(n) be the maximum of s(y) over all y with Q(y) ⊇ Q(n). Then γ(n) < min Q(n), and

- **(CR)** q in Q(y), e, m in Q(x), γ(y) < e < q < m ⟹ q in Q(x).
- **(AR)** q in Q(y), e in Q(x), γ(x) < γ(y) < e < q ⟹ q in Q(x).

(CR): otherwise x gives y a constraint (p,q,·) with p ≥ e > γ(y) ≥ s(y).
(AR): take y* with Q(y*) ⊇ Q(y), s(y*) = γ(y), and call it y. Let q not be in Q(x), so not in P(x). s(y) = p0 comes from a constraint (p0,e0,q0) of some w on y. Every x* with Q(x*) ⊇ Q(x) has s(x*) ≤ γ(x) < p0; so s(x) < p0.
If e < q0, then w and e give s(x) ≥ p0, no. So e ≥ q0 > e0. If e is not in P(y): e0 < e < q, and y gives s(x) ≥ e0 > p0, no. As γ(x) < s(y), some u is in Q(x) but not in Q(y).
If u > e0: u < q gives s(x) ≥ e0 by y, no; u > q gives s(y) ≥ e by x, no. If u < e0: u > p0 gives s(x) ≥ p0 by w, no. So u ≤ p0 < e0 < e. If e0 is not in P(x), then by (AX) q is in P(x), no. If it is, w gives s(x) ≥ p0, no. ∎

Left parts have the mirror image: gap g(n) = the minimum of t(y) over Q(y) ⊇ Q(n), all ports of Q(n) are < g(n), and
(CR) q in Q(y), m, e in Q(x), m < q < e < g(y) ⟹ q in Q(x); (AR) q in Q(y), e in Q(x), q < e < g(y) < g(x) ⟹ q in Q(x).

**Arms.** Every port e has an end f(e) > e; the arms (e, f(e)) are nested or disjoint; ends are different from ports, gaps and the points b. *Wanted: the relation "e < b < f(e) for some e in P(x)" has bounded cost.* It is the "or" of the same for right parts and for left parts.

## C2. Right parts

Nodes x with Q = Q(x) not empty; q = min Q, r = max Q. If b < q: no. If b > r: iff b < max f(e). Let q < b < r.

l(e) = the least γ(n) with e in Q(n). N(e) = the largest, over all y with e in Q(y), of the first port of Q(y) after f(e). Ports e < h are *joined* iff l(h) < f(e) < h < N(e).
- *l(e) < l(h) < e < h is impossible* by (AR).
- *Joined e < h have e < l(h)*: otherwise (CR) for n with γ(n) = l(h), h in Q(n), and y with the value N(e) gives h in Q(y), between f(e) and N(e).
- So the colouring lemma colours the ports with 54 colours such that joined ports differ (intervals (l(e), e), arms; equal l: the larger e is taken first).

Fix a colour i; E = the ports of colour i. For a number z that is not a port let in(z) be the innermost arm of E that contains z.
**key(z)** = (z) if there is none, and (key(l(c)), −c, z) if c = in(z). Compare keys lexicographically. λ(x) = the least γ(n) with Q(n) ⊇ Q(x). **Claim.** *For q < b < r: a port e in Q(x) ∩ E has e < b < f(e) iff key(b) < (key(λ(x)), −q, ∞).*

Write K < K' *strictly* if they differ at a place where both have an entry. Two facts, w and v gaps or points:
- (M1) If w < v, and in(v) does not exist or in(v) < w, then key(w) < key(v) strictly.
- (M2) If w = l(c) < v < c, c in E, then (key(w), −c) < key(v) strictly.

(M2) by induction on v: if d = in(v) is missing or < w use (M1). Otherwise w < d < v < c, so l(d) ≥ w. If l(d) = w: −c < −d. If l(d) > w: (M2) for l(d).
(M1) by induction on w: let d = in(v). If d is missing, key(v) = (v) and key(w) begins with a number ≤ w. Otherwise d < w < v < f(d); let c = in(w). c = d: clear. Otherwise c > d. If l(c) > d: (M1) for l(c). If l(c) < d, then l(c) ≤ l(d); if equal: −c < −d; if less: (M2) for l(c) < l(d) < c. ∎

*If.* Let e be such a port. First: for every v with e < v < f(e): key(v) begins with (key(l(e)), −e) or is strictly less. Let c = in(v), c ≥ e. c = e: clear. c > e: if l(c) > e use the same for l(c); otherwise l(c) ≤ l(e); if equal −c < −e; if less (M2) for l(c) < l(e) < c.
So key(b) < (key(l(e)), −e, ∞). And l(e) ≤ λ(x) < q ≤ e. If l(e) = λ(x): −e ≤ −q. If l(e) < λ(x): (M2). ∎
*Only if.* Let no port of Q(x) ∩ E have v in its arm, λ(x) < v < r (at the start v = b > q). We show key(v) > (key(λ(x)), −q, ∞), strictly. c = in(v). If c is missing or c < λ(x): (M1). Otherwise λ(x) < c < v, and c is not in Q(x).
 – l(c) > λ(x): go on with l(c). A port e of Q(x) ∩ E with l(c) in its arm would have f(e) < c (arms are nested, v is not in its arm); let p be the first port of Q(x) after f(e). p > c: e and c are joined, but have the same colour. p < c: (CR) with l(c) < p < c < r gives c in Q(x).
 – l(c) = λ(x): if c > q then (CR) with l(c) < q < c < r gives c in Q(x). So −c > −q.
 – l(c) < λ(x): c > q is impossible as before. If c < q: let n have γ(n) = l(c), c in Q(n), and n' have γ(n') = λ(x), Q(n') ⊇ Q(x). By (AR) every port of Q(x) is in Q(n), so λ(x) ≤ l(c), no. ∎

## C3. Left parts

Let g = g(x), and let B be the first port of Q(x) with f(B) > g, if there is one. Ports of Q(x) after B have arms inside that of B. So the relation is "B < b < f(B)", or the same for P = the ports of Q(x) before B. These sets P with the same gaps satisfy (AR), (CR), and now **f(e) < g(x) for all e in P(x)**.
q = min P, r = max P; b < q: no; b > r: iff b < max f(e). Let q < b < r.

Call the whole line an arm too (⊤, end ∞). By recursion from outside to inside: Jp(e) = the innermost *jump* arm that contains e strictly (⊤ if none); e is a *jump* arm iff some y has e in P(y) and g(y) in the arm Jp(e); then sh(e) = the largest such g(y). Jump arms with the same Jp are disjoint.
Let c = Jp(q).

**Case 1: g is in the arm c.** *b is covered iff there is a jump arm c' with Jp(c') = c that contains b, and g ≤ sh(c').*
**Case 2: g > f(c).** *Then c is a jump arm with f(c) < g ≤ sh(c), so g is in Jp(c). For b > f(c): b is covered iff there is a jump arm c' with Jp(c') = Jp(c) that contains b, and g ≤ sh(c').*
Case 2, first part: let y have c in P(y), g(y) = sh(c) > f(c). If g(y) < g: (AR) with c < q < g(y) < g gives c in P(x), but c < q.
Both: let c° = c or Jp(c), the arm with g in it. "If": c' ≥ q (else q is in the arm c'; in case 2 c' is disjoint from c). If c' = q fine. Otherwise y with c' in P(y), g(y) = sh(c'), and q < c' < r < g(y): (CR) gives c' in P(x).
"Only if": e in P(x), e < b < f(e); in case 2 e > f(c), as arms are nested. If Jp(e) = c° then c' = e. Otherwise let c' be the outermost jump arm inside c° that contains e. q < c' as before (or c' = q, then g ≤ sh(c') at once). If sh(c') = g(y) < g, then f(c') < g(y), c' < e < g(y) < g, so c' is in P(x) by (AR), and g ≤ sh(c'). ∎

**Case 2, b < f(c).** G(e) = the largest g(y) with e in P(y); e is *free* iff G(e) > f(Jp(e)). Let FC(x) be the largest f(e) of the e in P(x) with e < f(c). *b is covered iff b < FC(x), and there is a free port e with Jp(e) = c, q ≤ e < b < f(e).*
"Only if": b is covered by e in P(x), e < f(c). If Jp(e) ≠ c let c' be the outermost jump arm inside c that contains e: some y has c' in P(y), f(c') < g(y) < f(c) < g, so by (AR) c' is in P(x). So we may take Jp(e) = c, and G(e) ≥ g > f(c).
"If": let m be the last port of P(x) before f(c). If e ≤ m: G(e) > f(c) > m, so (CR) with q < e < m gives e in P(x) (or e = q or e = m). If e > m, then b > m, and b < FC(x) is enough. ∎

**As comparisons.** Let c_1 ⊃ c_2 ⊃ ... be the jump arms that contain b, u_k(b) = the last free port e < b with Jp(e) = c_k, b < f(e) (c_0 = ⊤; −∞ if none).
key2(b) = (sh(c_1), c_1, sh(c_2), c_2, ...); key2(x) = (the same for the jump arms that contain or are c°, then g). "There is c' with g ≤ sh(c')" iff key2(x) < key2(b), prefixes being smaller.
key1(b) = (u_0, c_1, u_1, c_2, ..., u_k, ∞); key1(x) = (u_0(q), c_1, ..., c, q). "There is such a free e" iff key1(x) < key1(b). For j less than the level of c, u_j(q) = u_j(b), since free arms e with Jp(e) = c_j that contain q or b contain c_{j+1}. ∎

## C4. Curves without drawings

The map is given by the clockwise order of the neighbours of every vertex. *No crossing* (`PMap.planar`): if F is a set of edges that is even at every vertex, the corners of the map can be coloured 0, 1 so that the colour changes exactly when one steps over an edge of F at a vertex; the two sides of an edge have the same colours at both ends.
So a vertex without edges of F has one colour, and along a path that avoids F the colour does not change.

D is an acyclic digraph with one source x0, T its left-first search tree (clockwise), T' the right-first one. W(v), W'(v) = the paths from x0 to v. e(v) = the edge by which T enters v; rk(v, ·) = clockwise rank at v counted from e(v). A, L as in part A. Facts:
(D2) u ≤ b ⟹ A u b or L b u. (D3) If v is on W(b), v ≠ b, and v → o, o ≤ b, then the edge of W(b) at v is not after o.

**(Left side)** *Let x be a vertex, D on W(x) and on W'(x), D ≠ x, such that no vertex strictly between D and x is a turn of x. F = W[D,x] + W'[D,x]. Then x0 and all vertices v that do not satisfy D ≤ v have the same colour, say 0; and at every vertex v of W(x), D ≤ v, v ≠ x, the corners between e(v) and the next edge of W(x) that come before all edges of F have colour 0; after e(x) the colour is 0. If e(x) ≠ e'(x) then the inner corners of x (clockwise between e'(x) and e(x)) have colour 1.*
At D the edges of F are the edges w, w' by which W and W' leave; w is not after w' by (D3). At v in between, e'(v) does not come before the edge of W, as v is no turn. ∎

## C5. The middle part

The star map: x0 → ports, in the order of the line → further vertices. R(v) = the ports that reach v.
For a vertex v ≠ x0 let D(v) be the first vertex after x0 that is on W(v) and on W'(v). D(D(v)) = D(v).
For an edge p → y and a vertex x with D = D(x) say that p → y *enters x from the right* if not D ≤ p, y is on W(x), D < y, and y = x or the edge comes before the next edge of W(x) in rk(y, ·).
- Z: all sets R(D), D = D(D). Rank: later in T is smaller.
- B1(x) = the ports e with not e ≤ D(x), such that e reaches the tail of an edge that enters x from the right. Rank: the order in which the search T leaves the vertices.
- B2(x): the same in the mirror image.

**Cover.** R(x) = R(D) ∪ B1(x) ∪ B2(x). Let e ≤ x, not e ≤ D. Let y be the first vertex with D ≤ y on a path from e to x, p the one before; y ≠ D. D is on W(y) and W'(y) by (D2). If y = x, fine. Otherwise suppose that e is in neither set.
If y is on W(x), let o be the next edge of W(x); it comes before p → y in rk. If not, L x y; let o be any edge y → o with o ≤ x; if p → y came before o, then x would be after y in T (x would be under this edge, A1, (N)). So: o comes before the edge, clockwise from e(y). The same for o', counterclockwise from e'(y).
If we can take o = o' this says that p → y lies in the inner corner of y; by (Left side) p has colour 1 for the curve of D and y (D replaced by the last turn of y if that is later), but not D ≤ p, so p has colour 0. If o ≠ o' then y is on both paths, and p → y lies between them, or it is inner as before. Then F = W[y,x] + W'[y,x] has at y only the edges o and o', p and the tail of e(y) lie on different sides, but both are not ≥ y. Contradiction. ∎

**(AX) for Z.** If p < e < q, p, q in R(x), e in R(n) − R(x), z in R(n) outside [p,q], then z ≤ x: take paths from p and q to x and close them by x0; e and z have different colours at x0, a path from e to n does not meet the curve, so one from z to n does. (This holds for all x and n.)
Order: let x = D(x), e between two ports of R(x), not e ≤ x, e ≤ n. Then n comes after x in T. W(x) and W'(x) have only x0 and x in common, and begin with the first and the last port of R(x). e, and so n, has colour 1 for F = W(x) + W'(x). If n is not below x and comes before x, W(n) leaves W(x) to the left, at a corner of colour 0, and can meet W'(x) only in a vertex m ≤ x, L m x, against (D2). ∎

**Different D.** *Let p1, p3 in B1(x), p1 < e < p3, e in B1(n) − B1(x), z in B1(n) outside [p1,p3]. Then D(x) = D(n).* Let D = D(x), d = D(n). Ports of x outside R(D) lie in one gap of R(D): else the first paragraph with D in the place of x. So not e ≤ D, and e lies between two ports of R(D); by the order for Z D is before n in T and in T'. Also d is before x: if e ≤ x use e, otherwise z ≤ x by the first paragraph, use z.
L D d would put D's descendant x before d; L d D puts n before D. So A D d or A d D, and the same for T'. If A D d then not A' d D, so D is on both paths of d, D = d. ∎

**(AX) for B1.** Let D(x) = D(n) = D, p1, p3 in B1(x), with edges g1 = (p01 → y1), g3 = (p03 → y3). C = x0 → p1 ⇝ p01 → y1, W(x) between y1 and y3, y3 ← p03 ⇜ p3 ← x0. D is not on C.
*(1) If z is in B1(n) − B1(x), then the last corner of n (before e(n)) has the colour of z at x0.* Let z ⇝ p → y be as in the definition. The path to p avoids C (a vertex of W(x) below D is ≥ D; one on the paths from p1, p3 would give z in B1(x)). If y is not on W(x), no vertex of W(n) from y on is. If y is on W(x), then y ≠ x, and p → y comes after the next edge w of W(x);
so the edge of W(n) at y comes after w too, and later vertices of W(n) are not on W(x). All edges of C at y have rank at most that of w. ∎ So e and z, both in B1(n) − B1(x), cannot be on different sides: this is the first half of (AX).
*(2) If T leaves n not before x, then the last corner of n has the colour of D*, and this is the colour of the first port of R(x), outside. Follow W(n) from D: along W(x) the corners after the edge of W(x) keep their colour, since the edges of C at its vertices have at most this rank; W(n) leaves it after that edge, or n is on W(x). ∎ By (1) this is the second half. ∎

## C6. What the search trees see

T and T' are the search trees of D. B is closed backwards, so paths of T and T' to vertices of B stay in B. a in A. S(a) = the lowest contacts of a: those that no other contact of a reaches. Two of them never reach each other.

**Lemma C6.** *Let s1 and s2 be the first and the last element of S(a) in T, and s3 the last one in T'. Some contact of a reaches b in B iff a contact of a is above b in T, or in T', or one of s1, s2, s3 reaches b.*
Suppose that some contact reaches b, and the rest is false. Take s in S(a) that reaches b. So s is none of the three, and L b s, L' b s. Everything in A that reaches a, and a itself, has one colour for every curve in B, since an edge from such a vertex cannot lead into B.
*Curve 1.* Let o be the first edge of a path Q from s to the first vertex v0 on W(b), and F = W(v0) + W(s) + Q; x0 has colour 0 at the reference. s2 is not on F, and L s s2, so s2 has colour 0 (W(s2) leaves the two paths at a vertex to the right and does not meet F again), and so has a. At s the edges of F are e(s) and o, and the corner just after e(s) has colour 1. So the edge from s towards a comes after o, clockwise from e(s).
Mirrored, with s3 and Q up to W'(b), beginning with the same edge: it comes after o counterclockwise from e'(s). So a is joined to s in the inner corner of s.
*Curve 2.* F = W[d,s] + W'[d,s], d = the last turn of s, or x0. By (Left side) a has colour 1, and so has s1. But L s1 s: W(s1) leaves W(s) to the left, at a corner of colour 0, and meets W'(s) only in vertices m ≤ s, L m s, against (D2). So s1 has colour 0. ∎

## C7. The star map

Shrink T, cut down to B, to the point x0. The edges from B to A become the edges of x0 to the ports, in the order of the walk round T; the rest is the digraph on A. This is the star map of C5. It has no crossings: given F on it, put on an edge u → v of T the sum of F over the ports at the vertices below v; this is even at every vertex, and the colour at a corner of T is the sum of F over the ports before it.
Port e at t, b below t in T, b ≠ t: in the walk round T the vertex b is passed after e and before T leaves t, or before e and after T enters t. So "a contact of a is above b in T" is an "or" of two relations of C1 to C3, one of them mirrored, for each of the three families of C5. One family costs 74, so this costs 2 · 3 · 74 = 444.
The same for T'. "s1 reaches b" costs 22 by part A (20, and 2 for s1 = b); the same for s2 and s3. Together 2 · 444 + 3 · 22 = 954. ∎

# Part D. The theorems

## D1. From a drawing to a map

Let the graph be drawn with straight edges that meet only in common ends (this is no restriction, by Wagner and Fáry). Turn the plane a little, so that no two vertices are above one another. At every vertex order the edges clockwise. To see that this has the property "no crossing" of C4, let F be a set of edges that is even at every vertex.
Colour every point that is on no edge by the parity of the number of edges of F straight above it. Move along an edge from one end to the other, just above it and just below it: the colours can change only when a vertex passes above, and there they do not change, since F is even at it. ∎

## D2. Layers

Let P be a finite poset with a planar cover graph. Choose a minimal element in every component of the graph; these are layer 0. Layer 1 is everything above layer 0, layer 2 everything else that is below layer 1, layer 3 everything else above layer 2, and so on. Write λ(x) for the layer of x.
If x ≤ y and the two are in different layers, then these are neighbouring layers, λ(x) is even and λ(y) is odd. If x ≤ y and λ(x) = λ(y), then everything between x and y is in this layer.
Turn the edges of the cover graph outward: an edge leads to its end in the later layer, and inside a layer it leads up if the layer is odd and down if it is even. Add a vertex x0 with an edge to every element of layer 0. There is one such element in every component, so the map has still no crossing. The digraph D has no cycles, and one source.

- *Same layer.* If λ(x) = λ(y) is odd, then x ≤ y iff x reaches y in D. If it is even, x ≤ y iff y reaches x. This is part A.
- *Neighbouring layers.* Let λ(x) = λ(y) + 1 = k be even. Then x ≤ y iff some contact of x reaches y in D, where B consists of x0 and the layers before k. If λ(y) = λ(x) + 1 = k is odd, then x ≤ y iff some contact of y reaches x. This is part C.

**All layers at once.** Part C has one B, and here B depends on k. So take a copy of the map for every k, side by side, with the one vertex x0 joined to all of them, and let B be the set of all vertices of copy k in layers before k, for all k, and x0. This is one map, with one B. For x in layer k use x in copy k, for y in layer k − 1 also y in copy k. So 954 comparisons and two more for "λ(x) = λ(y) + 1" are enough for all layers. ∎

**Counting.** Which of x, y is in an even layer: 1 comparison. Neighbouring layers: 2 · 956. Same layer: 2 for the parity, 2 for λ(x) = λ(y), and 20 + 2 for each of the two directions. Together 1961. One comparison g(x) < g(y) on P is decided by two linear orders, which break ties in opposite ways. So 3922 linear orders are enough. This is Theorem 1. ∎

## D3. Digraphs with cycles, and labels

Let G be a planar digraph. If there is an edge a → b such that b reaches a, contract it. The contracted graph has a map without crossings again: the edges of a and b are put together in the order in which one meets them on a walk round the edge. What can be reached does not change, if b is replaced by a. Go on until there is no directed cycle left. Now "reaches" is a partial order, and its cover graph is a part of the graph that is left. By D2 it is decided by 1961 comparisons.

*Labels.* Let n be the number of vertices and w = ⌊log₂ n⌋ + 1. Replace the values of each of the 1961 functions by their ranks, which are numbers below 2^w. The label of v has 1961 + 1 numbers with w bits each: the ranks of v, and the number of the vertex to which v was contracted. Then it has the table of the Boolean function, 2^1961 bits, which does not depend on n. The length of the label gives w, so one rule reads all labels. This is Theorem 2. ∎
