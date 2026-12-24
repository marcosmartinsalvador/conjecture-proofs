# A k-th neighbourhood theorem, and loops of length at most 4

24 Dec 2026. The whole proof is in Lean in this folder (`Reduction.lean` = step 1, `Tournament.lean` = step 3, `Main.lean` = step 4,
`Final.lean` = the end of step 2, `Cycle.lean` = the corollary).

All digraphs are finite, without loops. `G` also denotes the reflexive relation (arcs and all pairs (v,v)). Products are
relation products, `G^s` = "reachable in at most s steps", `XG^s` = the set reached from the set X. For a relation H,
`H_v` = {y : (v,y) in H}. H is *oriented* if H ∩ H^T = Δ (and Δ ⊆ H).

**Theorem.** Let j >= 1 and let G have no directed cycle of length at most 2j. Then some vertex v satisfies
|N_1(v)| + ... + |N_{j+1}(v)| >= (j+1) |N_1(v)|  (N_i = vertices at distance exactly i; N_1 = out-neighbours).

j = 1 is Seymour's second neighbourhood conjecture (OpenAI, Sept 2026). The proof below extends the short proof of
Bourneuf, Charbit, Coulomb and Thomassé (arXiv 2611.32872), which is the case j = 1. Step 1 extends Lemma 2.2 of OpenAI's
paper, which goes back to Seacrest (arXiv 1808.06293).

**Corollary (j = 2).** If every in-degree and every out-degree is at least r >= 1 and there is no directed cycle of length
at most 4, then n >= 4r + 1. So minimum in- and out-degree >= n/4 forces a directed cycle of length at most 4, and
the conjecture of Behzad, Chartrand and Wall (1970) holds for girth 5. It is best possible: 4r + 1 points on a ring, arcs to
the next r points (`Checks.lean`). Proof: take v from the theorem. The ball of radius 3
has at least 3r + 1 points and misses the in-neighbours of v (else a closed walk of length <= 4).
In general, for j >= 2, no cycle of length <= 2j gives n >= (j+2) r + 1.

## Step 1. From one vertex to all sets

Let k = j+1. Suppose the theorem fails; take a counterexample G with fewest vertices, then fewest arcs. Then G is strongly
connected with at least two vertices (a sink satisfies the claim; a terminal strong component would be a smaller
counterexample). **Claim:** for every S with ∅ ≠ S ≠ V:   |SG^k| - |SG| < (k-1) (|SG| - |S|).   (1)

Let E = SG \ S, nonempty. For T ⊆ E put g(T) = |TG^{k-1} \ (S ∪ T)|, so g(∅) = 0, and g(E) = |SG^k \ SG| because
SG^k = S ∪ EG^{k-1}. For T ≠ E delete from G all arcs from S to E \ T. The result G' has fewer arcs, no short cycles, so some v
satisfies the claim in G'. If v lost no out-neighbour it would satisfy it in G. So v is in S and Q = N_1(v) ∩ (E \ T) ≠ ∅.
Write B, B' for the balls of radius k around v in G, G', d = |N_1(v)|. Then |B'| - 1 >= k(d - |Q|), |B| - 1 <= kd - 1, so
|B| - |B'| <= k|Q| - 1. In G' a walk from v that leaves S enters T, so B' ⊆ S ∪ TG^{k-1}. As QG^{k-1} ⊆ B,
B \ B' contains QG^{k-1} \ (S ∪ TG^{k-1}), which is the disjoint union of Q \ TG^{k-1} and
C = QG^{k-1} \ (S ∪ T ∪ Q ∪ TG^{k-1}). Hence |C| - |Q ∩ TG^{k-1}| <= (k-1)|Q| - 1. The left side is g(T ∪ Q) - g(T). Start at T = ∅ and
repeat until T = E: g(E) < (k-1)|E|.

## Step 2. The potential

f(X) = |XG| + |XG^2| + ... + |XG^j| - j|X|.  It is submodular (each |XG^s| is) and
f(XG) - f(X) = |XG^{j+1}| - |XG| - j(|XG| - |X|) < 0 for every nonempty proper X, by (1).   (2)

*Extensions*: oriented relations H ⊇ G^j. G^j is one, as G has no cycle of length <= 2j. Φ(H) = sum over v of f(H_v).
For t = 1..j the residual R^t is the largest relation with G^t R^t ⊆ H, i.e. R^t_x = ∩ {H_y : (y,x) in G^t}.
Then R^t ⊆ H, and G^{j-t} ⊆ R^t because G^t G^{j-t} ⊆ H.

**R^t G^t is an extension.** It contains G^{j-t}G^t. If x R^t a G^t y and y R^t b G^t x, then (a,b) and (b,a) are in G^t R^t ⊆ H,
so a = b. Now a G^t y and y R^t a are both in H, so y = a, and in the same way x = a.

H is *saturated* if Φ(H') >= Φ(H) for all extensions H' ⊇ H; equivalently, adding arcs at one vertex u, keeping H
oriented, never lowers f(H_u).

**Main lemma.** If H is saturated, then Φ(R^1) + ... + Φ(R^j) <= j Φ(H).

**End of the proof.** Take an extension H with Φ(H) least; it is saturated. Every row of R^t is nonempty. The rows of the
extension R^t G^t miss all in-neighbours of v (there is one), so the sets R^t_v G^i, i <= t, are nonempty and proper and (2) gives
f(R^t_v G^t) < f(R^t_v). So sum_t Φ(R^t G^t) < sum_t Φ(R^t) <= j Φ(H), and some R^t G^t is below the minimum. Contradiction.

## Step 3. The main lemma when H is a tournament

(Every two vertices are adjacent in H.) For s, t in 1..j we show
|R^t G^s \ R^t| + |R^s G^t \ R^s| <= |H G^s \ H| + |H G^t \ H|.   (3)
Summing over all s, t gives twice the main lemma, since Φ(H) = sum_s |HG^s \ H|, and the same for R^t.

Let (v,y) be in R^t G^s \ R^t. Then v ≠ y. If (y,v) in H, then (v,y) is in HG^s \ H. Keep the pair (v,y): kind A.
If (v,y) in H, there is u with (u,v) in G^t, y not in H_u; so (y,u) in H and (y,v) in HG^t \ H. Take the pair (y,v): kind B.
In the same way R^s G^t \ R^s gives pairs of HG^t \ H (kind C: the pair itself) and of HG^s \ H (kind D: the reversed pair).
So HG^s \ H gets the kinds A and D, HG^t \ H the kinds B and C, and each kind is injective. If (a,b) had kinds A and D, then
a R^t x G^s b and b R^s y G^t a, so (y,x) in G^t R^t ⊆ H, (x,y) in G^s R^s ⊆ H, x = y; then x G^s b, b R^s x are both in H, so b = x,
and x G^t a, a R^t x give a = x: a contradiction. Kinds B and C: the same with s, t exchanged.

## Step 4. The main lemma for every saturated H

Induction on the number of non-adjacent pairs of H. Let z have a non-neighbour, U = the set of its non-neighbours. For S ⊆ U
saturation at z gives f(H_z ∪ S) >= f(H_z), that is
sum_{s=1..j} |SG^s \ H_z G^s| >= j |S|.
By Hall's theorem every u in U gets j partners (x,s), all different, with x in uG^s \ H_z G^s.

Among the extensions H' ⊇ H with H'_v = H_v for v not in U, and z in H'_u for all u in U, choose one with least Φ. It is
saturated: a bad set of new arcs at u in U contradicts the choice of H', at u not in U the saturation of H. It has fewer
non-adjacent pairs. Let R'^t be its residuals; R^t ⊆ R'^t.

(a) If R^t_x ⊆ T ⊆ R'^t_x, then f(R^t_x) <= f(T). Take T with f(T) least, and then smallest. For (y,x) in G^t we have T ⊆ H'_y and
f(T ∩ H_y) <= f(T) + f(H_y) - f(T ∪ H_y) <= f(T), because H is saturated at y and H_y ⊆ T ∪ H_y ⊆ H'_y. So T ⊆ H_y. All y together: T = R^t_x.

(b) Let (x,s) be a partner of u. If (y,x) in G^s, then y is not in H_z (else x in H_z G^s), so (y,z) in H or y in U; so z in H'_y.
Hence z in R'^s_x. As (u,x) in G^s: R'^s_x ⊆ H'_u and R^s_x ⊆ H_u. By (a), f(R'^s_x ∩ H_u) >= f(R^s_x). By the choice of H',
f(R'^s_x ∪ H_u) >= f(H'_u). Submodularity: f(R'^s_x) - f(R^s_x) >= f(H'_u) - f(H_u).

By (a) all differences f(R'^s_x) - f(R^s_x) are >= 0. Adding (b) over all u and all partners:
sum_s (Φ(R'^s) - Φ(R^s)) >= j (Φ(H') - Φ(H)). With the main lemma for H' this gives it for H.
