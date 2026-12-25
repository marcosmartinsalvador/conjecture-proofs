# Pósa's conjecture for every n

**Theorem.** Let G be a graph on n >= 3 points in which every point has at least 2n/3 neighbours. Then G contains the square of a Hamiltonian cycle: all its points can be put in a round order in which any two points at distance one or two are joined.

This was asked by Pósa in 1962. It was known for n >= 2·10^8 (Châu, DeBiasio, Kierstead 2011, after Komlós, Sárközy, Szemerédi 1996). The proof below needs no large n and no regularity lemma. It is elementary, apart from a finite computer search for n <= 30.
The step from a long square cycle to a Hamiltonian one (part A) is known since Fan and Kierstead (1996); the proof given here is our own.

The whole proof is in Lean, in this folder. The names in brackets are those of the Lean files. This page is a guide to them: small conditions on numbers are left out here and are checked there.

## 1. The plan

A *square cycle* is a round order c_0, c_1, .., c_{c-1} of some of the points in which any two at distance one or two are joined. We look at a smallest counterexample G and a longest square cycle C in it, with c points.

- **Part A** (section 2). c <= 2n/3. More exactly: it is enough to treat n = 3k, and there c <= 2k.
- **Part B** (sections 3 to 11). c <= 2k is impossible for n = 3k, if k >= 11, or if k = 10 and c >= 17.
- **Small cases** (section 12). k <= 9, and k = 10 with c <= 16: a finite search, with certificates that Lean checks.

**What is used about C.** If a stretch of C is replaced by a square path with the same two first and the same two last points, and with more points, the result is a longer square cycle. That is never possible. All the lemmas below come from such moves.

## 2. Part A

**Theorem A** (Fan and Kierstead 1996). *Let G have n points and least degree at least 2n/3, and let the theorem hold for fewer points. If G has a square cycle on more than 2n/3 points, it has one on all points.* [`Long.lean`, `Join.lean`]

If n is not a multiple of 3, take one point away: the rest still satisfies the condition and has a square cycle on all its n-1 points. So only n = 3k matters, once Theorem A is known.

Let C be a longest square cycle, 2n/3 < c < n; among these one with most pairs c_t ~ c_{t+3}, then most pairs c_t ~ c_{t+4}. H = the h points outside; for x in H, m(x) = 1 + the number of points of H not joined to x, d(x) = the number of places it sees.

1. **Chord bound.** 3 d(x) <= 2c+1, so 3 m(x) <= h+1. Nobody sees four places in a row, nor the pattern 1110(110)..(110)111: else x could be exchanged with points of C, or a longer cycle appears. The rest is counting. (Used in part B as well.) [`Chord`, `Fk`, `Bound`]
2. **Links.** Let x y .. y' x' be a square path in H with p points, x ~ c_t, c_{t+1}, y ~ c_{t+1}, y' ~ c_s, x' ~ c_s, c_{s+1}. Then s-t is not in [2, p+1]. [`Link`]
3. **Interval lemma.** If two disjoint edges xy, x'y' of H are linked in all directions by paths with at least L >= 5 points, and both r = d(x)+d(y)-c and r' = d(x')+d(y')-c are at least 3, then 2(r+r') <= c-2L+10. (Follow the sum of the two rows round the cycle: it gives r intervals, from a place that both ends see to the next such place. By 2, intervals of the two edges either meet or are far apart.) [`Levels`, `Interval`]
4. **H complete.** The interval lemma leaves one exact pattern: two windows of three places that all of H sees. There a longer cycle is written down. [`Exact`, `Full`, `Full2`]
5. **Triangles.** m(x)+m(y)+m(z) <= h-1 for each triangle in H. A potential on windows of five places; Lean goes through the 21,500 windows. [`Tab`, `Rows`, `Tri`]
6. **H not complete.** Two disjoint edges of H with a missing pair between them are linked by a path through nearly all of H, and the interval lemma is broken if m at the four points is large enough. If three points with 3 m >= h-2 form a triangle, step 5 gives such edges; if not, there are few such points and the edges are chosen by hand. [`T1`, `T1b`, `Light`, `Heavy`]
7. **Two or five points left over.** The points outside see exactly 2 of every 3 places, and all points can be woven into one cycle. [`Shape`, `Weave`, `Small`, `Five`]

## 3. Part B: the setting

n = 3k, every point has at least 2k neighbours, the theorem holds for fewer points, and c = 2k+1-u with u >= 1. H = the points outside C, so |H| = k+u-1. For a place t (taken modulo c) let S_t be the set of the points of H joined to c_t. For x in H let

- d(x) = the number of places that x sees (that is, x is in S_t),
- M(x) = the set of x and of all points of H not joined to x; m(x) = |M(x)| >= 1.

**Easy facts.** [`Bridge.lean`]
1. |S_t| >= u, and if |S_t| = u then c_t is joined to all other points of C. (Count the 2k neighbours of c_t.) We then call the place t *free*.
2. d(x) >= k+1-u+m(x). (Count the neighbours of x.)
3. Nobody sees four places in a row, and 3 d(x) <= 2c+1. (Part A.) It follows that 2u <= k+3. [`Gap.lean`]

A *pair* of x is a place t with x in S_t and S_{t+1}. By fact 2, with zz(x) the number of places t with x neither in S_t nor in S_{t+1}:

    (P)   number of pairs of x  >=  2 m(x) + 1 - u + zz(x).

λ(x) is the number of runs of at least two places in a row that x sees.

**In and out.** Let xy be an edge of H and t a pair of x. We go *in* at t by xy if y is in S_{t+1}, or if y is in S_t and t+1 is free: then C can be left behind c_t (or c_{t+1}, after exchanging the two) towards x and y. We go *out* at t by xy if y is in S_t, or if y is in S_{t+1} and t is free.

**Four facts from longer paths in H.** The induction hypothesis gives long square paths in dense parts of H. From them:

- **(F1)** Let xy and x'y' be disjoint edges of H with d(x)+d(y) >= c+2 and d(x')+d(y') >= c+2. Then both sums are exactly c+2, and there is a place o such that both edges are *at o*: both ends see c_{o+1}, one end sees c_o, and one end sees c_{o+2}. [`F1*.lean`]
- **(LK)** Let xy and x'y' be disjoint edges of H, m(x), m(x') <= u. If we go in at t by xy, then we do not go out at t' by x'y', for t+2 <= t' <= t+1+c/2. [`Lk*.lean`]
- **(NB)** Let x in S_j - S_{j+1}, x' in S_{j+1} - S_j, and let xy, x'y' be disjoint edges with y in S_j, y' in S_{j+1}. If H has a square path x y .. y' x' with p points, then one of these holds:
 k + m(x) <= |S_j| + λ(x) + 1; or the same for x' and j+1; or p + u + m(x) + m(x') <= |S_j| + |S_{j+1}| + λ(x) + λ(x'). [`Bridge.lean`, `nb`, `nb2`]
- **(HJ)** Call a place e *big* if |S_e| >= k-1. Let e < e' <= e+8 be big. Let a be in S_e, and in S_{e-1}, or in S_{e-2} with e-1 free. Let a' be in S_{e'}, and in S_{e'+1}, or in S_{e'+2} with e'+1 free. Then a = a'. [`Bridge2.lean`, `hj`]

(LK), (NB) and (HJ) need that the parts of H used are dense enough; where they are used this is a condition on numbers, and Lean checks it.
*Path lemma.* [`Ring`, `Thru`] Let A and B be two square paths in H, and S a set of other points of H such that each point of S misses fewer than |S|/3 points of S. By induction S has a square cycle on all its points. Then A and B can be joined through S: if the last two points of A miss s1 and s2 points of S, and those of B s1' and s2', at most about (s1+2 s2+s1'+2 s2')/2 points of S are left out.
*Proof of (F1).* Join the two edges by the path lemma, with a common neighbour of the two ends added where this helps. The path is so long that the interval lemma gives d(x)+d(y)+d(x')+d(y') <= 2c+4, and with equality all intervals meet in one place. That one of the four possible paths is long enough is a condition on m at the four points: an estimate for c >= 33, a finite check in Lean for 17 <= c <= 32. [`F1def`, `F1fin`, `F1a` to `F1d`, `F1`]
*Proof of (LK).* We need a square path x y .. y' x' in H with at least (c-1)/2 points; then going in at t and out at t' gives a longer cycle [`Swap`]. By (F1), if m(x)+m(y) >= u+2 then every edge disjoint from xy has m-sum at most u. So the edges with sum at least u+2 are none, or they form a star, or a triangle. Each end gets one or two common neighbours more if its last point misses many others; the centre of the star, or the rest of the triangle, is used in an end or left out; so are a few more points that miss too many. The path lemma does the rest. [`LkP` to `LkU`, `Lk`; the numbers in `LkA` to `LkG`]
*Proof of (NB).* If x can be left at distance a behind j and entered at distance b ahead, every place between is seen by x at most every second time, but for the runs. The path must not make C longer, so a+b is large for x and for x', and the count of the places that x sees gives the inequality.
*Proof of (HJ).* A big place sees nearly all of H, so a and a' have partners in S_e and S_{e'}, and a path with at least 8 points from the one pair to the other replaces at most 7 places.

**Consequence of (LK), "stuck".** Let t be a pair of x, t' a pair of x', x ≠ x', m(x), m(x') <= u, and let t, t' be *far*: at distance at least two both ways round. One of the two ways round is short enough for (LK). So there are two sets A = S_t or S_{t+1}, and A' = S_{t'} or S_{t'+1}, such that all partners y in A of x and y' in A' of x' (y ≠ x', y' ≠ x) are the same point. If |A| = u, the other place of the pair may be used as well.

## 4. The Main Lemma [`Three.lean`]

**Lemma.** Let R be a subset of H and let I be a stretch of at least 15 places such that, for t in I,
(a) every point with pair t is in R; (b) S_t has a point outside R;
(c) t or t+1 is big, or else R is not empty, |R| <= u-2, and all of R has pair t.
Then (HJ) fails for two places in I. If t or t+1 is always big, a stretch of 9 places is enough.

*Proof.* Among four places in a row one is big: if not, (c) gives a point of R that sees all four. So there are big places e1 < e2 < e3 in I, each at most 4 after the one before.
At a big place e there is always a point a as in (HJ), on both sides. For if S_e and S_{e+1} are disjoint, then |S_{e+1}| = u, e+1 is free and S_{e+1} is all of H - S_e; a point of S_{e+2} outside R is not in S_{e+1} by (a), so it is in S_e.
If (HJ) holds, all these points, for e1, e2, e3, are one point a: a goes in at e1 and e2, and out at e2 and e3.
*a in R.* Then a sees e1-1, e1, e2-1, e2, e2+1 (if S_{e-1} and S_e were disjoint, a point of S_{e-2} outside R would have to be a). If e2 <= e1+2, a sees four places in a row. If e2 >= e1+3, then e1+1, e1+2 are not big, so by (c) a sees them too, again four in a row.
*a not in R.* Then S_{e2} and S_{e2-1} are disjoint, so S_{e2-2} is contained in R and a, and |R| >= u-1. So (c) says that one of two neighbouring places is always big, and e2 <= e1+2. But S_{e1} and S_{e2} have at least two common points: for e2 = e1+1 this contradicts disjointness, for e2 = e1+2 both would have to be a. ∎

**How it is used.** Let all points with a pair in I be in R. If neither j nor j+1 is big, take x in S_j - R and x' in S_{j+1} - R with partners outside R. (NB) with a path through nearly all of H - R gives a lower bound for |S_j ∩ S_{j+1}|, and this set is contained in R. If R is small this is impossible, or R is all of S_j ∩ S_{j+1}. So:

**Corollary.** [`Top3.lean`, `Quiet.lean`] There is no small set R such that outside R nobody has a pair, or all pairs are at two places z and z+1. (Small: |R| < u/2 or so; the exact conditions are in `close_gen`, `quiet_end`, `window_end`.)

## 5. Exact edges [`Hub.lean`, `Ex.lean`]

Call an edge xy of H *exact* if d(x)+d(y) = c+2. By (LK), two disjoint edges at o and at o' have o = o'. We say that o is a *hub* if every edge of H is disjoint from some edge at o.

**Lemma H.** Let o be a hub, m(x) <= u, and t a pair of x other than o and o+1. Then S_t = S_{t+1} = M(x), so m(x) = u.
*Proof.* Let y be a partner of x. The edge xy is disjoint from an edge at o, and we can go in and out at o by this edge. So by (LK) y is not in S_{t+1} (or not in S_t, the other way round). So one of the two places is contained in M(x), has u points and is free, and then the other place is contained in M(x) too. ∎

Not everybody has both pairs o and o+1, because S_{o+3} is not empty and nobody sees four places in a row.

**Lemma E (extreme case).** Let u >= 2 and let o be a hub. There is no set M of u points of H with M(x) = M for x in M and m(y) = 1 for all others.
*Proof.* Let D be the set of the places t with S_t = S_{t+1} = M. By Lemma H, x in M has its pairs in D or at o, o+1, and y outside M only at o, o+1. By (P), x has at least u+1 pairs, so |D| >= u-1. And y has at least 3-u+|D| pairs, as it does not see the places of D. So |D| = u-1, and everybody has both pairs o and o+1. ∎

**u = 1** [`One.lean`]. All edges have sum at least c+2, so by (F1) all are exact, m(x) = 1 for all x, and there is a hub o. Let D_x be the places t with S_t = S_{t+1} = {x}. x has at most |D_x|+2 pairs, and at least 2+zz(x) >= 2+|D_y|+|D_z| for any two others y, z. The same for y and z gives |D_x| = 0 for all x, so everybody has both pairs o, o+1. Contradiction.

## 6. Light points [`Far.lean`, `Window.lean`]

Let u >= 3. Call x *light* if m(x) <= u-2, and *heavy* otherwise.

**Lemma L.** Two different light points have no far pairs.
*Proof.* Let a, b be light with far pairs t, t'. A has at least u points, so a has a partner w in A other than b, and b has one in A'. These are the same point w, and there is no other. So S_{t+1} (or S_t) is M(a) with b and w, has u points and is free; so both places of t are this set, and both places of t' are M(b) with a and w. In both sets all points have the pair, so (LK) says that no edge inside the first is disjoint from an edge inside the second. The two sets contain the triangle abw, so they are the same set Q, m(a) = m(b) = u-2, and a, b are joined to all points outside Q.
A point z outside Q that is not heavy has no pair: else it would be stuck with a and with b, which have partners b, w and a, w in Q. And z does not see the four places of t and t', so zz(z) >= 2.
*u = 3, 4.* By (P), z has a pair, so all points outside Q are heavy, with m >= u. Then za and z'b are exact, and for joined z, y outside Q the edges zy and xa contradict (F1).
*u >= 6.* Let e be in Q other than a, b, w: e misses the triangle, or an edge in Q is disjoint from another. m(e) >= 4 or so; the edge ab has sum at least c+3, and an edge from e to a point outside Q has sum at least c+2, against (F1).
*u = 5.* (F1) gives m(z) = 1 for all z outside Q, and by (P) they have no pairs and zz(z) = 2 exactly. So from the place behind t on, each of them sees every second place, all the same ones. The places between are free, and (HJ) gives a contradiction, as two different points can be used. ∎

**Lemma W.** Either only one light point has pairs, or there is z such that all pairs of light points are at z and z+1.
*Proof.* If a light w has two far pairs, no other light point has a pair: it would be next to both, and w would see four places in a row. Otherwise any two pairs of light points are at distance at most one, and three places in a row with a pair again give a point that sees four in a row. ∎

## 7. Heavy points, u >= 4 [`Tops.lean`, `Top3.lean`]

**Lemma T1.** Any two heavy points are joined.
*Proof.* Let s, t be heavy and not joined, m(s) >= m(t).
*m(s) >= u.* For every neighbour z of s there is an edge tg with g ≠ z and sum at least c+2. By (F1) all edges sz are exact, m(s) = u, m(z) = 1. The edges at s and t give a hub o. s has a pair other than o, o+1, so S_r = S_{r+1} = M(s) by Lemma H; all points of M(s) have this pair, so M(x) = M(s) for all of them, and this is the extreme case.
*m(s) = m(t) = u-1.* Every pair r of s is far from some pair of t (t has at least u-1 >= 3 pairs). They are stuck, so S_r = S_{r+1} = M(s) with one more point w, joined to s. w is light (Lemma T2, first part). s has two far pairs; by Lemma L w is the same for all pairs of s, and by Lemma W no other light point has a pair. A light neighbour z ≠ w of s does not see any of the u-1 pairs of s, so zz(z) >= u-1, and by (P) z has a pair. Contradiction. ∎

**Lemma T2.** Let p, q, v be three heavy points. Then u >= 6, and no other point is heavy or has a pair.
*Proof.* pq has sum at least c+3, so by (F1) every edge disjoint from it has sum at most c+1: m(v) = u-1, and all neighbours of v other than p, q have m = 1. If v were not joined to p, then M(p) would be contained in M(v), so be equal to it, and q could not have enough non-neighbours. So M(p) = E+p, M(q) = E+q, M(v) = E+v with |E| = u-2. A point of E misses p, q, v, and it is not heavy (else it would be joined to v). So 4 <= u-2.
Let z be another point with a pair s. p has a pair t far from s. They are stuck, and it follows that all of E but at most one point has the pair t: two light points with far pairs, against Lemma L. ∎

## 8. u >= 4 [`Four.lean`]

Let T be the set of the heavy points.
*|T| >= 3.* By Lemma T2 |T| = 3, and nobody outside T has a pair. The Corollary with R = T.
*|T| <= 2.* By Lemma W, the Corollary with R = T, or R = T and one light point w.
The conditions of the Corollary hold but for u = 4 and u = 5 with |T| = 2, T = {p, q}.
There a light point x of S_j may have no partner outside R. Then S_j is M(x) with p and q, u points. A second point y of M(x) is light and joined to p and q (or misses one of them, for u = 5), so xp and yq are exact and m(p) = u-1 with m(x) + m(p) <= u+1. For u = 5 this is false. For u = 4 take p as the partner of x. The path has one point more, and (NB) gives the claim.

## 9. u = 3 [`Case3.lean`]

By (F1), as in Lemma T1, m(x) <= 2 for all x: so the missing edges of H are disjoint.
*At least two missing edges xx', yy'.* The four edges of the round x y x' y' are exact, all at one place o, which is a hub. By Lemma H all pairs are at o and o+1. The Corollary with R empty.
*One missing edge xx'.* By Lemma W: the Corollary with R = {x, x'}, or with R = {x, x', w}, if every S_t has a point outside R. If some S_t = R, then t is free, all others have no pairs and by (P) no zz, so from t on they see every second place, all the same ones, and (HJ) is contradicted as in Lemma L, u = 5.
*H complete.* The Corollary with R empty or R = {w}.

## 10. u = 2 [`Case2.lean`]

If x and y are not joined, then as in Lemma T1 (first case) we get the extreme case. So H is complete, m(x) = 1 for all x, and by (P) everybody has at least zz(x)+1 pairs.
Call a place i *large* if |S_i| >= 4 or |S_{i+1}| >= 4.
(i) If i is large then |S_i ∩ S_{i+1}| <= 2. Suppose three points have the pair i. If |S_i|, |S_{i+1}| >= 4, then by "stuck" no point has a pair far from i, so all pairs are at i-1, i, i+1: the Main Lemma with R empty, on the other places. If only one of them has 4 points, then all points outside the smaller one have their pair next to i, and this place is of the first kind.
(ii) There is a set W of at most six points that contains S_i ∩ S_{i+1} for all large i. By "stuck", for a large i and a large j far from it, a point with pair j and a point with pair i are the same, or are in S_i or S_{i+1} if this has at most three points. So i-1, i, i+1 are all that matters, two points each, or three and two.
Let P and Z be the numbers of the pairs and of the zz of the points outside W. Then P >= Z + |H - W| >= Z + k-5. At every place t,

    |S_t| + |S_{t+1}| + 7 (pairs at t outside W)  <=  k+3 + 7 (zz at t outside W):

if t is large there are no such pairs, and |S_t|+|S_{t+1}| <= |H|+2 = k+3. If not, both have at most 3 points, and pairs minus zz is at most 6 - (k-5).
The sum over all places: 2(k+1)k + 7(k-5) <= (2k-1)(k+3), because every d(x) >= k. So k <= 8. Contradiction. ∎

## 11. A cycle of 16 points, k = 11 [`Quiet.lean`, `F1x.lean`]

In sections 4 to 10 c >= 17 is used. For k >= 11 only (k, u) = (11, 7) has c <= 16. Here |H| = 17.
(F1) needs a few more kinds of paths [`F1x.lean`]. For the rest: H itself has no square cycle (17 > 16), so by induction H has a point p with m(p) = 6 = u-1. There are no two more heavy points, because of the bound for triangles from part A.
**Lemma Q.** Let u >= 5, m(p) = u-1, and at most one other point heavy. Then no light point has a pair.
*Proof.* Let z be light with a pair s, and t a pair of p far from s. Stuck: both sets are determined up to one point w, as in Lemma L. Either a non-neighbour of p, which is light by Lemma T1, has the pair t, against Lemma L; or S_s = S_{s+1} = M(z) with p and w, and then a light non-neighbour of z has the pair s and is stuck with p with a second partner. ∎
So the Main Lemma applies with R = T, |T| <= 2, on the whole round.

## 12. Small cases

Let G be a counterexample on n = 3k points with as many edges as possible, and x, y two points that are not joined. With the edge xy there is a square cycle on more than 2k points, so by part A one on all points. So G has a round order of all its points in which any two at distance one or two are joined, except one pair. [`Reduce.lean`]

There are two types: the missing pair is at distance two (b) or one (a). Look at the pairs of points that touch 5 (b) or 6 (a) places round the missing pair.
- *Clauses:* sets of pairs that cannot all be edges, because together with the round they close a square cycle on more than 2k points. (For type a also: a round of all points with one missing pair at distance two, since type b is settled first.)
- *Rows:* a point has at most k-1 others that it is not joined to.

Clauses and rows contradict each other. The proof is a tree of cases (is this pair an edge or not?), and at each leaf a combination of clauses and rows with whole weights that cannot hold. A program finds the trees [`programs/README.md`]; Lean checks each clause with its cycle, and each leaf. [`Check.lean`, `Walk.lean`, `Case.lean`, `Sizes.lean`; the data are `S06a` to `S27b`]

For k = 10 the clauses use cycles on more than 16 points instead of more than 20. Then there are many more short clauses, and the trees stay small. This leaves the graphs whose longest square cycle has 17 to 20 points, and those are done in part B. [`Thresh.lean`, `Thirty.lean`; `S30a`, `S30b`]
