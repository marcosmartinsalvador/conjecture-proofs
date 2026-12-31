# A blind robot needs only n^{o(1)} times the best route (wall problem)

The whole theorem is in Lean, see [the page](README.md). This is the same proof for readers. The names in brackets are the Lean files.

## The theorem

The robot starts at (0,0) and must reach the line x = n. The scene is a finite set of axis-parallel rectangles with
disjoint interiors and sides at least 1; the robot may walk along them, not through them, and notices one only by bumping into it.
The scene is fixed before the robot throws its coins. Say that a ratio r is *reachable* for n if one randomized robot reaches the
line with probability 1 in every scene, with E[length] <= r times the length of every free path from (0,0) to the line.

**Theorem.** (1) For every c > 0 there is C such that C n^c is reachable for every n >= 1. (2) There is C such that
exp(C sqrt(log n loglog n)) is reachable for every n >= 3.

So there is no lower bound n^c for any c > 0. The best bound known before was O(n^{4/9} log n). Whether a power of log n can be
reached stays open.

The idea: treat strips of ground as slot machines, some of which keep failing. Exponential weights find the strip in which the best route
runs; inside a strip do the same with thinner strips. Each step loses a factor like log n; a power of kappa is lost only once. With
kappa = exp(sqrt(log n loglog n)) only sqrt(log n/loglog n) steps are needed.

## 1. The route we compare with (Route)

Let a free path of length T from (0,0) to the line be given. Q(x) is the height of the path at the *last* time its abscissa is at
most x, and V(x) its length up to that time. Then |Q(b) - Q(a)| <= V(b) - V(a), |Q| <= T, and Q(left side of O) is
never strictly between the bottom and the top of an obstacle O: otherwise the path would have to enter O right after that time. Only Q
and a *charge* g with

    g(b) - g(a) >= |Q(b) - Q(a)|   and   g(b) - g(a) >= u (b - a)      (a <= b)

are used from now on; u > 0 is a small unit, and g(x) = V(x) + ux.

## 2. How the robot moves (Moves)

It walks to the right. When the left side of an obstacle stops it, it climbs up or down along that side, and it can do so to
the end of the side: nothing can be in the way, because it would overlap the obstacle it touches. It never walks left. All vertical cost
is climbing. *One go-around* inside a strip [lo,hi]: climb to an end of the side that lies in the strip, and go on to the right; if
there is none, give up. If Q stays in the strip there always is one, by section 1.

Since sides are at least 1, after a go-around the robot can walk 1 to the right without a stop.

## 3. What is proved by induction (Level)

**Good(H; B, alpha).** For all lo, hi with hi - lo <= H and every target abscissa e there is a strategy that starts at any free point z
of the strip with abscissa <= e, stays in the strip, never passes e, climbs at most B in all (always), and ends either at abscissa e or by giving
up, and for every (Q, g) as above with Q in [lo,hi] between z and e,

    P(it gives up) <= alpha (g(e) - g(z)) / H + 1/16.

**Start.** Good(u; 2u, 1): if e is 1 or more away, give up at once, since the charge is then at least u; otherwise one go-around is enough.

**Step.** Let N = 2^K be at least all distances, kappa >= 1, m = 4 kappa + 1, Lam = 4m ln(128 m^2), R = ceil(16(4 Lam + 2)).
If Good(H; B, alpha) then Good(kappa H; R(3 kappa H + B), kappa m + (alpha+1)(K+1)).

## 4. The strategy of the step (Level)

Let h = H/4. A strip of height at most kappa H gets m overlapping *cells* of height at most H, cell i = [lo+(i-2)h, lo+(i+2)h] cut to the
strip, i = 0, ..., m-1. The robot keeps weights p_i > 0 with sum 1, first all equal.

- *Round with target e:* draw cell i from p. Walk right; at the first stop climb along obstacles until in cell i, then run the strategy of cell i with
  target e. The round is *bad* if that gives up. Its climbs cost at most 3 kappa H + B.
- *After a bad round with cell i:* multiply p_i by exp(-1/(4m p_i)), add 1/(64 m^2) to every weight, divide by the sum.
- *Traverse(k, e)*, for e at most 2^k away: one round with target e. If it is bad and k >= 1, do Traverse(k-1, e - 2^{k-1}) and then
  Traverse(k-1, e). If it is bad and k = 0, one go-around in the big strip.
- The strategy is Traverse(K, e), but it gives up when R rounds have been used.

## 5. Why it works (Weights, Expect)

Let tent_i(t) = max(0, 1 - |t - i|), and for a height y

    psi(y, p) = sum_i tent_i((y - lo)/h) * 4m ln(1/p_i).

The tents add up to 1 for y in the strip, so 0 <= psi <= Lam (weights stay at least 1/(128 m^2)). Moving y by d changes psi by at most
2m Lam |d|/h. So a moving Q costs only a multiple of its charge; no cutting line is ever crossed.

*Weights.* Let X_i be the chance that a round with cell i is bad. The update gives, for every j,
4m ln(1/p'_j) - 4m ln(1/p_j) + 1 <= [j=i]/p_i + 1/(8m p_i) + 1/16. Multiply by p_i X_i and add over i:

    sum_i p_i X_i (psi(y,p') - psi(y,p) + 1) <= max{X_j : tent_j(y) > 0} + 3/16.                     (*)

*A cell near Q.* If tent_j(Q(z)) > 0 then Q is at least h away from the ends of cell j (inside the strip). Either Q stays in the cell
until e, and then X_j <= alpha' (g(e)-g(z))/H + 1/16; or it leaves it, and then g(e)-g(z) >= h. So
X_j <= (alpha+1)(g(e)-g(z))/h + 1/16.                                                                (**)

**Claim.** Let val = (rounds used) + 4 psi(Q(robot), p), and val = R if the robot has given up. For Traverse(k, e) from z,

    E[val at the end] <= val at the start + (c1 + (k+1) c2)(g(e) - g(z)) + 2,

with c1 = 8m Lam/h (movement of Q, section above) and c2 = 4(alpha+1)/h.

Proof by induction on k. If the first round is good (chance 1 - x), val grows by 1 and by movement. If it is bad (chance x), then two
traverses, or one go-around, follow, and they add at most 2 + 2 (k >= 1) or 2 (k = 0) and the charge of the window, once, for level k-1.
By (*) and (**) the first round adds on average at most 1 + 4(a + 3/16) - 4x, with a the right side of (**), so 1 + 3/4 + 1/4 - 4x
= 2 - 4x plus c2 (g(e)-g(z)). The additions after a bad round are at most 4x. Together 2. QED

*End of the step.* At the start psi <= Lam and no round is used. If the robot gives up, val = R. So
R P(gives up) <= 4 Lam + 2 + (c1 + (K+1) c2)(g(e)-g(z)); divide by R >= 16(4 Lam + 2).

## 6. Putting it together (Main, Loop)

After L steps from u: Good(kappa^L u; bb kappa^L u, aa) with
aa_0 = 1, aa_{l+1} = kappa(4 kappa+1) + (aa_l + 1)(K+1);   bb_0 = 2, bb_{l+1} = R(3 + bb_l/kappa).

*Stage i = 0, 1, 2, ...:* the strip is [-w,w] with w = 2^i n, the unit is u = 2w/kappa^L, the target is n. If the stage gives up, the next one starts where
the robot is. Let T be the length of the path we compare with, and 16 aa n <= kappa^L. When w >= 8 aa T, the path stays in the strip and the stage gives up with probability at most
aa(T + un)/(2w) + 1/16 <= 1/4. Costs of stages double, so the sum over all stages is on average at most 3 times that of the first
stage with w >= 8 aa T. Hence E[length] <= 97 aa bb T, and the line is reached with probability 1.

## 7. The numbers (Choice, Explicit)

aa_l <= 6 kappa^2 (2(K+1))^l, and bb_l is at most a power of kappa log kappa, since R is about kappa log kappa and is divided by kappa again in
each step up to a factor log kappa. For fixed L the product is n^{O(1/L)}, which is (1). With l = log n, m = loglog n, t = sqrt(l m), L = ceil(l/t) + 2 and
kappa = ceil(exp(22 t)) one gets 97 aa bb <= exp(149 t) for n >= 16, which is (2).

## Remarks

- Nothing in the proof needs both sides of an obstacle to be at least 1, only the horizontal one.
- The robot never walks left. Section 4 of the SODA 1996 paper turns such a strategy for the wall into one for reaching a point, with a room algorithm of
  ratio O(log n) added. (Theirs, not checked again and not in Lean.)
