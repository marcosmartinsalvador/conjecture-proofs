# Every graph of maximum degree d has a straight-line drawing with all angles at least c log d / d²

**Theorem 1.** There is a constant c > 0 such that every finite graph with maximum degree at most d can be drawn in the plane with straight
edges, with no three vertices on a line, so that any two edges at a common vertex make an angle of at least c log d / d².

Formann, Hagerup, Haralambides, Kaufmann, Leighton, Symvonis, Welzl and Woeginger (1990, 1993) proved the bound c/d², and showed that some
graphs of maximum degree d allow no more than C log d / d². So Theorem 1 is best possible, up to the constant.

The whole of Theorem 1 is checked in Lean (`Statement.lean`, `Proof.lean`); the numbers below are those of the Lean proof.

**Theorem 2 (what is really proved).** Let m ≥ 1000. Let 𝒯 be a set of triples of different points of a finite set V, such that every a lies in at most D = 3m^60
ordered triples (a,b,c), and every pair a, b has at most E = 2m^30 third points. Then the points of V can be placed in the plane so that all three angles
of the triangle of every triple are at least θ = log m / (835584 m^60).

*Theorem 2 gives Theorem 1.* Take the triples of vertices that form a path with two edges. If d ≤ m^30, every vertex is in at most 3d² ordered triples
and every pair in at most 2d. Take the least n with d ≤ n^30 and m = 1000n; then m^60 ≤ 2000^60 d² and log m ≥ (log d)/30. At the end move the points a
little, so that they are different and no three are on a line; the angles change as little as we like.

## 1. A coarse place and a fine place

Put N = m^59, δ = m^−15, γ = m^−6, Q = m^3. Note that D/N = 3m.

Each point v gets a **coarse** place (i, k), with 0 ≤ i, k < N, and a **fine** place s, with 0 ≤ s < Q. It will stand at (t, t² + h), where

    t = (i + s/Q)/N    and    h = δk/N .

So all points lie in a thin strip above a parabola. We write t⁰ = i/N for the coarse value of t. For three points put

    G(a,b;c) = slope(c,a) − slope(c,b) = (t_a − t_b) + (h_a − h_c)/(t_a − t_c) − (h_b − h_c)/(t_b − t_c).

The formula used throughout is: twice the area of the triangle a, b, c is |t_a − t_c|·|t_b − t_c|·|G(a,b;c)|. Suppose that c is **far** from a and b, that is,
|t_a − t_c| and |t_b − t_c| are at least a fixed fraction of γ. Then, because δ/γ² = m^−3 is small:

* **(F1)** with c, h_a and h_b fixed, moving a by Δt changes G by between |Δt|/2 and 3|Δt|/2;
* **(F2)** |t_a − t_b| ≤ 2|G| + O(δ/γ): if G is tiny, a and b are **close** to each other;
* **(F3)** if |G| ≤ |h_a − h_b|, moving c from t_c to t_c' changes G by at least |t_c − t_c'|·|h_a − h_b|/2; and if a and b are close, it changes G by at most
  O(δ/γ²)·|t_c − t_c'|;
* **(F4)** if |G(a,b;c)| ≥ 16θ, all three angles of the triangle are at least θ. (The sine of the angle at a is twice the area divided by |ab|·|ac|, and so on; all the
  slopes are bounded, so each length is at most 3 times the horizontal distance plus δ.)

So if a triple has a far point c, all *three* of its angles are safe as soon as |G(a,b;c)| ≥ 16θ, and by (F3) this is, up to a tiny error, a condition on the fine places of
**two** points only, a and b. This is the key to the proof.

## 2. The coarse places (local lemma)

Call (a,b|c) **active** if {a,b,c} ∈ 𝒯, c is at horizontal distance at least γ/2 from a and from b, and |G(a,b;c)| ≤ 4/N, everything at the coarse places. The fine places
change G by at most 3/N, so a triple with a far point c that is not active is safe whatever the fine places are.

Choose the coarse places at random, uniformly and independently. We want to avoid five patterns. Write S = O(m^16) for the bound 1 + (34/δ)(1 + log N) that comes from averaging
1/(δ|k − k'|) over k'.

| | Pattern | Probability | Events at one point |
|---|---|---|---|
| A1 | a triple with all three points within γ and area O(T²/N + δ/N), where T < γ is the largest horizontal distance | O(γ³/(δN)) | 3D |
| A2 | (a,b\|c) and (a,b\|c') active, c ≠ c' | 17S/N² | 4DE |
| A3 | (a,b\|c) and (a,b'\|c) active, b ≠ b' | (17/N)² | 4DE |
| A4 | (p,q\|x), (q,r\|y), (p,r\|z) active, with x, y, z different | (17/N)(17S/N²) | 6D²E |
| A5 | (v,w_i\|c_i) active for i = 1, …, t, with t = 1632m and different w_i | (17/N)^t | C(D,t) + 2D·C(D,t−1) |

*Probabilities.* By (F1), if a, c and the height of b are given, at most 17 of the N values of i_b make (a,b|c) active. By (F3), if a, b and the height of c are given, at most the share
17/(δ|k_a − k_b|) of the values of i_c do (or all of them, if k_a = k_b). In A2 choose c' last, then c, then b, averaging over k_b. In A4 choose z last, then p, then r. In A3 and A5 choose the points b' or w_i one after
the other. In A1, if a and c are the outer points, at horizontal distance T, the height of the middle point b has to fall into a window of length O(T/N + δ/(NT)).

*The sum.* The local lemma of section 4 needs that, at every point, the sum of (probability)·2^(number of points in the event) is at most 1. With D = 3m^60, E = 2m^30 and N = m^59 the
five sums are at most 14904/m², 13323648/m^12, 110976/m^28, 4077036288/m^11 and, for A5,

    2(2t + 1)·(816m)^t / t! · 4^−t ≤ 2(2t + 1)·e^(816m)·4^(−1632m) ≤ 1/2 .

So there are coarse places without any of the five patterns.

**The graph F.** Join a and b when (a,b|c) is active for some c. By A2 there is only one such c for each edge ab. **F has no triangle**: if pq, qr and pr are edges with far points x, y and z, then
x, y, z are different by A3, and no far point is one of p, q, r, because the ends of an edge are close to each other; so this is pattern A4. In the same way **F has maximum degree at most t = 1632m**, by A5.

## 3. The fine places (colouring a graph without triangles)

For an edge ab of F, with its far point c, say that the fine places of a and b are **in conflict** if |G(a,b;c)| < κ, where a and b stand at their fine places and c at its coarse one, and
κ = 16θ + 64m^−62. The last term is the error in (F3) for the move of c from its coarse to its fine place. By (F1) a fine place of a is in conflict with at most 4κNQ + 1 fine places of b,
which is a share of at most

    β = 4κN + 1/Q ,    with    tβ = (log m)/8 + 419424/m² .

**Lemma 3.** Let F be a finite graph without triangles, of maximum degree at most Δ. Let C be a finite set of colours, and for every edge ab let there be a symmetric relation of conflict between the colours of
a and those of b, such that each colour at a is in conflict with at most β|C| colours at b. If 8Δβ² e^(4Δβ) ≤ 1, there is a colouring of the vertices without conflict.

*Proof.* For a set S of vertices let W(S) be the number of maps f : V → C without conflict inside S. We show W(S + v) ≥ ℓ·W(S) for v ∉ S, where ℓ = e^(−2Δβ)/2, by induction on |S|.

Take f at random among the W(S) maps; f(v) is free. For a neighbour u ∈ S of v let A_u be the set of colours that u could take while the rest of S stays as in f. By induction, the probability that
|A_u| ≤ 2β|C| is at most 2β·W(S − u)/W(S) ≤ 2β/ℓ. Such a u is called bad. Now fix f outside the neighbours of v. No two neighbours of v are adjacent, so their colours are independent, and u is uniform on A_u.
A good neighbour u is in conflict with a colour p at v with probability r_u(p) ≤ β/(2β) = 1/2, and the average of r_u(p) over p is at most β. The probability that no good neighbour is in conflict with p is
Π(1 − r_u(p)) ≥ e^(−2Σ r_u(p)), and by convexity the average of this over p is at least e^(−2Δβ) = 2ℓ. A bad neighbour is in conflict with the colour of v with probability β, whatever its own colour is. So the bad ones cost at most
Δ·(2β/ℓ)·β = 2Δβ²/ℓ ≤ ℓ. Hence W(S + v)/W(S) ≥ 2ℓ − ℓ = ℓ. ∎

This is a counting version of the well-known proofs that a graph without triangles needs only O(Δ/log Δ) colours (Johansson; Molloy; Bernshteyn; Martinsson). Here Δ = t = 1632m, and

    8tβ² e^(4tβ) = (8/t)·(tβ)²·e^(4tβ) ≤ (8/(1632m))·e^((log m)/4)·e^((log m)/2 + 2) ≤ 72/1632 ≤ 1 .

So there are fine places without conflict.

**End of the proof.** Take a triple {a,b,c}. If all its points are within γ at the coarse places, it is safe because pattern A1 does not occur: its area is so large that moving each point by less than 1/N cannot make an
angle smaller than θ. Otherwise two of its points are at distance at least γ, and one of these two, say c, is at distance at least γ/2 from both others. If |G(a,b;c)| < 16θ at the fine places, then a and b are close by (F2), so
|G| < κ with c moved back to its coarse place, and |G| ≤ 4/N at the coarse places. So (a,b|c) is active, ab is an edge of F, and the fine places of a and b are in conflict. This is impossible. So |G(a,b;c)| ≥ 16θ, and
all three angles are at least θ by (F4). ∎

## 4. The local lemma in counting form

**Lemma 4.** Every v ∈ V gets a value in a finite set Ω. Event i depends only on the values at a nonempty set S_i of points and has probability at most P_i. If Σ P_i·2^|S_i| ≤ 1 for every v, summed over the events with v ∈ S_i,
then some choice of values avoids all events.

*Proof.* Let W(S) be the number of maps V → Ω that avoid every event with S_i ⊆ S. We show W(S + v) ≥ W(S)/2 for v ∉ S, by induction. The maps that are lost make some event i happen with v ∈ S_i ⊆ S + v, and avoid all the events inside
(S + v) ∖ S_i. These two conditions are about different points, so there are at most P_i·W((S + v) ∖ S_i) ≤ P_i·2^(|S_i| − 1)·W(S) such maps. The sum over i is at most W(S)/2. ∎

## 5. Why the log is not lost, and why it cannot be improved

Drawing all points on one circle gives an angle of about 1/d² and nothing better, because there the angle at a point does not depend on where that point is: any two points with a common neighbour need different places. In the strip, the angle at
c depends a little on c. This makes two active triples that share a pair, or that close up to a triangle, so rare that they can all be avoided, and what is left is a colouring problem on a graph without triangles, where a factor log d can be gained.

The upper bound C log d / d² is from the paper of 1990 and is not part of the Lean proof. A short reason: in a random graph with about d² vertices and degrees about d, the neighbours of each vertex would have to lie in different sectors of angle α/2.
For a fixed placement this has probability at most e^(−c d² α) for each vertex, so e^(−c n d² α) for all n vertices; there are only e^(O(n log n)) essentially different placements; so α = O(log n / d²) = O(log d / d²).
