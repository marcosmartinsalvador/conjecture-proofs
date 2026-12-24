# Frankl's conjecture when (d+1) ln(d+2) is at most a small constant times ln ln N

The whole theorem is checked in Lean; this is the proof for a reader. The Lean file for each step is named with it.

**Theorem.** There is an absolute constant K such that every union-closed family F of VC dimension at most d with N >= exp(exp(K (d+1) ln(d+2))) members has an
element in more than half of its members. (K = 3,565,204 comes out of the Lean proof; no attempt was made to make it small.)

The [companion page](../union_closed_bounded_vc/) has the same conclusion for each fixed d, with a threshold that is a tower of three exponentials in d^2. The end of the proof there is kept;
the loss is now estimated by counting, not by building a shattered set.

**Notation.** Logarithms are natural, e(p) = -p ln p, h(p) = e(p) + e(1-p), q = d+1. *No large matching:* there are no q+1 elements s_0..s_q with members A_0..A_q such that A_j
contains s_j and no other s_k. (Otherwise the unions of the A_j cut out all nonempty subsets of s_0..s_d, and A_{d+1} cuts out the empty one, d+1 shattered elements.)
Subfamilies inherit this. Take elements 1..n in any order and a random member X, uniform on a nonempty subfamily. u_i(X) = P(i in X | X on 1..i-1), a_i = E h(u_i(X)),
w_i = u_i if u_i <= 1/2 and 0 otherwise, c_i = E sqrt(w_i).

## A. The loss splits in two (`Ineq.lean`, `Square.lean`)

The loss at one element is r(u,v), defined by h((1-u)(1-v)) = (1-u) h(v) + (1-v) h(u) - r(u,v). Always r <= (1-u) e(v) and r <= (1-v) e(u), because s -> e(1-s(1-v)) is
concave and 0 at 0. So if u >= 1/2 or v >= 1/2, then r <= 2 h(u) h(v), as 1-u <= 2 h(u) for u >= 1/2. If both are at most 1/2, r <= 4 sqrt(uv). So for two independent
laws the total loss is at most sum_i [4 c_i c'_i + 2 a_i a'_i], and by Cauchy and Schwarz it is enough to bound sum a_i^2 and sum c_i^2.

**sum a_i^2 <= 34 q ln(q+1).** For a set S of m elements sum_{i in S} a_i <= H(X on S) <= q ln(m+1), by Sauer and Shelah; so the m-th largest a_i is at most (q/m) ln(m+1),
and a_i <= ln 2. Add up the squares.

## B. sum c_i^2 <= 16800 q ln(q+1)

Fix theta in (0,1]. Let t_i be the theta-quantile of w_i: P(w_i >= t_i) >= theta and P(w_i > t_i) <= theta. So 0 <= t_i <= 1/2. Let m = sum t_i over the elements with t_i > 0, and
A_i = {t_i <= u_i(X) <= 1/2}, an event that is known from X on 1..i-1, with P(A_i) >= theta.

**B1. Hits of blocks** (`Pattern.lean`). Put the elements in B blocks in any way; a member *hits* a block if it meets it. The hit patterns have no matching of size q+1 either (take from each A_j an
element of its block), so there are at most (B+1)^q of them.

**B2. Entropy of the pattern** (`Interval.lean`). Let I_1 < I_2 < ... be consecutive intervals of elements with sum over I of t_i <= lam <= 1/2, each cut into blocks b in any way. Then the hit pattern has
entropy at least (1/2) ln(1/lam) sum_i t_i P(A_i, X misses b(i)).
*Proof.* Chain rule over the intervals. Fix X before I; everything below is given that. Z = the pattern in I, z* its likeliest value, delta = P(Z is not z*). Put y = sum_{i in I} t_i P(A_i, X misses b(i)).
Let E be the union of the blocks that z* misses. For i in E split by whether X meets E before i. If not, t_i P(A_i, X does not meet E before i) <= P(i is the first element of X in E), and these add up to
at most P(X meets E) <= delta. If it does, the terms add up to at most delta sum_{i in E} t_i. For i in a block that z* hits, P(X misses b(i)) <= delta. So y <= (1 + lam) delta <= 2 delta, and
y <= lam. If delta <= 1/2, then H(Z) >= e(delta), and as delta >= y/2 this is at least (y/2) ln(1/lam); if delta > 1/2, then no value of Z has chance above 1/2,
so H(Z) >= ln 2 >= lam ln(1/lam) >= y ln(1/lam). []

**B3. Good blocks exist** (`Blocks.lean`). Let A'_i = A_i with i not in X; as u_i <= 1/2 on A_i, P(A'_i) >= theta/2. Let X_0, ..., X_r be independent, r = 2q. For any r+1 members, at most q of them contain an
element that none of the others contains (else a matching of size q+1). So by symmetry, given that all are in A'_i, X_0 lies inside X_1 u ... u X_r with chance at least 1 - q/(r+1) >= 1/2.
Now choose J random r-tuples of members one after the other, and let the block b(i) of i be the first tuple with all its members in A'_i. The elements of that block avoid all r members of
the tuple, so an X_0 inside their union misses b(i). A tuple works for i with chance at least (theta/2)^(2q), so with J = ceil((2/theta)^(2q)) tuples at least half of the
weight sum t_i P(A'_i) is served. So some choice has sum t_i P(A_i, X misses b(i)) >= (theta/16) sum t_i.

**B4. Two bounds on the sizes** (`Sizes.lean`).
*Every element its own block:* P(u_i >= t_i, u_i <= 1/2) >= theta, so directly a_i >= theta e(t_i), and for every set S of elements
theta sum_{i in S} t_i ln(1/t_i) <= H(X on S) <= q ln(|S|+1). (B2 is not needed here.)
*Small t_i:* if t_i <= lam/2 for all i in S, cut S into at most 2m/lam + 1 intervals of weight at most lam, with J+1 blocks each. B1, B2 and B3 give
(theta/32) ln(1/lam) sum_{i in S} t_i <= q ln(number of blocks + 1).

**B5. For one theta: m <= 140 (q/theta)(ln(q+1) + ln(2/theta))** (`Total.lean`). Put Q = q/theta, kappa = ln 2 + ln(2m+1) + 2q ln(2/theta), lam = e^-kappa. The elements with t_i <= lam/2 have
sum at most 64 Q by the second bound, because the number of blocks has logarithm at most about 2 kappa. The others are put in groups 2^j ln 2 <= ln(1/t_i) < 2^(j+1) ln 2, j = 0, 1, ..., R-1 with
R <= log2(kappa/ln 2 + 1) + 1. A group with sum m_j has at most m 2^(2^(j+1)) elements, so by the first bound 2^j ln 2 m_j <= Q (2^(j+1) ln 2 + ln(m+1)), so m_j <= 2Q + Q ln(m+1)/(2^j ln 2). Add up:
m <= 64 Q + Q (2R + 2 ln(m+1)/ln 2). Here R is only of size ln q + ln ln(2/theta) + ln ln m, and solving for m gives the claim.

**B6. All theta together** (`Hits.lean`). Let t_i(k) be the quantile for theta = 2^-(k+1), k = 0, 1, 2, ... For a member with t_i(k) < w_i <= t_i(k+1) the root of w_i is at most sqrt(t_i(k+1)), and the chance of
w_i > t_i(k) is at most 2^-(k+1). So c_i <= sum_k 2^-k sqrt(t_i(k)). By Cauchy and Schwarz with weights (3/4)^k, c_i^2 <= 4 sum_k 3^-k t_i(k). Sum over i with B5:
sum c_i^2 <= 4 sum_k 3^-k 280 q ln(q+1) 2^k (k+3) <= 1120 * 15 q ln(q+1). []

## C. The end (`End.lean`, `Reduce.lean`)

As in section 3 of [the proof on the companion page](../union_closed_bounded_vc/PROOF.md). For independent X and Y with any two uniform laws on subfamilies, H(X u Y) >= sum_i [P(i not in Y) a_i + P(i not in X) a'_i] - C with
C = O(q ln(q+1)). If every share were at most 1/2, phi(x) = sum_i (a_i/L)[i not in x], L = ln N, would have mean at least 1/2 on F. But the union of two uniform members has entropy at least L - C and
phi of mean at most 1/4 + C/L, so {phi <= 3/8} is a part of F of share at least exp(-4(C+1)). On the rest of F the mean of phi is at most 1/2 + O(C)/L, so the mean on all of F is below 1/2 once
L > 32 C + 8 C exp(4(C+1)) + 5. That holds for L >= exp(53 C).

## What the constant means, and what stops the method

The threshold exp(exp(O(d ln d))) has two sources: C = O(d ln d) in part B, which cannot be below order d (a product of d chains loses that much), and the step
from C to exp(C) in part C, where a rare part of F has to carry the contradiction.

The steps are tested on small families in `code/verify.py`. There the sums are below 1.4 q ln(q+1), so the constants 34 and 16800 are far from the truth.
