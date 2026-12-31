# The argument in words

**Theorem.** For every ε > 0 there are finite orders P, Q, both of dimension as large as wanted, with dim(P x Q) ≤ (1 + ε) min(dim P, dim Q). In numbers: dim(P x Q) ≤ D + O(√D log D) with D = min(dim P, dim Q).

The Lean files follow these steps; their names are in brackets. `Explicit.lean` has the inequalities of step 6.

Fix t and k. `P` = the 1- and 2-element subsets of V, `Q` = the 1- and k-element subsets of [t], both ordered by inclusion.

1. *Product lemma* (`Basic.lean`). Let L_1..L_t be linear extensions of P such that every pair p not<= p' is reversed in at least k of them. Then dim(P x Q) <= t.
   M_i puts first the pairs (p,q) with i not in q, then those with i in q; inside each part it follows L_i. If q is not inside q', some i in q \ q'
   reverses. If q is inside q', at most k-1 coordinates lie in q' \ q, so one of the k reversals of (p,p') happens inside one part.
2. *P has such extensions* (`PairsP.lean`). V = 0-1 words of length l. Take l subsets A_1..A_l of [t] such that every two of them show each of the four patterns
   (in both, only first, only second, in neither) at least k times. L_i compares words at the first place j where they differ, upside down if i is in A_j.
   For x different from y and z, the first differences j (with y) and j' (with z) ask for one fixed pattern of i in A_j, A_j'; so x is above both at least k times.
3. *Many such sets* (`Code.lean`). t = 2h + 2k: h-subsets of a 2h-set, any two with at least k elements in one and not the other, plus k points in all sets and k in none.
   A largest family has l >= C(2h,h) / (2h+1)^(2k).
4. *dim P is large* (`PairsP.lean`). If d linear extensions realise P then |V| <= 2^(2^d). Order V; for x < y let D(y,x) = the extensions with y above x, and
   F(y) = {D(y,x) : x < y}. For y < z the set D(z,y) is in F(z) and not in F(y). So F is injective. Hence l <= 2^d.
5. *dim Q is large* (`LowerQ.lean`; Dushnik 1950, short proof). If d <= t - j and j - 1 + d/j <= k, then d extensions do not realise Q: j points are never on top;
   among them some a is the highest of the j at most d/j times; the other j - 1 points and, for those times, one point above a, form a set S that a never tops.
6. *Numbers* (`Explicit.lean`). s = 2u+2, t = s^2, k = 2s-2, j = s, 2h = 4u^2. Then dim(P x Q) <= t, dim Q >= t - s + 1, dim P >= 4u^2 - (8u+5) log2(4u^2+1).

## What the method cannot do

Step 1 always gives dim P <= t - k + 1 and dim Q <= about t - t/k, so it never reaches dim(P x Q) = max exactly; it leaves at least about 2 sqrt(t) between them.
Nothing here says anything about P x P for one P, about Bergman's questions with least or greatest elements, or about the small open cells of Dong and Wang.
