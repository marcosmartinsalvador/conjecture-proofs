# Written proof

The same proof as in the Lean files, in words. [`code/verify.py`](code/verify.py) tests each step on small families.

**Theorem.** Let F be a finite union-closed family with N ≥ 2 members and VC dimension d. Some element lies in at least

> (1/2 − 5 (d / ln N) (1 + ln(ln N / d))) N

of the members.

Since N ≥ 2 we have d ≥ 1, and 2^d ≤ N because a shattered set of size d has 2^d different traces.

**Notation.** Logarithms are natural and L = ln N. Put e(t) = −t ln t and h(t) = e(t) + e(1−t), with e(0) = 0. The elements are 1, …, n in any order. A and B are independent random members, each uniform on F.
Let u_i(A) be the probability that i lies in a random member, given that this member agrees with A on 1, …, i−1. Let a_i be the average of h(u_i(A)). The a_i are the conditional entropies of the uniform member, revealed one element at a time, so their sum is L.
Let m be the share of the members that contain the most frequent element.

## 1. The entropy of a union

A ∪ B is again a member, so its entropy H(A ∪ B) is at most L. Reveal A ∪ B one element at a time. Knowing A and B on 1, …, i−1 is more than knowing their union there, and i is missing from A ∪ B with conditional probability (1−u_i(A))(1−u_i(B)). Hence (Gilmer 2022)

L ≥ H(A ∪ B) ≥ Σ_i E h((1−u_i(A))(1−u_i(B))).

## 2. An exact expansion

From e(xy) = x e(y) + y e(x) one gets, for x = 1−u and y = 1−v,

h(xy) = x h(y) + y h(x) − r(u,v), where r(u,v) = (1−u) e(v) + (1−v) e(u) − e(u + v − uv).

Put R_i = E r(u_i(A), u_i(B)). The average of 1 − u_i is the share of members without i, which is at least 1 − m. So step 1 gives L ≥ 2(1−m) L − Σ R_i, that is

m ≥ 1/2 − (Σ_i R_i) / (2L).

It remains to show that the losses R_i add up to much less than L.

## 3. Three bounds on r

(a) r(u,v) ≤ (1−v) e(u). Indeed e is concave with e(1) = 0, so e(u + (1−u)v) ≥ (1−u) e(v).

(b) r(u,v) ≤ (1−u) e(v), by symmetry.

(c) r(u,v) ≤ (u+v) ln 2. Put w = (1−u)v and s = u + w. Then (1−u) e(v) ≤ e(w), and e(u) + e(w) − e(s) = s h(u/s) ≤ s ln 2 ≤ (u+v) ln 2.

## 4. The loss of one element

By (a), R_i ≤ a_i. A better bound holds when a_i is small. For 0 < K < 1,

r(u,v) ≤ h(u) h(v) / K + (K + ln 2 / ln(1/K)) (h(u) + h(v)).

If h(u) ≥ K, then r ≤ h(v) ≤ h(u) h(v) / K by (b); the case h(v) ≥ K is the same. Otherwise h(u) < K and h(v) < K, and since h(t) ≥ 2t(1−t) each of u and v is within K of 0 or of 1. If v ≥ 1−K, then r ≤ (1−v) e(u) ≤ K h(u) by (a), and similarly if u ≥ 1−K.
If u ≤ K and v ≤ K, use (c) together with u ≤ h(u) / ln(1/K) and v ≤ h(v) / ln(1/K).

Average over the independent A and B, and take K = √a_i:

R_i ≤ a_i²/K + 2 a_i (K + ln 2 / ln(1/K)) = a_i (3 √a_i + 4 ln 2 / ln(1/a_i)).

This is at most 4 a_i / ln(1/a_i) as soon as ln(1/a_i) ≥ 6.

## 5. Few elements carry much entropy

For s ≥ 1 let S be the set of elements with a_i ≥ e^(−s). As the a_i add up to L, S has at most M = L e^s elements, and M ≥ d. The entropies a_i with i in S add up to at most the entropy of A ∩ S, because each a_i is conditional on more. That entropy is at most the logarithm of the number of traces of F on S.
By the lemma of Sauer and Shelah there are at most Σ_{k ≤ d} C(|S|, k) ≤ (eM/d)^d traces. With l = 1 + ln(L/d) this gives

Σ_{i in S} a_i ≤ d ln(eM/d) = d (l + s).

## 6. Adding up

If d ≥ L/3, the bound claimed in the theorem is negative and there is nothing to prove. Let L > 3d, so l > 2.05. Write s_i = ln(1/a_i). By step 4, for every whole number K ≥ 0,

R_i / a_i ≤ [s_i < 6] + (2/3) ( Σ_{k=1..K} 2^(−k) [s_i < 6·2^k] + 2^(−K) ),

where a bracket is 1 if its condition holds and 0 otherwise. Multiply by a_i, sum over i, and use step 5 for each bracket. Take K with 2^(K−1) ≤ L/d < 2^K, so that K ≤ (3/2)(l−1) + 1 and 2^(−K) L ≤ d. Then

Σ R_i ≤ d (l + 6) + (2/3)(d l + 6 d K + d) ≤ d (7.67 l + 4.67) < 10 d l.

With step 2, m ≥ 1/2 − 5 d l / L. ∎
