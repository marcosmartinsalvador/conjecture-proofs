# Simple symmetric Venn diagrams exist for every prime number of curves

This is the proof for a reader. The same proof is checked in Lean ([`Proof.lean`](Proof.lean) and the files it imports); the names of those files are given in brackets.

**Theorem.** For every prime n there is a simple Venn diagram of n curves in the plane such that the curves are the n turns of one curve through multiples of 2π/n. The diagram is monotone:
every curve is a graph r = f(angle).

The curves are numbered 1, …, n, read mod n. A set S of curves is also read as a cyclic word of n letters, 1 for "in S" and 0 for "not in S". A *block* is a maximal piece 1…10…0 of such a word. The *end* of the block is
its last 0, that is, a place p outside S with p+1 in S.

## 1. A walk on orders gives a diagram [`Star`, `Sweep`, `Diagram`, `Walk`]

An *order* is a list of the n curves. A *step* swaps two neighbours, X a b Z → X b a Z; we say that it *creates* the set X ∪ {b}.

**Lemma.** Suppose that a list of m steps leads from an order F to F with c added to every number, c prime to n, and that every set S, except the empty and the full one, is a shift of exactly one created set, in exactly one way.
Then there is a simple symmetric Venn diagram of n curves.

*Proof.* Repeat the steps n times, each time shifted by a further c. The walk closes, and every S is created exactly once. A set stops being a beginning of the current order as often as it becomes one. So the times at which S is a beginning of the
order form one interval on the circle of times. (For the empty and the full set this is the whole circle.) Let f_i(t) be the place of curve i at time t, linear in between, and draw curve i as r = 1 + f_i(angle). At no moment do more than two curves meet, and where two meet they cross. The points that lie inside exactly the curves of S
are those with r above 1 + f_i for all i not in S and below 1 + f_i for all i in S. They lie over the angles at which the complement of S is a beginning of the order. That is one open interval, and over it they fill the space between two continuous functions of the angle, the first below the second. So they form one connected region. The time shift by one n-th of the walk is the turn that takes each curve to another. ∎

## 2. The walk [`Grow`, `Count`, `Closed`]

Write [1,x] for {1, …, x}. For 1 ≤ x < y and a set P of places in [y+2, n−1] let

> S(x, y, P) = [1,x] ∪ {y+1} ∪ P.

Its first block is 1, …, y, and it has at least two blocks. Every set with at least two blocks is of this form after a shift, once for each of its blocks.

Suppose that *est* is a rule that picks a block in every set with at least two blocks and commutes with shifts. Write E(y,P) if est picks the first block of S(x, y, P). Suppose further that

- (len) this does not depend on x;
- (b) E(y, P) holds if and only if E(y, P ∪ {y+2}) holds, for P in [y+3, n−1] and y+2 ≤ n−1;
- (a) if E(y, P) holds with P in [y+3, n−1] and y+2 ≤ n−1, then E(y+1, P) holds.

The path Q(y, P) leads from X 2 3 … y (y+1) Z to X (y+1) 2 3 … y Z, where X consists of 1 and P:

- if y < 3, or E(y−1, P) does not hold: move y+1 inwards past y, y−1, …, 2;
- otherwise: do Q(y−1, P), which brings y inwards; move y+1 past y−1, …, 2 and then past y; then do Q(y−1, P ∪ {y+1}) backwards.

By induction, Q(y, P) creates the sets S(x, y, P) for x = 1, …, y−1, and in the second case also everything that Q(y−1, P) and Q(y−1, P ∪ {y+1}) create.

**The whole walk.** Start from 1 2 … n. Do Q(n−2, ∅), swap 1 and n−1, and move n inwards past n−2, …, 1. The last order is n−1, n, 1, 2, …, n−2: the first one with −2 added, and −2 is prime to n as n is odd.

**Each set once.** By (a) and (b), if E(y′, P′) holds then E holds at every stage on the way from (n−2, ∅) down to (y′, P′). So the first part of the walk creates each S(x, y′, P′) for which E(y′, P′) holds, exactly once: each set with at least two blocks, in the one shift in which
the picked block comes first. The remaining steps create {n−1} and {n−1, n, 1, …, x} for x = 0, …, n−3: each set with one block, in one shift. So the lemma of section 1 applies. What is left is to find the rule est.

## 3. Thinning out [`Flip`, `Choose`, `Elect`]

Let est depend only on the set C of block ends. Two neighbouring places are never both in C. For n odd and C not empty there is exactly one set D inside C with

> p is in D if and only if p is in C and p−2 is not in D

(go back from p in steps of 2 until C is left, and look at the parity of the number of steps). Two elements of D are at least 3 apart. We pick an element p = φ(C) = g(D) of D, where g commutes with shifts, and est picks the block that ends at p.

*(len)* holds because C does not depend on x.

*(b)* asks that the pick p stays when the end p+2 is added or removed. This is automatic: p is in D, so p+2 is not in D in any case, and D stays the same.

*(a)* asks that p+1 is picked after p has moved to p+1, where p+2 is not in C. Read the gaps of D once round, starting at p. Write them as (Y | Q): Y is the last gap, the one before p, and Q is the list of the others in order. What happens to this list?

- If the first gap b of Q is at least 4, then (Y | b, R) becomes (Y+1 | b−1, R).
- If the first gap is 3, then the run of C behind p+3 in steps of 2 changes sides: its elements that were in D leave it and the others enter. Write 4^k for k fours. Then
  (Y | 3, 4^k, s, R) becomes (Y+1 | 4^k, s+2, R), or, if s ≥ 5, possibly (Y+1 | 4^(k+1), s−2, R). When the run goes all the way round, (Y | 3, 4^k) becomes (Y+3 | 4^k) or (Y−1 | 4^(k+1)).
- If D has only the element p, nothing changes.

## 4. The rule for D [`Rule`, `Moves`]

For a list (Y | Q) of numbers ≥ 3 we say that the place between Y and Q is

- **strong** if Y ≥ 5 and Q has one of these forms, always with all parts of R below Y:
  (B) Q = 4^k, Y+1, 3, R; (C) Q = 4^k, Y, R; (D) Q = 3, 4^k, Y, 3, R;
- **allowed** if no part of Q is larger than Y, and if Q = 3, 4^k, Y, R only when R starts with 3.

**The rule.** g(D) is a strong place if there is one, and otherwise any allowed place. As n is prime, no shift other than 0 fixes D. So the choice can be made for one set in each class of shifts and carried over to the others.

**There is always an allowed place.** Take a place after a largest gap M. If it is not allowed, the list is (M | 3, 4^k, M, R) and R does not start with 3. Then the place after the second M is followed by R, M, 3, 4^k (or by M, 3, 4^k if R is empty), which does not start with 3. So it is allowed. (Not all gaps are 3, as n is a prime ≥ 11.)

**There is at most one strong place** (n is odd). In (C) and (D) the largest gap is Y and occurs twice. In (B) it is Y+1 and occurs once, and Y also occurs once. So two strong places are both (B), both (C), or both (C) or (D). Two places of form (B) would have the same Y, and Y occurs only once.
The two largest gaps cut the circle into two stretches. If a place has form (C), the stretch after it has only 4s; if it has form (D), both stretches start with 3. So two different places of forms (C) and (D) are both (C), and then n = 2Y + 4j, or both (D), and then n = 2Y + 6 + 4j. Both are even.

**Sure lists.** Call (Y | Q) *sure* if it is strong, or if Y is larger than all parts of Q and Q is not of the form 3, R, Y−1, 4^j with R below Y−1 and Y ≥ 6.
In a sure list the place between Y and Q is the one that g picks. This is clear in the first case. In the second case no other place is allowed, as Y is the only largest gap; and another place Z can only be strong by (B) with Z = Y−1, which is the excluded form.

**Proof of (a)**, for a prime n ≥ 11. Suppose that g picks (Y | Q). We show that the new list is sure. Note that Y ≥ 4 if Y is a largest gap, as not all gaps are 3.

*The first gap b is at least 4; the new list is (Y+1 | b−1, R).*

- (Y | Q) is allowed, and no place is strong. Then Y+1 is the only largest gap. The excluded form would mean b = 4 and R = R′, Y, 4^j with R′ below Y and Y ≥ 5. But then the place after that other Y is strong by (C).
- (C) with k = 0: b−1 = Y−1 ≥ 4, so the list is sure. (C) with k ≥ 1: the new list is (Y+1 | 3, 4^(k−1), Y, R). It has the excluded form only if R = 4^j, and then n = 2Y + 4(k+j) is even.
- (B) with k = 0: (Y+1 | Y, 3, R) is sure. (B) with k ≥ 1: (Y+1 | 3, 4^(k−1), Y+1, 3, R) is strong by (D).
- (D) starts with 3.

*The first gap is 3.* Forms (B) and (C) do not start with 3, and (D) is allowed. So (Y | Q) is allowed and Y ≥ 4.

- (Y+1 | 4^k, s+2, R). If s ≤ Y−2, then Y+1 is the only largest gap and the list does not start with 3, so it is sure. If s = Y−1, it is strong by (C). If s = Y, then R starts with 3 and it is strong by (B).
- (Y+1 | 4^(k+1), s−2, R): Y+1 is the only largest gap, and the list starts with 4. Sure.
- (Y+3 | 4^k): sure.
- (Y−1 | 4^(k+1)): here n = Y + 3 + 4k is odd, so Y is even. For Y ≥ 6 the list is sure. For Y = 4 the old list was (4 | 3, 4^k). With k = 0 this is n = 7. With k ≥ 1 it is not allowed. ∎

## 5. The primes 2, 3, 5 and 7 [`Small`]

Here are lists of steps that satisfy the lemma of section 1. The number k stands for a swap of the places k and k+1 (counted from 0); every walk starts with 0 1 2 … and ends with 1 added to every number.

| n | steps |
|---|---|
| 2 | 0 |
| 3 | 0 1 |
| 5 | 0 2 1 2 1 3 |
| 7 | 0 2 1 3 2 4 3 2 1 3 4 3 2 1 2 4 3 5 |

For n = 7 a computer search shows that no rule est that looks only at the sizes of the blocks has the properties of section 2. So this walk was found by a separate search.
