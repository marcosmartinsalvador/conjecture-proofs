# Short directed cycles when there is no transitive triangle

The whole theorem is checked in Lean ([`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean)); this page is the same argument in words.

**Theorem.** Let D be a digraph on n >= 1 points with no directed cycle shorter than g (g >= 4) and no
transitive triangle (x -> y -> z with x -> z). If every out-degree is at least d, then n >= g d.

The blow-up of the directed g-cycle (d points in each place) has n = g d, so nothing better is true.

## Set-up

Take d >= 1 and keep exactly d arcs out of each point. Let π be a stationary distribution of the random
walk that follows one of the d arcs at random: dπ(y) = sum of π(x) over x -> y. Put

θ = sum of π(x)π(y) over the arcs x -> y = d · sum of π(y)^2 >= d / n (Cauchy and Schwarz).

So it is enough to show **gθ <= 1**.

Take x and y independent with law π, then a random step x -> x' and a random step y -> y', independent.
Because π is stationary, each of the pairs (x,y), (x',y), (x,y'), (x',y') has law π × π. D(u,v) is the length
of the shortest walk of length at least 1 from u to v (infinite if there is none). Write

a = D(x,y), b = D(x',y), c = D(x,y'), e = D(x',y'), P = "y -> x'", Q = "y' -> x'".

Each of the events a = 1, b = 1, c = 1, e = 1, P(y -> x), P(y -> x') has probability θ.

Let k = g - 3 >= 1, f(i) = floor((k + 2 - i)/2) for 2 <= i <= k + 2 and f(i) = 0 beyond. Then f does not
increase, f(i) = f(i+2) + 1 for 2 <= i <= k, f(i) = 0 for i > k, and f(2) + f(3) = k - 1.

## Main lemma: Prob(a >= 2 and 2 <= b <= k) >= (k - 1) θ

Consider

Φ = [c >= 2, not Q] f(c) + [c = 1] f(a+1) + [e = 1] f(b) - f(b+2) - [e = 1] f(2) - [P] f(a+1) - [a = 1][2 <= b <= k].

**The mean of Φ is Prob(a >= 2, 2 <= b <= k) - (k-1)θ.**
- E f(c)[c >= 2] - E f(b+2) = E f(a)[a >= 2] - E f(a+2) = Prob(2 <= a <= k) - θ f(3).
- E [Q] f(c) = E [e = 1] f(b): both are (1/d) · sum of π(u)π(w) f(D(u,w)) over u -> v, w -> v. (Sum out y on the
  left, x on the right. On the left c >= 2 holds by itself: x -> y' -> x' and x -> x'.)
- E [c = 1] f(a+1) = E [P] f(a+1): both are (1/d) · sum of π(x)π(y) f(D(x,y)+1) over x -> v, y -> v.
- E [e = 1] f(2) = θ f(2), f(2) + f(3) = k - 1, and Prob(2 <= a <= k) = Prob(2 <= b <= k).

**Φ >= 0 always.** Used: a <= b + 1, c <= a + 1; a = 1 gives c = 2; P gives a >= 2 and b >= g - 1 (a closed walk
of length b + 1); Q gives b >= g - 2 = k + 1 (a closed walk of length b + 2); P and Q do not hold together.
1. e = 1. Then c = 2, b >= 2, neither P nor Q. Φ = f(b) - f(b+2) - [a = 1][b <= k] = [b <= k](1 - [a = 1]) >= 0.
2. e >= 2 and P. Then f(b+2) = 0 and a >= 2. If c = 1, Φ = 0. If c >= 2, Φ = f(c) - f(a+1) >= 0, as c <= a + 1.
3. e >= 2 and Q. Then f(b+2) = 0 and b > k, so Φ >= 0.
4. e >= 2, neither P nor Q.
   - c = 1: a >= 2 and Φ = f(a+1) - f(b+2) >= 0, as a <= b + 1.
   - c >= 2, a >= 2: Φ = f(c) - f(b+2) >= 0, as c <= b + 2.
   - a = 1: c = 2 and b >= 2, so Φ = f(2) - f(b+2) - [b <= k], which is f(2) - f(b) >= 0 if b <= k, and f(2) if b > k. ∎

## End of the proof

These events exclude each other: y -> x; y -> x'; x -> y; x' -> y; (a >= 2 and 2 <= b <= k). Any two of the
first four give a cycle of length 2 or 3 or a transitive triangle. The last one with y -> x is a closed walk of
length b + 2 <= g - 1, with y -> x' one of length b + 1. So 1 >= 4θ + (k-1)θ = gθ. ∎

(For g = 3 use y -> x, y -> x', x -> y; for g = 2 the first two.)

## How it was found, and a check

The function Φ was read off from linear programs for k = 3 to 7. [`code/verify.py`](code/verify.py) checks
with exact fractions, on random digraphs, that Φ >= 0, that its mean is as stated, and that gθ <= 1:
12,383 digraphs, no failure.
