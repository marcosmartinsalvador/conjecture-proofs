# Short directed cycles when a few small patterns are missing

24 December 2026. The whole claim is in Lean (`Statement.lean`, `Proof.lean`); this page is the same argument in words.

**Theorem.** Let D be a digraph on n >= 1 points with no directed cycle of length at most l, l >= 3. Suppose D has no induced in-pendant and no
induced quasi-k-cycle, 4 <= k <= l + 1, and that at least one of out-pendant, in-fan and squared path is not induced in D either. Then some
out-degree is at most (n - 1)/l.

Induction on n. O(x) is the set of out-neighbours of x. Suppose l |O(x)| >= n for every x.

## The chain

We choose points y_0, y_1, ... and sets K_0, K_1, ... with y_p in K_p. Start with any y_0 and K_0 = {y_0}. Write B_p = O(y_p) \ K_p.

- B_p is not empty: y_p will have at most (|K_p| - 1)/l out-neighbours in K_p, which is less than n/l.
- K_{p+1} is a smallest nonempty subset of B_p that is *closed*: an arc from K_{p+1} to a point of B_p ends in K_{p+1}.
- K_{p+1} has fewer points than D (it misses y_p) and inherits the hypotheses, so by induction it has a point y_{p+1} with at most
  (|K_{p+1}| - 1)/l out-neighbours in K_{p+1}.

Because K_{p+1} is smallest, a nonempty part of K_{p+1} that is closed under arcs inside K_{p+1} is all of it. "Closing up" below means this.
Also y_0 -> y_1 -> y_2 -> ..., so y_q never sends an arc to y_p when p <= q <= p + l - 1.

**(1) No point z of B_p sends an arc into K_p.** Clear for p = 0. For p >= 1 let v = y_{p-1}. Then z and v are not joined: z -> v gives a triangle
through y_p; and v -> z puts z into B_{p-1}, hence into K_p by closedness (z is not in K_{p-1}, by (1) for p - 1). If z -> s and s -> t inside K_p, then
v, s, t, z is an in-pendant unless z -> t (t -> z gives a triangle). So the points that receive an arc from z close up: z -> y_p, but y_p -> z.

So K_{p+1} is closed in all of O(y_p).

**(2) If u is not joined to y_p and sends an arc into K_{p+1}, then u -> y_{p+1}.** The same argument with v = y_p.

**(3) B_i and B_{i+m} are disjoint for 1 <= m <= l - 1.** Induction on m, and on i for fixed m. Let t be in both, j = i + m.
- m = 1: y_{i+1} -> t and y_i -> t, so t is in K_{i+1} by closedness. No.
- m >= 2. The points y_i, ..., y_j, t form a path and y_i -> t, that is m + 2 points, between 4 and l + 1. We show there are no other arcs among them, so
  this is an induced quasi-cycle, which is excluded.
  - Arcs that go back along the path close a directed cycle of length at most l.
  - y_p -> y_q with p + 2 <= q: y_q lies in B_{q-1}. If y_q is not in K_p, it lies in B_p too, with a smaller difference. If it is in K_p, then p >= 1 and
    it lies in B_{p-1}; the difference is q - p, smaller than m, or equal to m with i - 1 in place of i.
  - t is not in K_{i+1}: y_j is not joined to y_i, so (2) would give y_j -> y_{i+1}, an arc back.
  - y_p -> t with i < p < j: if t is not in K_p it lies in B_p and B_j; if it is in K_p then p >= i + 2, and it lies in B_{p-1} and B_j. Both have a
    smaller difference.

**(4) K_{i+1} and B_{i+l} are disjoint.** Induction on i. Let t be in both, u = y_{i+l}, v = y_i. An arc u -> y_{i+1} closes a directed cycle of length l, so it
does not exist. First, v does not send an arc to u: u lies in B_{i+l-1}, so by (3) it is not in B_i, and by (4) for i - 1 it is not in K_i. If u does
not send an arc to v either, (2) gives u -> y_{i+1}. So u -> v.
- *Squared path missing.* If u -> s and s -> s' in K_{i+1}, then u, v, s, s' is a squared path unless u -> s'. Closing up gives u -> y_{i+1}.
- *In-fan missing.* If s -> s' in K_{i+1} and u -> s', then u, v, s, s' is an in-fan unless u -> s. So the points that receive no arc from u, y_{i+1} among them,
  close up, and t is not one of them.
- *Out-pendant missing.* Let z = y_{i+2}. If s -> z and s -> s' in K_{i+1}, then v, s, s', z is an out-pendant unless s' -> z: z is not joined to v (as in
  (1)) and does not send an arc to s' (by (1)). Closing up gives t -> z, and t -> y_{i+2} -> ... -> u -> t has length l.

## The count

Take i so that K_{i+1} has the most points among K_1, K_2, .... Let κ = |K_{i+1}|. By (3) and (4) the sets K_{i+1}, B_{i+1}, ..., B_{i+l} are disjoint: K_{i+1} lies in
B_i, so (3) keeps it away from B_{i+2}, ..., B_{i+l-1}, and (4) from B_{i+l}. For each p we have
l |B_p| >= n - (|K_p| - 1) >= n - κ + 1. Therefore

n >= κ + sum of |B_p| >= κ + (n - κ + 1) = n + 1,

a contradiction. ∎

## The bound is attained

Points 0, ..., l r in a ring, arcs from each point to the next r: no directed cycle of length at most l, n = l r + 1, all out-degrees r, and all
hypotheses hold (`ring_sharp` in `Checks.lean`).

## Checked by computer

`code/chain_test.cpp` follows random chains in random networks on up to 14 points without in-pendant and quasi-cycles. In about 17 million networks (l = 3 and 4)
step (3) never failed; step (4) failed 729 times, always with out-pendant, in-fan and squared path all present.
