# Sorting in two rounds: the proof in words

**Theorem.** The fewest comparisons that sort n things in two rounds, in the worst case, are of the order n^{3/2} sqrt(log n).
Lower bound: Alon, Azar and Vishkin 1986. Upper bound: new. All of it is in Lean.

Round one asks the edges of a fixed graph G. Round two asks every pair that round one left undecided (no chain of answers leads from one to the other). So for the upper bound we need a
graph with O(n^{3/2} sqrt(log n)) edges such that, in EVERY order of the things, at most that many pairs stay undecided.

## Upper bound

Let l be about log n (exactly: 24^{26 l} <= n < 24^{26 l + 26}), r = 24^8, N = sqrt(n/l), tau = sqrt(n l), E = 2 r^l (about n^{0.31}).

**The graph.**
- r colourings of the things with N colours; two things with a common colour in some colouring are joined. We want at most 2 r n^2 / N such pairs, and
  *few repeats*: for every set V of at most E things, the numbers of colours seen on V, added over the r colourings, are at least r|V| - 6|V|. Counting shows such colourings exist,
  because 8 n 2^r E^6 <= N^6 (`Colour.lean`).
- a list T of O(n^{3/2} sqrt(log n)) pairs, chosen below.

**One order.** Write the things in their true order as places 1..n. For a colouring j let s_j(x) be the next place after x with the same colour. Then x < s_j(x) is known after round one.
A word w = w_1 ... w_l in the colourings leads from u to s_{w_l}(... s_{w_1}(u)). Let W(u,x) be the number of words of length l from u to x. In the same way going backward.
1. *One-to-one.* Each s_j is one-to-one, so for each x the W(u,x) add up over u to at most r^l.
2. *Short on average* (`Kernel.lean`). The gaps s_j(x) - x add up to at most 2 N n for each j (a missing step counts as n). By 1, the lengths of all words from all u add up to at most
   l r^l 2Nn. So all but 32 l (2Nn) pairs u < v are *far*: at least 7/8 of the words forward from u, and 7/8 of those backward from v, stay in their own half of the interval from u to v.
3. *Spread* (`Second.lean`). The sum over x of W(u,x)^2 is at most (24 r)^l. In one step from Y (the places reached so far) to X, the few repeats say that any set of steps with ends in a set V has at
   most 6|V| members when V is small; Hall's theorem hands every step to one of its two ends, at most 6 to each; Cauchy and Schwarz give the factor 24 r.
4. So a set of at most tau pairs (x,y) receives at most a quarter of the r^{2l} pairs of words (forward from u, backward from v), because 16 tau 24^{2l} <= r^{2l}.
5. Let R(u,v) be the set of all (x,y) reached by such words that stay in their halves; always x < y. If some (x,y) in R(u,v) is in T, then u <= x < y <= v is known. So for an undecided
   pair R(u,v) misses T.

**The list T** (`Rand.lean`). For every order and every list F of at most n pairs whose sets R(u,v) together have at least n tau members, T should meet that union. There are at most n^{3n} such unions,
each with a share tau/n of all pairs. Choosing again and again the pair that lies in the most unions not yet met, about 3 n^2 log n / tau pairs are enough.

**The count** (`Core.lean`). Take the undecided far pairs of one order. Collect them in a list F as long as each new one adds at least tau new members to Z, the union of the R(u,v). T misses Z, so
Z has fewer than n tau members and the list stops before n pairs. Then every undecided far pair has at most tau members of R(u,v) outside Z. By 4, and since far pairs have at least 3/4
of their words in R(u,v), at least half of the r^{2l} pairs of words of (u,v) end in Z. By 1, a member of Z receives at most r^{2l} pairs of words from all (u,v) together. So there
are at most 2|Z| <= 2 n tau undecided far pairs.

Total: 2 r n^2/N + 3 n^2 log n / tau + 64 l N n + 2 n tau, up to constants, and every term is O(n^{3/2} sqrt(log n)).

## Lower bound (after Alon, Azar and Vishkin)

Suppose round one asks fewer than n^{3/2} sqrt(log n) / 1024 pairs. Then (`Cut.lean`) half of the things can be put into pairs of blocks (A_i, B_i), all of size s about
sqrt(n log n)/16, with no edge of G between A_i and B_i: take the members of A_i one by one, each time one with few neighbours in what is left of a set of n/8 things with few neighbours.
Order the things so that the blocks come one after the other, A_i just before B_i. For a in A_i and b in B_i there are two orders with the same answers in round one in which
a and b are neighbours, once a before b and once b before a (`Lower.lean`). So round two has to ask (a,b). That makes n s / 8 questions or more.
