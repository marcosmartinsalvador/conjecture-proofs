# Sorting in a fixed number of rounds: the proof in words

**Theorem.** For every fixed k >= 1 the fewest comparisons that sort n things in k rounds, in the worst case and without coins, are of the order n^{1+1/k} (log n)^{1-1/k}. All of it is in Lean.

A pair is *undecided* after some rounds when no chain of answers leads from one of its members to the other.

## Upper bound (`NumUp.lean`, theorem `upper`)

Induction on k. One round asks every pair.

**One round** (`Upper.lean`, `round_one`; `NumRound.lean`, `round_big`). For numbers N of colours with n <= 4 N^2 log n and n <= N^5 there is a graph G with O(n^2 / N) edges such that for EVERY set W of the
things and every order of them, at most O(|W| m) pairs of W stay undecided after the questions of G, where m = N log n. Its proof is below. With mean degree d = n/N this is m = n log n / d.

**Few candidates** (`Rank.lean`). Fix the true order, and cut the ranks into blocks of length m. A thing is a *candidate* for a block when the answers of G allow a rank in it. Claim: a block has O(m) candidates.
Take the things D of the lowest t ranks and a candidate x at a place p far above t. If x is known to be above a set K of things between t and p, then as many things of D are not known to be below x, and none of
those is known to be below a member of K; so K and that part of D have |K|^2 undecided pairs among 2|K| things, and |K| <= 2Cm. So x is undecided with nearly all places between t and p, and too many such x would
make too many undecided pairs.

**The step** (`Step.lean`). Ask G. Then for each block sort its candidates in k - 1 rounds, all blocks at the same time. Two things in the same block of the true order are both candidates there, and things in different
blocks are told apart by the blocks. Cost: n d + (n/m) c(k-1, O(m)). With d = n^{1/k} (log n)^{1-1/k} both parts are O(n^{1+1/k} (log n)^{1-1/k}).

### The graph of one round

Let l be about (log n) / 500, r = 24^8, tau = N l, E = 2 r^l (a small power of n).

*The graph.* Take r colourings of the things with N colours, and ask every two things with a common colour in some colouring: O(n^2 / N) pairs. The colourings have *few repeats*: for every set V of at most E things,
the numbers of colours seen on V, added over the r colourings, are at least r|V| - 6|V|. Counting shows that such colourings exist, because 8 n 2^r E^6 <= N^6 (`Colour.lean`). Add a list T of O(n^2 / N) pairs, chosen below.

*One set W and one order.* Write W in its true order. For a colouring j let s_j(x) be the next thing of W after x with the same colour. Then x < s_j(x) is known. A word of length l in the colourings leads from
u upwards, one jump for each letter. Let P(u,x) be the number of words that lead from u to x. In the same way going down (`Next.lean`).
1. *One-to-one.* Each s_j is one-to-one, so for each x the P(u,x) add up over u to at most r^l.
2. *Short on average* (`Kernel.lean`). For each j the gaps between x and s_j(x) add up to at most 2 N |W| (a missing jump counts as |W|). By 1, the lengths of all words from all u add up to at most l r^l 2N|W|. So all but
   O(l N |W|) pairs u < v are *far*: at least 7/8 of the words up from u, and 7/8 of those down from v, stay in their own half of the stretch from u to v.
3. *Spread* (`Second.lean`). The sum over x of P(u,x)^2 is at most (24 r)^l. In one jump, the few repeats say that any set of jumps with ends in a small set V has at most 6|V| members; Hall's theorem hands every jump to
   one of its two ends, at most 6 to each; Cauchy and Schwarz give the factor 24 r.
4. So a set of at most tau pairs (x,y) receives at most a quarter of the r^{2l} pairs of words (up from u, down from v), because 16 tau 24^{2l} <= r^{2l}.
5. Let R(u,v) be the set of all (x,y) reached by pairs of words that stay in their halves; always x < y. If some (x,y) in R(u,v) is in T, then u <= x < y <= v is known. So for an undecided pair R(u,v) misses T.

*The list T* (`Rand.lean`, `list_exists`). For every h, every W with |W| = h, every order of W and every list F of at most h pairs whose sets R(u,v) together have at least h tau members, T should meet that union. For each h there
are at most n^{3h} such unions, each with a share h tau / n^2 of all pairs. So O(n^2 l / tau) = O(n^2 / N) pairs, chosen at random, meet all of them with positive chance.

*The count* (`Core.lean`). Take the undecided far pairs of W. Collect them in a list F as long as each new one adds at least tau new members to Z, the union of the R(u,v). T misses Z, so Z has fewer than |W| tau members and the
list stops before |W| pairs. Then every undecided far pair has at most tau members of R(u,v) outside Z. By 4, and since far pairs have at least 3/4 of their pairs of words in R(u,v), at least half of the pairs of words of (u,v)
end in Z. By 1, a member of Z receives at most r^{2l} pairs of words from all (u,v) together. So there are at most 2|Z| <= 2|W| tau undecided far pairs.

## Lower bound (`NumLow.lean`, theorem `lower`)

Suppose each round asks at most e pairs. The things are split for good into two sides A and B.

**State after i rounds** (`Down.lean`). Every thing has a block and a level. The *family* is the set of all orders that go block by block, and inside a block keep the levels of each side in their order (A against B
is free). Kept true: all orders of the family got the same answers so far. In a *good* block each side has 2V levels of a things each; the good blocks hold a constant share (32^{-i}) of all things.
At the start: one block, two levels of n/4 things on each side.

**One more round** (`Refine.lean`). Let H be the graph of the next round; it is the same for all orders of the family. Write Delta for a constant times e/n. In a good block put level u of A next to level u + v of B,
for u < V, with a shift v < V. Every pair of levels is used by at most one shift, so for some v few edges of H run inside the V cells: a thing has on average O(Delta/V) neighbours in its cell. Throw away the
things with many more neighbours than that, or with more than Delta in all. In a cell, take out again and again a pair of sets, one on each side, with no edge of H between them, each made of 2V' new levels of
size a' with no edge of H inside a level (`Pick.lean`): choose the members of the first set one by one, each not next to its own level and next to a small share of what is left of the other side; after
all choices a share 1/K of the other side is left, and the second set is chosen there. This works for V' a' of the order V a (log K) / Delta, and a constant share of the cell is used up. Each such pair of sets is a new
good block. Everything else gets a block of its own. So the new family is a part of the old one, and all its orders give the same answers to H too (`Fam.lean`).
With V' = K^2 V and K a small power of n, the size S = V a of a side of a good block falls only by a factor O(Delta / log n). The factor K^2 pays for the levels without inner edges.

**The last round** (`must_ask`, `state_last`). In a good block any x in A and y in B can be neighbours in the order, both ways round, with the same answers before. So the last round asks all
pairs between the two sides of every good block: at least a constant times n S questions, S = V a >= c n (c log n / Delta)^{k-1}.

**The count.** With e = c0 n^{1+1/k} (log n)^{1-1/k} we have Delta = O(c0 n^{1/k} (log n)^{1-1/k}), and n S <= O(e) gives (e/n)^k >= c n (log n)^{k-1}, which is false when c0 is small. Small n: at least one
question is needed.
