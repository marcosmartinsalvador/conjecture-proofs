# Finding the middle one of n things in k rounds: the proof in words

**Theorem.** For every fixed k >= 1 the fewest comparisons that always find the middle one of n things in k rounds, without coins, are of the order n^{1+1/M} (log n)^{1-1/M}, where M = 2^k - 1. So many are enough for
every other place too. All of it is in Lean.

## Upper bound (`NumUp.lean`, theorem `upper`; every place t)

Induction on k. One round asks every pair.

**One round** (`Upper.lean`, `NumRound.lean`; it is the graph used for [sorting in k rounds](https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/round_sorting), and its proof is written out on that page). For numbers N of colours with n <= 4 N^2 log n and n <= N^5 there is a graph G with O(n^2 / N) edges
such that for EVERY set W of the things and every order, at most O(|W| N log n) pairs of W stay undecided after the questions of G. So for each place t only O(N log n) things can still stand there (`Rank.lean`).

**The step** (`Step.lean`). Ask G. Let S be the things that can still stand at place t. A thing outside S is known to be on one side of t: either enough things are known to be below it, or enough are known to be above it.
So the number t' of things of S before place t follows from the answers. Now look for the thing at place t' of S, in k - 1 rounds.

**Numbers.** With M' = 2^{k-1} - 1, M = 2M' + 1 and y^M log n = n, take N of the order y^{2M'}. Then n^2 / N is of the order n y log n, and S has O(y^{2M'} log n) things, which cost
O(y^{2M'} log n · (y^{2M'})^{1/M'} log n) = O(n y log n) more. And n y log n = n^{1+1/M} (log n)^{1-1/M}.

## Lower bound (`NumFin.lean`, theorem `lower`; the middle place)

An adversary answers. After i rounds it has a family of orders that all give the same answers so far (`Arr.lean`, `Adv.lean`, `State`):

- two disjoint sets A and B, which together fill a run of places; everything outside them is fixed;
- S = V a things in B, in V levels of a things each; all orders of the family go up from level to level, and nothing else is said about B;
- 4S things in A, with a partial order R on them that all orders of the family respect; at least 2S of them are *free*: at most g things of A are R-below or R-above them;
- nothing is known between A and B, and the wanted place is 2S places after the start of the run.

At the start V = 1, S = n/8 and R is empty.

**One round** (`AdvStep.lean`, `AdvAll.lean`). Let H be the next graph, with at most e edges, and D = 4e/S.
1. Some level of B meets at most 2e/V edge ends. At least half of its things have at most D neighbours in H. Also at least S free things of A have at most D neighbours.
2. (`PickX.lean`.) Choose X among these free things one by one, 4S' in all. The new x shall not be R-related to an earlier one; it shall have few neighbours in what is left of the level; and it shall have few paths
   in H down to the earlier ones. One average gives an x with both of the last two: each earlier y has at most D neighbours, so the paths ending in y are carried on to at most D others. Put the new x above the earlier
   ones, and let R' be what follows from the edges of H inside X. When S' is at most a small constant times (log K) S / D, at least 1/K of the level is left, and an average thing of X has at most O(K) things R'-below it, so
   at least half of X has at most 8K things R'-below or R'-above.
3. (`Pick.lean`.) In what is left of the level choose Y: V' = K^2 V levels of a' things each, S' = V' a', no edge of H inside a level.
4. (`arrange` in `Arr.lean`.) X and Y become the new A and B. Lower levels of B, and the things of A that are R-below a member of X, go before them; higher levels, the rest of the level, and the things that are R-above a member
   of X go after them. The other things of A may go on either side; they are cut at a height of the old order, chosen so that the wanted place is 2S' places after the start of the new run. This is possible because the
   things that are not free to move are at most 4S' g + 4S'.
   All orders of the new family belong to the old one and answer H in the same way.

So S' >= c (log K) S^2 / e, with K a small power of n.

**Last round.** Every pair of a free x in A and a y in B must be asked: otherwise x and y can be put at places t and t + 1 in both ways with the same answers, and the thing at place t would differ. So 2S^2 <= e.

**Numbers** (`NumStep.lean`, `NumLow.lean`, `NumFin.lean`). S after k - 1 rounds is at least (e / l) (l n / (16 e))^{2^{k-1}} with l = c log K, so e^{2^k - 1} >= c' n^{2^k} (log n)^{2^k - 2}.
