# Four states are never enough for the firing squad, at any speed

Not checked in Lean, because the proof is a case distinction with 1.92 * 10^12 cases.

**Theorem.** No cellular automaton with four states (the fire state included) solves the firing squad synchronization
problem for all lines of n >= 2 cells, whatever time it takes. With Mazoyer's six states (1987) the smallest number of
states without a time limit is therefore 5 or 6. This is a partial answer; five states stay open.
Fewer than four states are included: add states that never appear.

More exactly: every four-state rule already fails on a line with at most 29 cells (see 4).

## 1. The model

States Q (quiescent), G (general), F (fire) and one more, W. A rule is a table d(l, c, r); l and r can also be the border
symbol #, which is only ever seen as a neighbour. The line of n cells starts as G Q Q ... Q. The rule solves the problem
if for every n >= 2 there is a time at which all cells are in F, and no cell is in F at any earlier time.
The only assumption on the table is d(Q,Q,Q) = Q and d(Q,Q,#) = Q. (The usual definition also asks d(#,Q,Q) = Q; we do
not, which makes the theorem stronger.) G is different from Q, because otherwise the usual condition keeps the line quiet
for ever, and different from F, because then the general fires alone at time 0. So the four names are no restriction.

A table entry with F as a neighbour, or F in the middle, is never read before the line fires. An entry with # on both
sides would need n = 1. So a rule has 45 entries that matter: l and r in {Q, G, W, #}, not both #, and c in {Q, G, W}.
Two are fixed above, 43 are free, and there are 4^43 rules.

## 2. No rule can be faster than 2n - 2

**Lemma.** If a rule solves the problem for all n, the line of n cells fires at a time T >= 2n - 2.

Proof. Compare the line of n cells with a line of N > n cells under the same rule. In both, cell i is quiescent as long
as i > t + 1, by the two fixed entries. So the two lines agree on the cells 1..n up to time n - 2. The first difference
can appear in cell n at time n - 1, since its right neighbour is # in one line and a cell in the other, and it moves to
the left by at most one cell per step. So cell 1 has the same state in both lines at every time t <= 2n - 3. If the short
line fires at T <= 2n - 3, cell 1 of the long line is in F at time T too. Take N = T + 2 (this is more than n,
because cell n is quiescent before time n - 1, so T >= n - 1): cell N is still quiescent at time T, so the long line fires
in part. Contradiction. (Well known; repeated because the search uses it.)

## 3. The search

`code/chk4.c`. It holds a partial table and runs the lines of 2, 3, 4, ... cells one after the other. When a step
needs an entry that is not in the table, it chooses one such entry and tries all four values Q, G, W, F. A branch is left
only when one of these holds, and then no table that extends the partial one solves the problem:

1. a line comes back to an earlier situation without having fired (it never fires);
2. in one step some cell enters F and another cell does not;
3. the line of n cells fires before time 2n - 2 (Lemma).

The program uses 2 and 3 one step early: it does not try F when another cell of the same step does not fire or when the step
is too early, and it tries only F when another cell of the step fires.

When a line fires correctly, the program goes on with the next one, with the same partial table. So every one of the 4^43
tables is followed until it fails, together with all others that agree with it on the entries read so far. There is no
other shortcut: no symmetry, no learning, no jumping back.

The work is split into 20,000 parts (`runall.py`): the cases at depth 14 of the tree are numbered and dealt out by their
number modulo 20,000. The 194,063 cases above that depth are met again in every part. `sums.py` adds up.

**Result.** All 20,000 parts end. Nothing survives the lines 2 to 15.

## 4. What the search counted

For every g the program also counts the tables that are good for all the lines 2..g (each fires at once, and not before
time 2n - 2). A partial table with h free entries that gets through line g stands for 4^h tables, so the sum of 4^h is an
exact number that does not depend on the order in which the entries are chosen:

| lines | tables good for all of them |
|---|---|
| 2 | 3402101232115281878319104 |
| 2 to 3 | 5814828464135850209280 |
| 2 to 4 | 5623867276295618981 |
| 2 to 5 | 12144841032952334 |
| 2 to 6 | 72524194492535 |
| 2 to 7 | 228278086219 |
| 2 to 8 | 1670165423 |
| 2 to 9 | 34623303 |
| 2 to 10 | 1396343 |
| 2 to 11 | 8348 |
| 2 to 12, 2 to 13, 2 to 14 | 4 |
| 2 to 15 | 0 |

The four last ones are a single rule with one entry that is never read. In the order l, c, r (Q = 0, G = 1, W = 2,
F or # = 3) its values are `0220101110012201122201022002011112331x2121023`. It fires at the times
3 7 7 18 18 30 30 27 27 29 29 31 31 for n = 2..14, and the line of 15 cells fires in part at time 33.

So every table fails on a line of n <= 15 cells, or fires on such a line at a time T <= 2n - 3 <= 27; in the second case
the line of T + 2 <= 29 cells fires in part or the table fails there in another way.

## 5. How the computation was checked

- **Run twice.** The whole search was run twice; when several entries are missing in one step, the first run fills the leftmost
  first and the second run the rightmost. All 20,000 parts ended both times, no run was cut off, and every number of the
  table is the same. So is the number of cases, 1,920,923,937,721 (the
  ones above the split counted once): the missing entries of a step are all filled before the
  next step, so the two trees differ only inside the steps. This run therefore tests the splitting into parts, the machine
  and the order of the entries, and the plain program below tests the steps.
- **A plain program.** `code/plain.cpp` does the same case distinction in the plainest way: thirty lines, a line is a vector of
  states, the rule is an array, another test for loops, nothing shared with `chk4.c`. On 397 parts chosen at random from
  the two runs it gives the same number of cases for every line and the same number of good tables for every line and
  every number of free entries (`cmp.py`).
- **A third program**, `code/part.cpp`, was written by another session from this text alone. It keeps the books of all tables: the
  218,360 cases at depth 14, together with the branches that end above them, stand for exactly 4^43 tables, so the splitting
  loses nothing. On 40 random parts every number is the same, and in each part the branches that end add up to all its tables.
- **Against the literature.** Asked for the shortest time 2n - 2 only, that program finds 27 partial tables that are good for the
  lines 2 to 8 and none for 2 to 9, the same numbers as in K. K. Giam, arXiv 2611.11080, Proposition 6.2 (a).
- `code/m3.py`, thirty lines of Python with strings and a dictionary, gives the whole number for line 2.
- `code/sim.py` replays the best rule.

To repeat it: `gcc -O3 -march=native -o chk4 chk4.c`, then `python3 runall.py ./chk4 o0.out 0 4` and
`python3 runall.py ./chk4 o1.out 1 4` (order, number of processes), then `python3 sums.py o0.out o1.out`. Each run takes
about 50 hours of one core. One part alone: `./chk4 40 PART 20000 14 ORDER`.

## 6. What is taken from the literature

Only the "or 6" in the theorem: J. Mazoyer, "A six-state minimal time solution to the firing squad synchronization problem",
Theoretical Computer Science 50 (1987), 183-238 (refereed; also proved in Coq by J. Duprat, LIP report RR-2002-14). The
theorem on four states uses nothing.
