# Sorting with nothing but perfect shuffles takes about log² n / log log n steps (a question of Knuth)

**Theorem.** Sort n = 2^d items with a network in which every step is one perfect shuffle of all the items, followed by a box on each pair of neighbouring registers 2i, 2i+1.
The boxes are chosen in advance: compare, compare the other way round, exchange, or do nothing. Then, up to a constant factor, the fewest steps are d²/log d. In symbols: Θ(log² n / log log n).

**The whole theorem is checked in Lean.** New is that so many steps are enough: the best network known before was Batcher's of 1968, with about d²/2 steps. That so many are needed was proved by Plaxton and Suel in 1992, who asked to close the gap. So Batcher's network is not the best of this kind.
The constant is large (2,000,000 in this proof), so this is a theorem about growth and not a recipe for machines. The proof was found with Claude, which also wrote the Lean version.

**Read:** [idea of the proof](#idea-of-the-proof) · [outline with the files](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Sorting with nothing but perfect shuffles takes about log² n / log log n steps", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/shuffle_sorting>.

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved: the fewest steps are Θ(log² n / log log n). The upper bound is new, the lower bound is Plaxton and Suel's |
| Source | D. E. Knuth, *The Art of Computer Programming*, volume 3, exercise 5.3.4-47; C. G. Plaxton and T. Suel, "A lower bound for sorting networks based on the shuffle permutation", [Math. Systems Theory 27 (1994), 491–508](https://doi.org/10.1007/BF01184936) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 6,500 lines of Lean in 29 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the sources by a separate session that did not write it (31 December 2026) |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take a pack of 2^d cards. A *perfect shuffle* cuts it into two halves and interleaves them card by card. Now build a sorting machine from it: shuffle perfectly, then let each pair of neighbouring cards pass through a small box, which either puts the two in order, or exchanges them, or leaves them alone.
Then shuffle again, and so on. What each box does is fixed before the machine sees the cards. How many rounds does it take until every possible pack comes out sorted?

Such a machine is attractive because all its rounds have the same wiring. In 1971 Stone noticed that Batcher's famous sorting network of 1968 can be built in this way, with about d²/2 rounds for 2^d cards. Knuth asked for the best number of rounds in the exercises of *The Art of Computer Programming*, as an open problem.
Networks with other wirings can be much shorter, of order d, by the theorem of Ajtai, Komlós and Szemerédi (1983). With perfect shuffles alone that is impossible: Plaxton and Suel proved in 1992 that at least a constant times d²/log d rounds are needed.

**This page shows that d²/log d rounds, up to a constant, are enough.** So Batcher's network, the best one known for more than fifty years, is not the best possible one, and the answer to the question is a constant times d²/log d.

Shorter networks were known when both the shuffle *and* its reverse, the unshuffle, may be used (Leighton and Plaxton). That is another class, and the lower bound does not hold there. On this page every step is the shuffle.

## The statement as printed

The question is quoted here from two papers, because Knuth's book could not be opened.

From the paper of Plaxton and Suel, which answers

> a question posed by Knuth (see Problem 5.3.4.47 of [5]), up to a Θ(lg lg n) factor

and says at its end:

> It would certainly be interesting to close the Θ(lg lg n) gap that remains between the upper and lower bounds.

F. T. Leighton and C. G. Plaxton, in "Hypercubic sorting networks" ([report TR-94-18](https://www.cs.utexas.edu/ftp/techreports/tr94-18.pdf), 1994), put the question like this:

> Knuth's Exercise 5.3.4.47, posed as an open problem, may be viewed as asking for the depth complexity of shuffle-only sorting networks, in which every pair of adjacent levels is connected by a shuffle permutation.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there is a natural number C such that for every d ≥ 2
> 1. some list of steps, a network, with (number of steps)·⌊log₂ d⌋ ≤ C·d² sorts every input on 2^d registers;
> 2. every network that sorts every input on 2^d registers has d² ≤ C·(number of steps)·⌊log₂ d⌋.

- **A step.** The items of the registers i and n/2 + i move to the registers 2i and 2i + 1, for every i < n/2. That is the perfect shuffle. Then the box with number i acts on these two items.
- **A box** is one of four: smaller item first, larger item first, exchange, or nothing. These are the four of Plaxton and Suel. What a box is depends on the step and on i, and not on the items.
- **Sorting.** For every linearly ordered type and every input, the items end in increasing order in the registers 0, 1, …, 2^d − 1.

[`Checks.lean`](Checks.lean) proves small facts that would fail if the definitions were wrong: on eight registers the shuffle gives 0 4 1 5 2 6 3 7; a network only rearranges its items; one comparison sorts two registers; the empty network does not sort.

The second half, the lower bound, is the theorem of Plaxton and Suel. It is in the Lean proof so that the statement is the whole answer.

## Idea of the proof

**1. Think in passes.** After d shuffles every register is back at its place, and on the way each item has met the registers whose number differs in one binary digit, one digit after the other. Call these d steps a *pass*. A pass can carry out a butterfly of comparisons.
And any fixed rearrangement of the items takes only eight passes (Beneš's network, with exchanges only). So wiring is cheap from now on, and the question becomes: do O(d/log d) passes sort?

**2. After one pass, little is left to know.** By the 0-1 principle it is enough to sort zeros and ones. Let a butterfly of comparisons act on 2^k registers. Whatever the input was, the output is a *monotone* function of the k binary digits. There are 2^(2^k) inputs, but far fewer
monotone functions, about 2^(2^k·(log k)/√k) at most by a simple count. So a rearrangement chosen at random, once and for all, has a good chance to work well *for all inputs at the same time*.

**3. An approximate sorter in a constant number of passes.** Rearrange the output in this random way and let small groups run a butterfly again. If a group has a share q of zeros, one comparison splits it into two groups with shares q² and 2q − q². After a few rounds nearly every group consists almost only of zeros
or almost only of ones. The result: a constant number of passes splits the items into B parts, with B a fixed *power of d*, so that all but a tiny share of them, one over a power of B, is in the right part.

**4. A tree with B branches.** Ajtai, Komlós and Szemerédi sort with approximate halvers: the items move down a binary tree, and items that went wrong climb back up. Here the same is done with a tree in which each node has B children, so its height is d/log B, and log B is a constant times log d.
Every step of the tree is a constant number of passes, and O(d/log d) steps are enough. The invariant counts, for each level, the items that are in a node at distance k from the right one: they are fewer than a share B^(−9k−10) of what the node could hold.

**5. The end.** When only a small part of the tree is left, the invariant says that *no* item is further from its place than one block, for blocks of size n^(1−c). Then the blocks are sorted by the same method, all at the same time, and neighbouring blocks are merged. For the number of passes T(d) this gives

```math
T(d)\le T\bigl((1-c)\,d\bigr)+O\!\left(\frac{d}{\log d}\right),
```

so T(d) = O(d/log d), which is O(d²/log d) shuffles.

**6. The lower bound**, after Plaxton and Suel. Look for a large set of items of which no two ever meet in a box. Exchanging two such items would not change what the network does, so a network that sorts has no such pair.
One pass keeps a share of at least 1/(4d² + 2) of any such set: go through the d digits one by one, keep several classes of items that have not met, and at each digit pair the classes of the two halves so that few items meet one of their own class. So T passes can sort only if (4d² + 2)^T ≥ 2^d, which gives T ≥ d/(2 log₂ d + O(1)).

[`PROOF.md`](PROOF.md) says which file holds each step.

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this
repository on 31 December 2026 (`tools/check_lean.sh shuffle_sorting --trusted-ref main --require-sandbox`), printed:

```
ACCEPTED  slug=shuffle_sorting  result : Claim  (Claim as defined in conjectures/shuffle_sorting/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 71b51969203c4917   proof sha256: 30000169081caf45   files:Statement Bf Pass Benes Net Real Window Prob Count Polar Split Ends GadgetA Num NumB Bag Balance Step Dual Local Grow Phase Recur Shuf Low LowPass LowRec LowNet Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review
file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

## Is it new?

**Fairly sure.** No network of this kind with fewer than a constant times d² steps, and no claim of one, was found anywhere.

**What was searched**, on 31 December 2026, before the proof was written in Lean and again after it was finished:

- arXiv, zbMATH Open, OpenAlex and DataCite, by topic; works that cite the papers of Plaxton and Suel;
- GitHub, and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md), among them `1337isnot1337/solved-conjectures` and `hexagonmath.org`;
- general web searches.

**Who calls it open.** Plaxton and Suel (above); T. Suel's thesis ([TR-94-29](https://www.cs.utexas.edu/ftp/techreports/tr94-29.pdf), 1994) and the paper of Plaxton and Suel on shuffle-unshuffle networks (2000), which still give Batcher's network as the best one with shuffles only.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| A sorting network with about d²/2 steps | K. E. Batcher | 1968 |
| It can be run with perfect shuffles | H. S. Stone | 1971 |
| At least a constant times d²/log d steps are needed | C. G. Plaxton and T. Suel | 1992 |
| Sorting networks with O(log n) steps for free wiring, by a tree of approximate halvers | M. Ajtai, J. Komlós and E. Szemerédi; simplified by M. S. Paterson | 1983, 1990 |
| Every rearrangement in 2 log n − 1 levels of switches | V. E. Beneš | 1964 |
| Much shorter sorting networks when shuffles *and* unshuffles may be used | F. T. Leighton and C. G. Plaxton | 1990, 1994 |

The Lean proof does not take any of these results for granted: what it uses of them, and the lower bound, is proved in it.

**Not readable from the machines used here:** Knuth's book. What the exercise asks is taken from the papers above. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`Checks.lean`](Checks.lean): small tests of the definitions; not used in the proof.
- [`PROOF.md`](PROOF.md): an outline of the proof for a reader, with the file that holds each step.
- [`result.json`](result.json): the data for the front page.
