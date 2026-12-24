# Deleting from both sides makes random search trees shorter (Eppinger's conjecture on symmetric deletions, 1983)

**Theorem.** Put n random keys into an empty binary search tree. Then do T updates: delete a random key and insert a new random key. Let the next larger key and the next smaller key fill the gap by turns (Hibbard's rule and its mirror image), or let a fair coin choose each time. Then:
(a) the expected average depth of a key is at most C·log n, with one constant C for all n ≥ 2 and all T; (b) for all large n and all T ≥ n³ it is at most 94% of what it was before the first update, in the tree of n random keys. Part (a) also holds for the textbook rule, where an only subtree moves up.

**The whole theorem is checked in Lean.** This was known only from experiments. If it is always the next larger key, the depth grows to order √n ([proved here too](../hibbard_deletion/)). The proof was found with Claude, which also wrote the Lean version.
**Not proved:** part (b) for the textbook rule, and the exact percentage; tests show about 88%.

**Read:** [map of the proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "Deleting from both sides makes random search trees shorter (Eppinger's conjecture on symmetric deletions, 1983)", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/hibbard_deletion_coin>.

| | |
|---|---|
| Kind | Full: both halves of Eppinger's conjecture on symmetric deletions, for his own rule, by turns and with a coin. The first half, order n·log n for the sum of the depths, also for the textbook rule; this is the question in Culberson's thesis. See [what is not proved](#what-is-not-proved) |
| Outcome | Proved: with deletions from both sides, by turns or with a fair coin, the expected average depth stays of order log n for ever, and after n³ random updates it is smaller by a constant factor than in a fresh random tree |
| Source | J. L. Eppinger, "An empirical study of insertion and deletion in binary search trees", [Communications of the ACM 26 (1983), 663–669](https://doi.org/10.1145/358172.358183), page 669; and J. C. Culberson, "The effect of asymmetric deletions on binary search trees", [thesis, University of Waterloo, CS-86-15 (1986)](https://cs.uwaterloo.ca/research/tr/1986/CS-86-15.pdf), pages 88, 96 and 98 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 29,000 lines of Lean in 114 files. See [machine check](#machine-check) |
| Review | Other Claude sessions, which wrote neither the statement nor the proof, compared the Lean statement with the sources and recomputed the depths of the smallest trees in their own way. The proof itself was not read line by line: it is all in Lean |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A binary search tree keeps keys in order: smaller keys to the left of the root, larger keys to the right, and so on in each subtree. The cost of finding a key is its depth. If n keys arrive in random order, the average depth is only about 1.39·log₂ n.

Deleting a key is harder. If it has two subtrees, another key has to take its place. By the rule of Thomas Hibbard (1962), still taught today, this is always the next larger key. After many updates that makes trees lean to one side, and the average depth grows to order √n: see [the page on this rule](../hibbard_deletion/).

The obvious repair is to treat both sides alike: take the next larger and the next smaller key by turns, or toss a coin. Jeffrey Eppinger tested both in 1983 and found that the trees not only stay good: they become *better* than fresh random trees, by a constant factor. He could only conjecture it. Joseph Culberson found the same in 1986 for more rules, and wrote that it "has not yet been proven". Courses on algorithms teach this repair, and some add that nobody has proved that it works.

**This page proves both.** The average depth stays of order log n for ever, by turns and with a coin, for both usual rules: the side counts only for keys with two subtrees, as in the textbooks, or at every deletion, as in Eppinger's program. And for Eppinger's rule the trees become shorter than fresh ones: after n³ updates, at least 6% shorter if n is large. A computer experiment ([`code/simulate.cpp`](code/simulate.cpp)) with 3n² updates, averaged over the second half of them and over 1 to 200 runs, shows the difference:

| n | before the updates | always the same side | by turns, at every deletion | by turns, only for two subtrees | coin, at every deletion | coin, only for two subtrees |
|---:|---:|---:|---:|---:|---:|---:|
| 100 | 6.5 | 6.4 | 5.8 | 5.7 | 5.8 | 5.7 |
| 400 | 9.2 | 10.2 | 8.1 | 8.0 | 8.0 | 8.1 |
| 1600 | 11.7 | 16.6 | 10.5 | 10.5 | 10.4 | 10.4 |
| 6400 | 14.1 | 28.4 | 13.1 | 12.8 | 12.4 | 12.9 |

### What is not proved

- *The exact factor.* In tests the average depth settles at about 88% of that of a fresh tree. The theorem gives at most 94%.
- *How soon, and how large n must be.* The theorem needs n³ updates; in tests the depth has settled after n² or so. And n must be larger than some number that the proof does not make small.
- *The textbook rule* also gives shorter trees than fresh ones in tests, see the table. For this rule only order log n is proved here.
- *Turns that skip.* Here the side changes after every deletion, as when two programs, "left" and "right", are called alternately. For the textbook rule one could also change it only after a deletion that used it, of a key with two subtrees. That variant is not covered.

## The statement as printed

J. L. Eppinger, "An empirical study of insertion and deletion in binary search trees" ([Comm. ACM 26, 1983](https://doi.org/10.1145/358172.358183)), page 669, on deletions that treat both sides alike (the internal path length is the sum of the depths of all keys):

> However, experiments show that the symmetric deletion algorithm improves the balance of binary trees leaving the expected internal path length Θ(n log n); but with a *smaller* constant coefficient than the expected internal path length of a random binary tree. Because this is an empirical study, the above conclusions can only be conjectures. [...] There is no proof that the asymptotic value of IPL<sub>n,i</sub> is less than I<sub>n</sub> when performing random insertions and symmetric deletions

His main version takes turns (page 664): "Alternately choose the successor and predecessor (so that half the time the RightDelete routine is called and half the time a suitably modified version of this routine, LeftDelete, is called)"; the other one is random. The theorem proves both halves of his sentence, for both versions and large n. (IPL<sub>n,i</sub> is the expected sum of the depths after i updates, and I<sub>n</sub> that of a fresh random tree.) "The above conclusions" include one more guess, n·log³ n for deletions always from the same side; that one is wrong, the order is n·√n, as [the other page](../hibbard_deletion/) shows.

J. C. Culberson, "The effect of asymmetric deletions on binary search trees" ([thesis, University of Waterloo, 1986](https://cs.uwaterloo.ca/research/tr/1986/CS-86-15.pdf)), page 88, asks about more than one rule:

> Empirically Eppinger [7] and Culberson [5] found that alternating between left and right versions of the Hibbard or Knuth algorithms resulted in O(NlogN) internal path length. The intuition behind this is discussed in section 4.5, but the result has not yet been proven.

And on the versions that decide "randomly" (page 96):

> However, to date there is no theory that proves that the trees do not eventually degenerate.

The theorem proves both, for both algorithms: Hibbard's, and Knuth's, which is the textbook rule. On page 98 he adds that an analysis showing that the depth is even *reduced* "would be of great theoretical and even practical interest, in large part because it would be a positive result". Part (b) of the theorem shows this for the symmetric version of Hibbard's algorithm.

Culberson and Munro (1990, page 311) recommend the choice "at random" or by turns "when both subtrees are nonempty": "This removes the asymmetry of the algorithm, and it would appear that no skewing of the tree should take place", which experiments tend "to confirm". This is the textbook rule of the theorem, with a coin; for "simply alternate" see [what is not proved](#what-is-not-proved).

Culberson and P. A. Evans, "Asymmetry in binary search tree update algorithms" ([University of Alberta, TR94-09, 1994](https://doi.org/10.7939/R3Z31NV6X)), page 2, on choosing at random between mirror versions of Hibbard's or Knuth's algorithm:

> Simulations show that [it] leads to trees with O(log n) depth, where the constant factor is actually improved over that of a tree generated by a random insertion sequence. However, no analysis has been presented confirming these observations.

The theorem has this O(log n), for the average depth, and the better constant for Hibbard's algorithm. (The report also tests rules of its own, which are not covered here.)

S. Taylor and M. Durand, in the summary of their paper of 2003 ([zbMATH](https://zbmath.org/1965332)): "It is believed that updates using symmetric deletion do not cause search cost to deteriorate, but the evidence is all experimental."

Lecture notes call the matter open to this day. D. Mount, [CMSC 420, University of Maryland (2020), lecture 4](https://www.cs.umd.edu/class/fall2020/cmsc420-0201/Lects/lect04-bst.pdf), on the height: "It has been shown experimentally that this resolves the issue, but (to the best of my knowledge) it is not known whether the expected height of this
balanced version of deletion matches the expected height for the insertion-only case". [CS 62, Pomona College (2024), lecture 18](https://cs.pomona.edu/classes/cs62/archive/sp2024/lectures/Lecture18.pdf): "No one has proven that alternating between the predecessor and successor will fix this."

A programming lab at Berkeley ([CS 61B, 2019](https://sp19.datastructur.es/materials/clab/clab7/clab7)) lets students see that the average depth goes to "88% of the starting depth", and says about this number: "This remains an open problem in computer science." The theorem proves that the depth goes down, but not that it goes to 88%.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> (`StaysShallow`) there are constants c, C > 0 such that, for both rules, all n ≥ 2 and all T ≥ 0, the average depth after n random insertions and T random updates is at least c·log n and at most C·log n: for every row of sides that take turns, and for sides chosen by fair coins;
>
> (`GetsShorter`) there is a number N such that, for the rule where the side counts at every deletion, all n ≥ N and all T ≥ n³, the average depth after T updates is at most 0.94 times the average depth after 0 updates: for every row of sides that take turns, and for sides chosen by fair coins.

- **A fresh tree** is the tree after 0 updates: n keys inserted in random order. Its average depth is 2·log n (natural logarithm) up to a constant.
- **The trees** are Mathlib's binary trees (`BinaryTree ℕ`). Insertion and deletion are programs of a few lines each.
- **The textbook rule** (`textbookJoin`): if one subtree of the deleted key is empty, the other one moves up. If there are two, the side decides between the smallest key of the right subtree and the largest key of the left one. This is Knuth's algorithm and its mirror image, and the rule of Culberson and Munro (1990).
- **The side counts at every deletion** (`fullJoin`): it decides between Hibbard's rule and its mirror image. *Hibbard's rule:* if there is no right subtree, the left one moves up; otherwise the smallest key of the right subtree takes the place. *The mirror image:* the same with left and right, smallest and largest exchanged. This is Eppinger's rule.
- **Turns** (`side (t + 1) = !side t`): each deletion uses the side that the one before did not use; the first side may be left or right.
- **The coin** (`averageDepthCoin`) is tossed anew in each update: both sides are equally likely, independently of everything else.
- **Random keys.** Only the order of the keys matters. So "random keys" means that all orders of the n + T keys are equally likely. This is the same as drawing them independently from any continuous distribution.
- **Random deletions.** In each update all n keys of the tree are equally likely to be deleted, independently of everything else.
- **Average depth** is the sum of the depths of the n keys divided by n, the root having depth 0, averaged over all orders and all choices, and with a coin over all tosses.
- **Any number of updates.** The same constants hold at every moment, from the first update on. Each update deletes first and then inserts; Eppinger inserts first. For the upper bound this makes no difference: his tree is the one here for n + 1 keys, one update fewer and one more deletion, and a deletion never moves a key down. (In `GetsShorter` this gives at most 94.1% for large n. This remark is not in Lean.)
- The constants c = 1/5 and C, which is extremely large, are not good, and N is not either. So for a given small n the theorem says little.
- The lower bound is easy: every binary tree with n keys has average depth at least of order log n. The upper bound is the theorem.

[`Examples.lean`](Examples.lean) runs these definitions on small trees, with both sides. It would fail if a definition were wrong there.

## Idea of the proof

**Stamps.** Give each key the time of its insertion. When a key is deleted, let the key that takes its place inherit the older of the two times. Then the tree always has the oldest stamp on top, in every subtree. So the key v lies above the key i exactly when v has the oldest stamp among all keys from i to v, and the sum of the depths is the
number of such pairs.

**Walkers.** An old stamp moves like a walker: when the key under it is deleted, it hops to the next key on the side of this deletion. When a walker lands on another one, they stay together. This is a system of random walkers that merge when they meet. If each walker were an ordinary random walk, t rounds of n updates would leave walkers at
distances of order √t, the pairs whose stamp has an age between t and 4t rounds would be of order n in number, and there would be of order log n such age groups. That gives n·log n in all.

**What is hard.** The keys are new all the time, and the hops of a walker depend on its past, since it knows which places it has found empty. The way out is the same as for the [rule that always takes the next larger key](../hibbard_deletion/): *given the walkers' paths, the other keys are independent, and each is uniform on a known set.* From this come four estimates.

1. **No drift.** With no knowledge of the other keys, a walker goes to both sides alike, by symmetry (nearly so, if the sides take turns). What a walker learns on its way is forgotten when the keys are replaced. So its expected displacement stays below a constant, for ever.
2. **Speed.** In t rounds a walker moves a distance of order √t (in units of the mean distance between keys).
3. **Neighbours meet.** Two walkers that start next to each other are still apart after t rounds with a chance of at most order 1/√t.
4. **A third walker does not notice.** The bound for the speed of one walker stays true, with the extra factor 1/√t, when we only count the cases in which two others have not met.

**Turns and coins in one proof.** Let each deletion go to the right with a chance p, and the next one with the chance 1 − p. A fair coin is p = 1/2, and taking turns is p = 1 or p = 0. All estimates hold with the same constants for every p. Some steps ask that a walker can hop to a certain side; when the sides take turns this may be impossible in this update, but then it is possible in the next one.
So one looks at two updates at a time. And the mirror image of the process is the process with the other side first, which for estimate 1 is good enough, because one update moves a walker only by about 1/n on average.

**Count for order log n, when the side counts at every deletion.** For each age group, estimate 3 gives the number of stamps of this age, and estimates 2 and 4 say that an older stamp is near, so that each of them has only of order √t keys below it on each side. This gives order n for each group. The stamps from the first n insertions are counted by the usual argument for random trees, 1 + 1/2 + ... + 1/n for each key.

**The textbook rule.** Now a stamp disappears when its key is deleted and one of the two neighbours has an older stamp, because then one subtree is empty. The stamps that survive have still moved like fair walkers. But an older stamp that should be near may be gone, and its place is taken by the next older one. To follow that,
use *two* walkers side by side. They move by fair hops, except when they are neighbours and one of them would have to pass the other: then the pair moves on by one key. One such pair on each side encloses an old stamp for as long as there is one. Only the contacts of the two push the pair away, and in t rounds there are at most of order √t contacts.
So the pair stays within a distance of order √t, estimate 4 holds for it too, and the count is as before. The stamps of the first n insertions need a new argument, because the usual one breaks when stamps disappear: the count is done apart for the stamps 1, 2 to 3, 4 to 7, and so on, which makes log₂ n groups again.

**Shorter than a fresh tree.** Here the count needs the right constant, not only the right order. Only the keys v that were inserted in the last d·n³ updates matter, for a small d; all others together have only of order n pairs. When v is inserted, it has two neighbours a < v < b, both with older stamps. Follow the three walkers that start at these keys. As long as they have not met, the keys below v are those
between the walkers of a and b. Let X and Y be the distances from a to v and from v to b, in units of the mean distance between keys, and Z = X + Y. So Z is the number of keys below v, on average and up to a constant.

- *A quantity that is never negative.* G = XYZ/4 − X²Y²/Z is at least 0, and it is 0 when v meets a or b. In each update its mean falls by a multiple of (Z − 5·XY/Z + X²Y²/Z³)/n. It is bounded at the start, so in total it cannot fall by more than that: added up over all v, the sum of Z is at most 5 times the sum of XY/Z, up to small errors.
- *A count of logarithms.* The arcs from a to b lie one inside the other or apart, like the subtrees of a tree. Cutting an arc of length Z into X and Y gains X·log(Z/X) + Y·log(Z/Y), which is at least (8/3)·XY/Z. All gains together are at most n·log n, up to order n.

So the sum of all Z, which is the sum of the depths up to order n, is at most 5 · (3/8) = 15/8 times n·log n, up to small errors. In a fresh tree it is 2·n·log n. The rest of the work is to make the walkers real: their hops are neither independent nor alike. G is therefore taken at the *expected later places* of the walkers, which have no drift at all, and walkers that are far apart hardly notice each other.
The keys near the left and right end of the tree, which have no older neighbour on one side, need a count of their own.

More detail is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026 (`tools/check_lean.sh hibbard_deletion_coin --trusted-ref main --require-sandbox`, about 16 minutes), printed:

```
ACCEPTED  slug=hibbard_deletion_coin  result : Claim  (Claim as defined in conjectures/hibbard_deletion_coin/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 42f9929822dece0b   proof sha256: 3831e2fbe1b40004   files:Statement Gain Arcs Taylor Cav Search Hop Way Step Sym Moments Drift Rule After Ops Two Decay Speed Pair Jump Apart Spread Twice Meet Chance Three Survive Kill First Contact Gap2 Alive Alive2 Occup Var Mean Shift Small Unif Unif2 Far Far2 Far3 Keep Osc HopSep Cross Life Lyap Near Near2 Step3 Dead Err Main1 Grow Sums Sums2 Circle Big Weight Ready Count Begin SumKeys Reveal Birth Trees Stamps StampsT Link Cell Runs Order Next Mirror Arcs2 Window Ages Fw KeyNum Total Split FarL Spine Chain Chain2 Chain3 Stay Weigh Stay2 Comp Four Count4 Far4 Reveal4 Cell4 Pairs PairRun Sparse SparseFar SparseSum Envelope CountS AgesT FirstT Start Bounds Upper SpineAv Recent Fresh Sharp Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is the review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what this page says is a judgement made by reading [`Statement.lean`](Statement.lean).

| Files | What they prove | `PROOF.md` |
|---|---|---|
| [`Trees.lean`](Trees.lean), [`Stamps.lean`](Stamps.lean), [`StampsT.lean`](StampsT.lean), [`Link.lean`](Link.lean) | stamps in trees, for both rules; depth as a number of pairs | sections 1 and 8 |
| [`Order.lean`](Order.lean), [`Runs.lean`](Runs.lean), [`Next.lean`](Next.lean) | from random orders to keys on a fine grid; walkers there | section 1 |
| [`Cav.lean`](Cav.lean), [`Search.lean`](Search.lean), [`Hop.lean`](Hop.lean), [`Step.lean`](Step.lean), [`Moments.lean`](Moments.lean) | independent keys on known sets; one hop | section 2 |
| [`Way.lean`](Way.lean) | the side of an update: a chance p, then 1 − p | section 0 |
| [`Sym.lean`](Sym.lean), [`Drift.lean`](Drift.lean), [`Speed.lean`](Speed.lean) | one walker: no drift, not too fast | section 3 |
| [`Pair.lean`](Pair.lean), [`Jump.lean`](Jump.lean), [`Apart.lean`](Apart.lean), [`Spread.lean`](Spread.lean), [`Twice.lean`](Twice.lean), [`Meet.lean`](Meet.lean), [`Chance.lean`](Chance.lean) | two walkers meet | section 4 |
| [`Three.lean`](Three.lean), [`Survive.lean`](Survive.lean), [`Weight.lean`](Weight.lean), [`Ready.lean`](Ready.lean) | three walkers | section 4 |
| [`Count.lean`](Count.lean), [`Begin.lean`](Begin.lean), [`SumKeys.lean`](SumKeys.lean), [`Reveal.lean`](Reveal.lean), [`Cell.lean`](Cell.lean), [`Window.lean`](Window.lean), [`Ages.lean`](Ages.lean) | the pairs of one age group | section 5 |
| [`Start.lean`](Start.lean) | the stamps of the first n keys | section 6 |
| [`Rule.lean`](Rule.lean), [`After.lean`](After.lean), [`Ops.lean`](Ops.lean), [`Two.lean`](Two.lean), [`Kill.lean`](Kill.lean) | the pair of walkers for the textbook rule; one update | section 8 |
| [`Pairs.lean`](Pairs.lean), [`PairRun.lean`](PairRun.lean), [`Envelope.lean`](Envelope.lean) | two pairs enclose an old stamp | section 8 |
| [`Decay.lean`](Decay.lean), [`First.lean`](First.lean), [`Contact.lean`](Contact.lean), [`Gap2.lean`](Gap2.lean), [`Alive.lean`](Alive.lean), [`Alive2.lean`](Alive2.lean), [`Occup.lean`](Occup.lean) | the number of contacts | section 8 |
| [`Var.lean`](Var.lean), [`Chain.lean`](Chain.lean), [`Chain2.lean`](Chain2.lean), [`Chain3.lean`](Chain3.lean), [`Stay.lean`](Stay.lean), [`Weigh.lean`](Weigh.lean), [`Stay2.lean`](Stay2.lean) | the pair stays near its start | section 8 |
| [`Comp.lean`](Comp.lean), [`Four.lean`](Four.lean), [`Count4.lean`](Count4.lean), [`Far4.lean`](Far4.lean), [`Reveal4.lean`](Reveal4.lean), [`Cell4.lean`](Cell4.lean), [`CountS.lean`](CountS.lean), [`AgesT.lean`](AgesT.lean) | four walkers, and the pairs of one age group | section 8 |
| [`Sparse.lean`](Sparse.lean), [`SparseFar.lean`](SparseFar.lean), [`SparseSum.lean`](SparseSum.lean), [`FirstT.lean`](FirstT.lean) | the first keys, for the textbook rule | section 8 |
| [`Mean.lean`](Mean.lean), [`Unif.lean`](Unif.lean), [`Unif2.lean`](Unif2.lean), [`Shift.lean`](Shift.lean), [`Grow.lean`](Grow.lean), [`Small.lean`](Small.lean) | the expected later place of a walker, and its variance | section 9 |
| [`Far.lean`](Far.lean), [`Far2.lean`](Far2.lean), [`Far3.lean`](Far3.lean), [`Keep.lean`](Keep.lean), [`Osc.lean`](Osc.lean), [`HopSep.lean`](HopSep.lean), [`Cross.lean`](Cross.lean) | walkers far apart hardly notice each other | section 9 |
| [`Taylor.lean`](Taylor.lean), [`Step3.lean`](Step3.lean), [`Dead.lean`](Dead.lean), [`Err.lean`](Err.lean), [`Main1.lean`](Main1.lean) | the quantity G, and what one update does to it | section 9 |
| [`Life.lean`](Life.lean), [`Lyap.lean`](Lyap.lean), [`Near.lean`](Near.lean), [`Near2.lean`](Near2.lean), [`Sums.lean`](Sums.lean), [`Sums2.lean`](Sums2.lean), [`Circle.lean`](Circle.lean), [`Big.lean`](Big.lean) | the sum over all ages, on a circle | section 9 |
| [`Birth.lean`](Birth.lean), [`Mirror.lean`](Mirror.lean), [`Fw.lean`](Fw.lean), [`KeyNum.lean`](KeyNum.lean), [`Gain.lean`](Gain.lean), [`Arcs.lean`](Arcs.lean), [`Arcs2.lean`](Arcs2.lean), [`Total.lean`](Total.lean) | new keys, and the count of logarithms | section 9 |
| [`Split.lean`](Split.lean), [`FarL.lean`](FarL.lean), [`Spine.lean`](Spine.lean), [`SpineAv.lean`](SpineAv.lean), [`Recent.lean`](Recent.lean) | from walkers to pairs in the tree; the ends of the tree | section 9 |
| [`Fresh.lean`](Fresh.lean), [`Sharp.lean`](Sharp.lean) | a fresh tree, and the comparison | section 9 |
| [`Bounds.lean`](Bounds.lean), [`Upper.lean`](Upper.lean), [`Proof.lean`](Proof.lean) | bounds for every tree, small n, and `theorem result : Claim` | sections 7 and 9 |
| [`Examples.lean`](Examples.lean) | small tests of the definitions; not used in the proof | |

## Is it new?

**Fairly sure.** No proof was found that taking turns or a coin keeps the depth at order log n, for either rule, or that it makes the trees shorter than fresh ones. Culberson's thesis of 1986, the paper of Culberson and Munro of 1990, the report of Culberson and Evans of 1994 and the paper of Taylor and Durand of 2003 all say that there are only experiments. One textbook (A. Drozdek, *Data Structures and Algorithms in C++*, 2013, section 6.6) says that "theoretical results obtained by J. Culberson" give order log n for deletions from both sides;
his thesis, written after his other paper on the subject (1985), says the opposite, as quoted [above](#the-statement-as-printed).

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The deletion rule; one random deletion from a random tree leaves a random tree | T. N. Hibbard, J. ACM 9 | 1962 |
| The textbook form of the rule: an only subtree moves up | D. E. Knuth, The Art of Computer Programming, volume 3 | 1973 |
| Deleting from both sides, by turns or at random; experiments: the trees stay good; the conjecture | J. L. Eppinger, Comm. ACM 26 | 1983 |
| Stamps as walkers ("tags") that hop and merge, for the rule that always takes the next larger key; both sides, also for the textbook rule, experiments and the question | J. Culberson, thesis; J. Culberson and J. I. Munro, Algorithmica 5, 295–311 | 1986, 1990 |

Other ways to keep search trees good change more than the side of a deletion, for example the randomized search trees of Aragon and Seidel (1989) and of Martínez and Roura (1998), for which order log n is easy to prove.

**What was searched**, several times on 24 December 2026, the last time just before this page was published:

- the works that cite the papers of 1983, 1985, 1989, 1990 and 2010 (Panny) (OpenAlex, Semantic Scholar); arXiv, zbMATH Open, DataCite and Zenodo, by topic;
- GitHub (code, issues and repositories), and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md);
- general web searches.

**Not opened:** S. Taylor and M. Durand, "Emerging behavior as binary search trees are symmetrically updated" (Theoret. Comput. Sci. 297, 2003), known here by the summary quoted above; W. Panny, "Deletions in random binary search trees: a story of errors" (J. Statist. Plann. Inference, 2010); the full text of Culberson's paper of 1985 (its abstract speaks only of the rules that always use the same side); MathSciNet.
If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): a map of the proof for a reader.
- [`code/simulate.cpp`](code/simulate.cpp): long random updates of real trees.
- [`result.json`](result.json): the data for the front page.
