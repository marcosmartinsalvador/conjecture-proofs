# Deleting from both sides keeps random search trees of order log n deep (left open in Culberson's thesis, 1986)

**Theorem.** Put n random keys into an empty binary search tree. Then do any number of updates: delete a random key and insert a new random key. If the deletions take turns, so that the next larger key and the next smaller key fill the gap alternately, or if a fair coin chooses between the two each time,
the expected average depth of a key lies between c·log n and C·log n, with constants 0 < c < C that hold for all n ≥ 2 and any number of updates. This holds for Hibbard's rule with its mirror image, and for the textbook rule, where an only subtree moves up.

**The whole theorem is checked in Lean.** If it is always the next larger key, the depth grows to order √n ([proved here too](../hibbard_deletion/)). That both sides together repair this was known only from experiments (Eppinger 1983, Culberson 1986). The proof was found with Claude, which also wrote the Lean version.
**Not proved:** that the depth stays *below* that of a fresh random tree, the sharper half of Eppinger's conjecture.

**Read:** [map of the proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "Deleting from both sides keeps random search trees of order log n deep", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/hibbard_deletion_coin>.

| | |
|---|---|
| Kind | Full, for the question as Culberson's thesis prints it: order n·log n for the sum of the depths, for both algorithms. Eppinger's sharper conjecture, a smaller constant than for a fresh random tree, stays open, see [what is not proved](#what-is-not-proved) |
| Outcome | Proved: with deletions that take turns between the two sides, or with a fair coin for each, the expected average depth stays of order log n, after any number of random updates; for Hibbard's rule and for the textbook rule |
| Source | J. C. Culberson, "The effect of asymmetric deletions on binary search trees", [thesis, University of Waterloo, CS-86-15 (1986)](https://cs.uwaterloo.ca/research/tr/1986/CS-86-15.pdf), pages 88 and 96; and J. L. Eppinger, "An empirical study of insertion and deletion in binary search trees", [Communications of the ACM 26 (1983), 663–669](https://doi.org/10.1145/358172.358183) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 19,000 lines of Lean in 74 files. See [machine check](#machine-check) |
| Review | Other Claude sessions, which wrote neither the statement nor the proof, compared the Lean statement with the sources and recomputed the depths of the smallest trees in their own way. The proof itself was not read line by line: it is all in Lean |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A binary search tree keeps keys in order: smaller keys to the left of the root, larger keys to the right, and so on in each subtree. The cost of finding a key is its depth. If n keys arrive in random order, the average depth is only about 1.39·log₂ n.

Deleting a key is harder. If it has two subtrees, another key has to take its place. By the rule of Thomas Hibbard (1962), still taught today, this is always the next larger key. After many updates that makes trees lean to one side, and the average depth grows to order √n: see [the page on this rule](../hibbard_deletion/).

The obvious repair is to treat both sides alike: take the next larger and the next smaller key by turns, or toss a coin. Jeffrey Eppinger tested both in 1983 and found that the trees stay good, even a little better than fresh random trees. Joseph Culberson found the same in 1986 for more rules, and wrote that it "has not yet been proven". Courses on algorithms teach this repair, and some add that nobody has proved that it works.

**This page proves that it works**, up to constant factors: the average depth stays of order log n for ever. It does so by turns and with a coin, and for both usual rules: the side counts only for keys with two subtrees, as in the textbooks, or at every deletion, as in Eppinger's program. A computer experiment ([`code/simulate.cpp`](code/simulate.cpp)) with 3n² updates, averaged over the second half of them and over 1 to 200 runs, shows the difference:

| n | before the updates | always the same side | by turns, at every deletion | by turns, only for two subtrees | coin, at every deletion | coin, only for two subtrees |
|---:|---:|---:|---:|---:|---:|---:|
| 100 | 6.5 | 6.4 | 5.8 | 5.7 | 5.8 | 5.7 |
| 400 | 9.2 | 10.2 | 8.1 | 8.0 | 8.0 | 8.1 |
| 1600 | 11.7 | 16.6 | 10.5 | 10.5 | 10.4 | 10.4 |
| 6400 | 14.1 | 28.4 | 13.1 | 12.8 | 12.4 | 12.9 |

### What is not proved

- *Better than a fresh tree.* In the table the depth with both sides even falls below the depth before the updates. The theorem says only that it is of the same order; the constants it gives are far from the truth.
- *Turns that skip.* Here the side changes after every deletion, as when two programs, "left" and "right", are called alternately. For the textbook rule one could also change it only after a deletion that used it, of a key with two subtrees. That variant is not covered.

## The statement as printed

J. C. Culberson, "The effect of asymmetric deletions on binary search trees" ([thesis, University of Waterloo, 1986](https://cs.uwaterloo.ca/research/tr/1986/CS-86-15.pdf)), page 88 (the internal path length is the sum of the depths of all keys):

> Empirically Eppinger [7] and Culberson [5] found that alternating between left and right versions of the Hibbard or Knuth algorithms resulted in O(NlogN) internal path length. The intuition behind this is discussed in section 4.5, but the result has not yet been proven.

And on the versions that decide "randomly" (page 96):

> However, to date there is no theory that proves that the trees do not eventually degenerate.

The theorem proves both, for both algorithms: Hibbard's, and Knuth's, which is the textbook rule. On page 98 he adds that an analysis showing that the depth is even *reduced* "would be of great theoretical and even practical interest, in large part because it would be a positive result". That part stays open.

The experiments began with Eppinger, whose conclusion (page 669) is on deletions that treat both sides alike:

> However, experiments show that the symmetric deletion algorithm improves the balance of binary trees leaving the expected internal path length O(n log n); but with a smaller constant coefficient than the expected internal path length of a random binary tree. Because this is an empirical study, the above conclusions can only be conjectures.

His main version takes turns (page 664): "Alternately choose the successor and predecessor (so that half the time the RightDelete routine is called and half the time a suitably modified version of this routine, LeftDelete, is called)"; the other one is random. The theorem settles the first half of his sentence, O(n log n), for both.

Culberson and Munro (1990, page 311) recommend the choice "at random" or by turns "when both subtrees are nonempty": "This removes the asymmetry of the algorithm, and it would appear that no skewing of the tree should take place", which experiments tend "to confirm". This is the textbook rule of the theorem, with a coin; for "simply alternate" see [what is not proved](#what-is-not-proved).

Culberson and P. A. Evans, "Asymmetry in binary search tree update algorithms" ([University of Alberta, TR94-09, 1994](https://doi.org/10.7939/R3Z31NV6X)), page 2, on choosing at random between mirror versions of Hibbard's or Knuth's algorithm:

> Simulations show that [it] leads to trees with O(log n) depth, where the constant factor is actually improved over that of a tree generated by a random insertion sequence. However, no analysis has been presented confirming these observations.

The theorem is this O(log n), for the average depth. (The report also tests rules of its own, which are not covered here.)

S. Taylor and M. Durand, in the summary of their paper of 2003 ([zbMATH](https://zbmath.org/1965332)): "It is believed that updates using symmetric deletion do not cause search cost to deteriorate, but the evidence is all experimental."

Lecture notes call the matter open to this day. D. Mount, [CMSC 420, University of Maryland (2020), lecture 4](https://www.cs.umd.edu/class/fall2020/cmsc420-0201/Lects/lect04-bst.pdf), on the height: "It has been shown experimentally that this resolves the issue, but (to the best of my knowledge) it is not known whether the expected height of this
balanced version of deletion matches the expected height for the insertion-only case". [CS 62, Pomona College (2024), lecture 18](https://cs.pomona.edu/classes/cs62/archive/sp2024/lectures/Lecture18.pdf): "No one has proven that alternating between the predecessor and successor will fix this."

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there are constants c, C > 0 such that, for both rules, all n ≥ 2 and all T ≥ 0, the average depth after n random insertions and T random updates is at least c·log n and at most C·log n: for every row of sides that take turns, and for sides chosen by fair coins.

- **The trees** are Mathlib's binary trees (`BinaryTree ℕ`). Insertion and deletion are programs of a few lines each.
- **The textbook rule** (`textbookJoin`): if one subtree of the deleted key is empty, the other one moves up. If there are two, the side decides between the smallest key of the right subtree and the largest key of the left one. This is Knuth's algorithm and its mirror image, and the rule of Culberson and Munro (1990).
- **The side counts at every deletion** (`fullJoin`): it decides between Hibbard's rule and its mirror image. *Hibbard's rule:* if there is no right subtree, the left one moves up; otherwise the smallest key of the right subtree takes the place. *The mirror image:* the same with left and right, smallest and largest exchanged. This is Eppinger's rule.
- **Turns** (`side (t + 1) = !side t`): each deletion uses the side that the one before did not use; the first side may be left or right.
- **The coin** (`averageDepthCoin`) is tossed anew in each update: both sides are equally likely, independently of everything else.
- **Random keys.** Only the order of the keys matters. So "random keys" means that all orders of the n + T keys are equally likely. This is the same as drawing them independently from any continuous distribution.
- **Random deletions.** In each update all n keys of the tree are equally likely to be deleted, independently of everything else.
- **Average depth** is the sum of the depths of the n keys divided by n, the root having depth 0, averaged over all orders and all choices, and with a coin over all tosses.
- **Any number of updates.** The same constants hold at every moment, from the first update on. Each update deletes first and then inserts; Eppinger inserts first. For the upper bound this makes no difference: his tree is the one here for n + 1 keys, one update fewer and one more deletion, and a deletion never moves a key down.
- The constants are not good: c = 1/5, and C is extremely large. So the theorem says how the depth grows, and not how large it is for a given n.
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

**Count, when the side counts at every deletion.** For each age group, estimate 3 gives the number of stamps of this age, and estimates 2 and 4 say that an older stamp is near, so that each of them has only of order √t keys below it on each side. This gives order n for each group. The stamps from the first n insertions are counted by the usual argument for random trees, 1 + 1/2 + ... + 1/n for each key.

**The textbook rule.** Now a stamp disappears when its key is deleted and one of the two neighbours has an older stamp, because then one subtree is empty. The stamps that survive have still moved like fair walkers. But an older stamp that should be near may be gone, and its place is taken by the next older one. To follow that,
use *two* walkers side by side. They move by fair hops, except when they are neighbours and one of them would have to pass the other: then the pair moves on by one key. One such pair on each side encloses an old stamp for as long as there is one. Only the contacts of the two push the pair away, and in t rounds there are at most of order √t contacts.
So the pair stays within a distance of order √t, estimate 4 holds for it too, and the count is as before. The stamps of the first n insertions need a new argument, because the usual one breaks when stamps disappear: the count is done apart for the stamps 1, 2 to 3, 4 to 7, and so on, which makes log₂ n groups again.

More detail is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026 (`tools/check_lean.sh hibbard_deletion_coin --trusted-ref main --require-sandbox`, about 9 minutes), printed:

```
ACCEPTED  slug=hibbard_deletion_coin  result : Claim  (Claim as defined in conjectures/hibbard_deletion_coin/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 81ed3b1882fd94f4   proof sha256: 70863f7d6908bd58   files:Statement Trees Stamps StampsT Link Cav Search Hop Way Step Sym Moments Drift Speed Pair Jump Apart Spread Twice Meet Chance Three Survive Weight Ready Count Begin SumKeys Reveal Cell Runs Order Next Window Ages Rule After Ops Two Decay Kill First Contact Gap2 Alive Alive2 Occup Var Chain Chain2 Chain3 Stay Weigh Stay2 Comp Four Count4 Far4 Reveal4 Cell4 Pairs PairRun Sparse SparseFar SparseSum Envelope CountS AgesT FirstT Start Bounds Upper Proof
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
| [`Bounds.lean`](Bounds.lean), [`Upper.lean`](Upper.lean), [`Proof.lean`](Proof.lean) | bounds for every tree, small n, and `theorem result : Claim` | section 7 |
| [`Examples.lean`](Examples.lean) | small tests of the definitions; not used in the proof | |

## Is it new?

**Fairly sure.** No proof that taking turns or a coin keeps the depth at order log n was found, for either rule. Culberson's thesis of 1986, the paper of Culberson and Munro of 1990, the report of Culberson and Evans of 1994 and the paper of Taylor and Durand of 2003 all say that there are only experiments. One textbook (A. Drozdek, *Data Structures and Algorithms in C++*, 2013, section 6.6) says that "theoretical results obtained by J. Culberson" give order log n for deletions from both sides;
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
