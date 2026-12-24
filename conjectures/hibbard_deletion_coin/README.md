# A coin toss keeps random search trees of order log n deep (conjecture of Eppinger, 1983)

**Theorem.** Put n random keys into an empty binary search tree. Then do any number of updates: delete a random key and insert a new random key, where a fair coin decides for each deletion between Hibbard's rule (the next larger key takes the place of the deleted one) and its mirror image (the next smaller key does).
The expected average depth of a key then lies between c·log n and C·log n, with constants 0 < c < C that hold for all n ≥ 2 and any number of updates.

**The whole theorem is checked in Lean.** Without the coin the depth grows to order √n ([proved here too](../hibbard_deletion/)). That the coin repairs this was a conjecture of Eppinger (1983), known only from experiments. The proof was found with Claude, which also wrote the Lean version.
**Not proved:** that the depth stays *below* that of a fresh random tree, the second half of his conjecture; taking turns in place of a coin; and the variant of Culberson and Munro (1990), which uses the coin only when both subtrees are nonempty.

**Read:** [map of the proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "A coin toss keeps random search trees of order log n deep", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/hibbard_deletion_coin>.

| | |
|---|---|
| Kind | Partial. The order of growth is settled for the version with a coin; the other parts of the conjecture stay open, see [what is not proved](#what-is-not-proved) |
| Outcome | Proved: with a fair coin for the side of each deletion, the expected average depth stays of order log n, after any number of random updates |
| Source | J. L. Eppinger, "An empirical study of insertion and deletion in binary search trees", [Communications of the ACM 26 (1983), 663–669](https://doi.org/10.1145/358172.358183) |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 9,500 lines of Lean in 35 files. See [machine check](#machine-check) |
| Review | A second Claude session, which wrote neither the statement nor the proof, compared the Lean statement with Eppinger's paper and recomputed the depths of the smallest trees in its own way. The proof itself was not read line by line: it is all in Lean |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A binary search tree keeps keys in order: smaller keys to the left of the root, larger keys to the right, and so on in each subtree. The cost of finding a key is its depth. If n keys arrive in random order, the average depth is only about 1.39·log₂ n.

Deleting a key is harder. If it has two subtrees, another key has to take its place. By the rule of Thomas Hibbard (1962), still taught today, this is always the next larger key. After many updates that makes trees lean to one side, and the average depth grows to order √n: see [the page on this rule](../hibbard_deletion/).

The obvious repair is to treat both sides alike: toss a coin, and take the next larger or the next smaller key. Jeffrey Eppinger tested this in 1983, by turns and at random, and found that the trees stay good, even a little better than fresh random trees. Courses on algorithms teach this repair, and some add that nobody has proved that it works.

**This page proves that it works**, up to constant factors: the average depth stays of order log n for ever, with a coin toss at every deletion. A computer experiment ([`code/simulate.cpp`](code/simulate.cpp)) with 3n² updates, averaged over the second half of them and over 1 to 200 runs, shows the difference:

| n | average depth before the updates | always the same side | a coin (this page) | a coin only if both subtrees are nonempty |
|---:|---:|---:|---:|---:|
| 100 | 6.5 | 6.4 | 5.8 | 5.7 |
| 400 | 9.2 | 10.2 | 8.0 | 8.1 |
| 1600 | 11.7 | 16.6 | 10.4 | 10.4 |
| 6400 | 14.1 | 28.4 | 12.4 | 12.9 |

### What is not proved

- *Better than a fresh tree.* In the table the depth with a coin even falls below the depth before the updates. The theorem says only that it is of the same order; the constants it gives are far from the truth.
- *A coin only if both subtrees are nonempty.* Textbooks often do this, and move the only subtree up if the other one is empty (last column). The proof here uses that the coin is tossed every time.
- *Taking turns* between the two sides in place of a coin.

## The statement as printed

Eppinger, in his conclusions (page 669), on deletions that treat both sides alike (the internal path length is the sum of the depths of all keys):

> However, experiments show that the symmetric deletion algorithm improves the balance of binary trees leaving the expected internal path length O(n log n); but with a smaller constant coefficient than the expected internal path length of a random binary tree. Because this is an empirical study, the above conclusions can only be conjectures.

He tested two versions of "symmetric deletion": taking turns, and a random choice. The theorem here settles the first half of the sentence, O(n log n), for the random choice.

Culberson and Munro (1990, page 311) recommend the choice "at random" or by turns "when both subtrees are nonempty": "This removes the asymmetry of the algorithm, and it would appear that no skewing of the tree should take place", which experiments tend "to confirm". This is the variant that the theorem does not cover.

S. Taylor and M. Durand, in the summary of their paper of 2003 ([zbMATH](https://zbmath.org/1965332)): "It is believed that updates using symmetric deletion do not cause search cost to deteriorate, but the evidence is all experimental."

Lecture notes call the matter open to this day. D. Mount, [CMSC 420, University of Maryland (2020), lecture 4](https://www.cs.umd.edu/class/fall2020/cmsc420-0201/Lects/lect04-bst.pdf), on the height: "It has been shown experimentally that this resolves the issue, but (to the best of my knowledge) it is not known whether the expected height of this
balanced version of deletion matches the expected height for the insertion-only case". [CS 62, Pomona College (2024), lecture 18](https://cs.pomona.edu/classes/cs62/archive/sp2024/lectures/Lecture18.pdf): "No one has proven that alternating between the predecessor and successor will fix this."

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there are constants c, C > 0 such that, for all n ≥ 2 and all T ≥ 0, the average depth after n random insertions and T random updates is at least c·log n and at most C·log n.

- **The trees** are Mathlib's binary trees (`BinaryTree ℕ`). Insertion and deletion are programs of a few lines each. *Hibbard's rule:* if the deleted key has no right subtree, its left subtree moves up; otherwise the smallest key of the right subtree takes its place. *The mirror image:* the same with left and right, smallest and largest exchanged.
- **The coin** is tossed anew in each update: both rules are equally likely, independently of everything else.
- **Random keys.** Only the order of the keys matters. So "random keys" means that all orders of the n + T keys are equally likely. This is the same as drawing them independently from any continuous distribution.
- **Random deletions.** In each update all n keys of the tree are equally likely to be deleted, independently of everything else.
- **Average depth** is the sum of the depths of the n keys divided by n, the root having depth 0, averaged over all orders, all choices and all coin tosses.
- **Any number of updates.** The same constants hold at every moment, from the first update on. Each update deletes first and then inserts; Eppinger inserts first. For the upper bound this makes no difference: his tree is the one here for n + 1 keys, one update fewer and one more deletion, and a deletion never moves a key down.
- The constants are not good: c = 1/5, and C is extremely large. So the theorem says how the depth grows, and not how large it is for a given n.
- The lower bound is easy: every binary tree with n keys has average depth at least of order log n. The upper bound is the theorem.

[`Examples.lean`](Examples.lean) runs these definitions on small trees, with both sides of the coin. It would fail if a definition were wrong there.

## Idea of the proof

**Stamps.** Give each key the time of its insertion. When a key is deleted, let the key that takes its place inherit the older of the two times. Then the tree always has the oldest stamp on top, in every subtree. So the key v lies above the key i exactly when v has the oldest stamp among all keys from i to v, and the sum of the depths is the
number of such pairs.

**Walkers.** An old stamp moves like a walker: when the key under it is deleted, it hops to the next key on the left or on the right, as the coin says. When a walker lands on another one, they stay together. This is a system of random walkers that merge when they meet. If each walker were an ordinary random walk, t rounds of n updates would leave walkers at
distances of order √t, the pairs whose stamp has an age between t and 4t rounds would be of order n in number, and there would be of order log n such age groups. That gives n·log n in all.

**What is hard.** The keys are new all the time, and the hops of a walker depend on its past, since it knows which places it has found empty. The way out is the same as for the [rule without the coin](../hibbard_deletion/): *given the walkers' paths, the other keys are independent, and each is uniform on a known set.* From this come four estimates.

1. **No drift.** With no knowledge of the other keys, a walker goes to both sides alike, by symmetry. What a walker learns on its way is forgotten when the keys are replaced. So its expected displacement stays below a constant, for ever.
2. **Speed.** In t rounds a walker moves a distance of order √t (in units of the mean distance between keys).
3. **Neighbours meet.** Two walkers that start next to each other are still apart after t rounds with a chance of at most order 1/√t.
4. **A third walker does not notice.** The bound for the speed of one walker stays true, with the extra factor 1/√t, when we only count the cases in which two others have not met.

**Count.** For each age group, estimate 3 gives the number of stamps of this age, and estimates 2 and 4 say that an older stamp is near, so that each of them has only of order √t keys below it on each side. This gives order n for each group. The stamps from the first n insertions are counted by the usual argument for random trees, 1 + 1/2 + ... + 1/n for each key.

More detail is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026 (`tools/check_lean.sh hibbard_deletion_coin --trusted-ref main --require-sandbox`, about four minutes), printed:

```
ACCEPTED  slug=hibbard_deletion_coin  result : Claim  (Claim as defined in conjectures/hibbard_deletion_coin/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 5a9ac86abd5dd645   proof sha256: 50a85554f564ad0a   files:Statement Trees Stamps Link Cav Search Hop Step Sym Drift Moments Speed Pair Jump Apart Spread Meet Chance Three Survive Weight Ready Count Begin SumKeys Reveal Cell Runs Order Next Window Ages Start Bounds Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is the review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what this page says is a judgement made by reading [`Statement.lean`](Statement.lean).

| Files | What they prove | `PROOF.md` |
|---|---|---|
| [`Trees.lean`](Trees.lean), [`Stamps.lean`](Stamps.lean), [`Link.lean`](Link.lean) | stamps in trees; depth as a number of pairs | section 1 |
| [`Order.lean`](Order.lean), [`Runs.lean`](Runs.lean), [`Next.lean`](Next.lean) | from random orders to keys on a fine grid; walkers there | section 1 |
| [`Cav.lean`](Cav.lean), [`Search.lean`](Search.lean), [`Hop.lean`](Hop.lean), [`Step.lean`](Step.lean), [`Moments.lean`](Moments.lean) | independent keys on known sets; one hop | section 2 |
| [`Sym.lean`](Sym.lean), [`Drift.lean`](Drift.lean), [`Speed.lean`](Speed.lean) | one walker: no drift, not too fast | section 3 |
| [`Pair.lean`](Pair.lean), [`Jump.lean`](Jump.lean), [`Apart.lean`](Apart.lean), [`Spread.lean`](Spread.lean), [`Meet.lean`](Meet.lean), [`Chance.lean`](Chance.lean) | two walkers meet | section 4 |
| [`Three.lean`](Three.lean), [`Survive.lean`](Survive.lean), [`Weight.lean`](Weight.lean), [`Ready.lean`](Ready.lean) | three walkers | section 4 |
| [`Count.lean`](Count.lean), [`Begin.lean`](Begin.lean), [`SumKeys.lean`](SumKeys.lean), [`Reveal.lean`](Reveal.lean), [`Cell.lean`](Cell.lean), [`Window.lean`](Window.lean), [`Ages.lean`](Ages.lean) | the pairs of one age group | section 5 |
| [`Start.lean`](Start.lean) | the stamps of the first n keys | section 6 |
| [`Bounds.lean`](Bounds.lean), [`Proof.lean`](Proof.lean) | bounds for every tree, small n, and `theorem result : Claim` | section 7 |
| [`Examples.lean`](Examples.lean) | small tests of the definitions; not used in the proof | |

## Is it new?

**Fairly sure.** No proof that a coin keeps the depth at order log n was found, for this version or for the variant.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The deletion rule; one random deletion from a random tree leaves a random tree | T. N. Hibbard, J. ACM 9 | 1962 |
| Deleting from both sides, by turns or at random; experiments: the trees stay good; the conjecture | J. L. Eppinger, Comm. ACM 26 | 1983 |
| Stamps as walkers ("tags") that hop and merge, for the rule without the coin; the variant with a coin only for two nonempty subtrees, experiments | J. Culberson and J. I. Munro, Algorithmica 5, 295–311 | 1990 |

Other ways to keep search trees good change more than the side of a deletion, for example the randomized search trees of Aragon and Seidel (1989) and of Martínez and Roura (1998), for which order log n is easy to prove.

**What was searched**, several times on 24 December 2026, the last time just before this page was published:

- the works that cite the papers of 1983, 1985, 1989, 1990 and 2010 (Panny) (OpenAlex, Semantic Scholar); arXiv, zbMATH Open, DataCite and Zenodo, by topic;
- GitHub (code, issues and repositories), and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md);
- general web searches.

**Not opened:** S. Taylor and M. Durand, "Emerging behavior as binary search trees are symmetrically updated" (Theoret. Comput. Sci. 297, 2003), known here by the summary quoted above; W. Panny, "Deletions in random binary search trees: a story of errors" (J. Statist. Plann. Inference, 2010); Culberson's thesis (1986); MathSciNet.
If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): a map of the proof for a reader.
- [`code/simulate.cpp`](code/simulate.cpp): long random updates of real trees.
- [`result.json`](result.json): the data for the front page.
