# Hibbard's deletion makes random search trees √n deep (conjecture of Culberson and Munro, 1990)

**Theorem.** Put n random keys into an empty binary search tree. Then do T ≥ n² updates: delete a random key by Hibbard's rule and insert a new random key. The expected average depth of a key then lies
between c√n and C√n, with constants 0 < c < C that hold for all n ≥ 2 and T ≥ n². The same is true for the rule in most textbooks, which also moves the right subtree up when the left one is empty.

**The whole theorem is checked in Lean.** Before the updates the depth is only of order log n. Culberson and Munro proved order √n in 1990 when each update puts back the key it deleted, and expected it for new random keys.
For new keys Culberson had claimed it in 1985, but the paper of 1990 says that this proof assumes something that is not quite true. The proof was found with Claude, which also wrote the Lean version. Taking the next larger and the next smaller key by turns, or tossing a coin, repairs this: then the depth stays of [order log n](../hibbard_deletion_coin/).

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "Hibbard's deletion makes random search trees √n deep", conjecture-proofs, 24 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/hibbard_deletion>.

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved: after n² or more random updates the expected average depth is of order √n, for Hibbard's rule and for the textbook rule |
| Source | J. Culberson and J. I. Munro, "Analysis of the standard deletion algorithms in exact fit domain binary search trees", [Algorithmica 5 (1990), 295–311](https://doi.org/10.1007/BF01840390), pages 296 and 310 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 6,600 lines of Lean in 23 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (24 December 2026). It says what the source says |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A binary search tree keeps keys in order: smaller keys to the left of the root, larger keys to the right, and so on in each subtree. To find a key one walks down from the root, so the cost is the depth of the key. If n keys arrive in random order, the
average depth is only about 1.39·log₂ n. That is why this simple structure, with no balancing at all, is taught in every course on algorithms.

Deleting a key is harder than inserting one: if it has two subtrees, something has to take its place. In 1962 Thomas Hibbard proposed the rule that is still taught: **the next larger key takes its place**. Hibbard also showed that one such deletion leaves a random tree
random. But this fails as soon as another key is inserted (Knott, 1975). For small trees the rule even seemed to make the trees better. Then long experiments (Eppinger, 1983; Culberson, 1984) showed the opposite: if deletions and insertions go on for a long time, large trees slowly get
worse and lean to the left. How much worse? Eppinger guessed log³ n; Culberson and Munro, √n, which is much more when n is large. The lecture slides of R. Sedgewick and K. Wayne's textbook *Algorithms* call it a ["surprising consequence"](https://algs4.cs.princeton.edu/lectures/keynote/32BinarySearchTrees.pdf) that the trees are not random and an operation costs √n,
and they call a simple and efficient way to delete a longstanding open problem.

**This page proves that √n is right**, up to constant factors, for new random keys and for both forms of the rule. A computer experiment ([`code/simulate.cpp`](code/simulate.cpp)) with 3n² updates, averaged over the second half of them and over 3 to 200 runs, shows the effect:

| n | average depth before the updates | Hibbard's rule, after long updates | textbook rule | Hibbard's rule, divided by √n |
|---:|---:|---:|---:|---:|
| 100 | 6.5 | 6.4 | 6.3 | 0.64 |
| 400 | 9.2 | 10.3 | 10.2 | 0.51 |
| 1600 | 11.7 | 16.8 | 16.7 | 0.42 |
| 6400 | 14.5 | 29.1 | 29.0 | 0.36 |

At these sizes the share of log n is still large, so the last column has not settled yet.

A better rule is not the subject of this page. The natural candidate, already in the papers of 1983 and 1990, is to take the next larger and the next smaller key by turns, or to toss a coin. This keeps the depth at order log n: [proved here](../hibbard_deletion_coin/), whether the side counts at every deletion or only for keys with two subtrees. When it counts at every deletion, the trees even become shorter than fresh random ones.

## The statement as printed

J. Culberson and J. I. Munro, page 296, just after they announce Θ(N^(1/2)) for the case in which the deleted value is inserted again:

> The results of extensive simulations strongly supported the conjecture that this bound also applies to binary search trees wherein the insertion values are drawn at random from some domain.

And in the conclusion, page 310, where IPL (internal path length) is the sum of the depths of all keys, so that Θ(N^(3/2)) is an average depth of order N^(1/2):

> We have shown that a restricted form of binary search trees develop an average IPL of Θ(N^(3/2)) when subjected to a sufficiently long sequence of updates using the Hibbard deletion algorithm and standard leaf insertion. We have also shown that for these trees the improved algorithm given by Knuth has similar asymptotic behavior. We believe these
> results also apply to the more usual model wherein the keys to be inserted during the updating process are drawn at random.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there are constants c, C > 0 such that, for each of the two rules, for all n ≥ 2 and all T ≥ n², the average depth after n random insertions and T random updates is at least c√n and at most C√n.

- **The trees** are Mathlib's binary trees (`BinaryTree ℕ`). **The insertion and the two rules** are programs of a few lines each. *Hibbard's rule:* if the deleted key has no right subtree, its left subtree moves up; otherwise the smallest key of the right subtree takes its place. *The textbook rule* (Knuth's improvement in the
  paper) does the same, except that the right subtree moves up when there is no left subtree.
- **Random keys.** Only the order of the keys matters. So "random keys" means that all orders of the n + T keys are equally likely. This is the same as drawing them independently from any continuous distribution.
- **Random deletions.** In each update all n keys of the tree are equally likely to be deleted, independently of everything else.
- **Average depth** is the sum of the depths of the n keys divided by n, the root having depth 0, averaged over all orders and all choices.
- **How long is long?** The paper speaks of "a sufficiently long sequence of updates", and says that experiments settle after about N² updates. Here n² updates are enough, and the bounds hold at every moment after that, with the same constants.
- The proof gives c = 1/10,000 and C = 12,400,000. No attempt was made to make them good. So the theorem says how the depth grows, and not how large it is for a given n.
- Not covered: keys drawn from a small set, where two keys can be equal.

[`Examples.lean`](Examples.lean) runs these definitions on small trees, one of them a tree where the two rules differ. It would fail if a definition were wrong there.

## Idea of the proof

**The left spine.** Follow left children from the root: these keys are the *left spine* (the "backbone" of Culberson and Munro). It turns out to decide everything. Every key lies below all spine keys that are larger than it, which gives a lower bound for its depth; and the subtrees that hang
between two neighbouring spine keys are small, which gives an upper bound.

**Walkers.** Put a walker on the smallest key each time a new smallest key is inserted. When the key under a walker is deleted, the walker hops to the next larger key. Culberson and Munro introduced these walkers (they call them *tags*) and showed that with Hibbard's rule the walkers stand exactly on the spine. So the question becomes: where are
the walkers, and how many places do they occupy? Walkers that land on the same key stay together from then on.

**What is hard with new keys.** If the deleted key is always put back, the keys never change and every walker makes the same n hops. With new keys, the hops of a walker depend on its past: it has already passed over some places where keys were, and so it knows something about the keys that are left. The argument of
1985 treated all hops alike. Here the walkers' past is used in a controlled way: *given the walkers' path and which keys were replaced when, the other keys are independent, and each is uniform on a known set* that contains everything above the walker. This is enough for three estimates.

1. **Not too fast, not too slow.** Let keys be numbers between 0 and 1. After s steps a walker that started at the smallest key is at about s/n², with an error of order 1/√n. So at time T there is, near every place x, a walker that started about x·n² steps before.
   Every window of width K/√n contains a spine key with a good chance. This gives about √n spine keys, hence the lower bound; and it makes the subtrees between them small.
2. **Neighbours meet.** The gap between two neighbouring walkers, plus 1/(n−1), does not grow on average, whatever the past was; and it moves enough. So the chance that two walkers that start next to each other are still apart after s steps is at most of order √(n/s). A new smallest key arrives with chance 1/n in each step. Adding up,
   the walkers occupy at most of order Σ (1/n)·√(n/s) ≈ √n places. This is the upper bound for the spine.
3. **Sum up.** Few spine keys, and small subtrees between them, give at most of order √n for the average depth.

**The textbook rule** differs only when the smallest key is deleted: then a few more keys join the spine at once, near the left end. Culberson and Munro showed how to deal with this in their case, and the plan works here too: these extra walkers almost never start far from the left end, because there is nearly always
an older walker close to it. The chance of an exception is of order 1/n².

The full argument is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026 (`tools/check_lean.sh hibbard_deletion --trusted-ref main --require-sandbox`, about three and a half minutes), printed:

```
ACCEPTED  slug=hibbard_deletion  result : Claim  (Claim as defined in conjectures/hibbard_deletion/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: a373635d8c340d4f   proof sha256: 87b733e307a490c1   files:Statement Grid Sums One Speed Start Two Meet Meet2 Bounds Runs Trees Flow Count Cells Windows Tags Upper Lower Orders Keys Final Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source says is a judgement made by reading [`Statement.lean`](Statement.lean) next to it.

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Trees.lean`](Trees.lean) | the left spine under insertion and both rules; depth against spine | section 1 |
| [`Flow.lean`](Flow.lean) | walkers and the spine, for both rules | sections 2 and 5 |
| [`Grid.lean`](Grid.lean), [`Sums.lean`](Sums.lean), [`Runs.lean`](Runs.lean) | random keys on a fine grid, and averages over long runs of updates | section 3 |
| [`One.lean`](One.lean), [`Speed.lean`](Speed.lean), [`Start.lean`](Start.lean) | one walker: not too fast, not too slow | section 3, P1 and P2 |
| [`Two.lean`](Two.lean), [`Meet.lean`](Meet.lean), [`Meet2.lean`](Meet2.lean) | two walkers: neighbours meet | section 3, P3 |
| [`Bounds.lean`](Bounds.lean), [`Count.lean`](Count.lean), [`Cells.lean`](Cells.lean), [`Windows.lean`](Windows.lean) | how many walkers there are and where, how many keys lie in a cell | section 4 |
| [`Tags.lean`](Tags.lean) | the extra walkers of the textbook rule | section 5 |
| [`Lower.lean`](Lower.lean), [`Upper.lean`](Upper.lean) | the two bounds, for keys on a grid | sections 4 and 5 |
| [`Orders.lean`](Orders.lean), [`Keys.lean`](Keys.lean), [`Final.lean`](Final.lean), [`Proof.lean`](Proof.lean) | from keys on a grid to random orders, small n, and `theorem result : Claim` | |
| [`Examples.lean`](Examples.lean) | small tests of the definitions; not used in the proof | |

Before the Lean version, [`code/spine.py`](code/spine.py) tested the facts about the spine and the walkers on real trees, for both rules, in 90,000 random updates.

## Is it new?

**Fairly sure.** No complete proof for new random keys was found, and no counterexample. The result was claimed once before, in 1985; see below.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The deletion rule; one random deletion from a random tree leaves a random tree | T. N. Hibbard, J. ACM 9 | 1962 |
| After one more insertion the tree is no longer random | G. D. Knott, thesis, Stanford | 1975 |
| Exact analysis for trees of 3 keys; later also 4 keys | A. T. Jonassen and D. E. Knuth; R. A. Baeza-Yates | 1978, 1989 |
| Long experiments: large trees get worse; guess log³ n | J. L. Eppinger, Comm. ACM 26 | 1983 |
| **Order √n for new random keys, claimed**; the proof assumes that all hops of a walker have the same distribution, which is not so | J. Culberson, "The effect of updates in binary search trees", STOC 1985, pages 205–212 | 1985 |
| **Order √n, both bounds and both rules, if the deleted key itself is put back**; walkers ("tags") on the spine ("backbone"); how to treat the textbook rule | J. Culberson and J. I. Munro, Algorithmica 5 | 1990 |

**The proof of 1985.** Culberson and Munro say in 1990 (page 298) that they believe its result, but that it takes all hops of a walker to have the same distribution, while in truth these distributions differ a little; and that a complete analysis along
these lines had not been found. So they prove the case in which the deleted key is put back. The walkers, the spine and the plan for the textbook rule are theirs. New here are the estimates for walkers that move among new keys. They give the first complete proof for new random keys that we know of.

**What was searched**, several times on 24 December 2026, the last time just before this page was published:

- the works that cite the papers of 1983, 1985, 1989, 1990, 1994 (Evans and Culberson) and 2010 (Panny) (OpenAlex, Semantic Scholar); arXiv, zbMATH Open, DataCite and Zenodo, by topic;
- GitHub (code, issues and repositories), and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md);
- general web searches.

**Not opened:** W. Panny, "Deletions in random binary search trees: a story of errors" (J. Statist. Plann. Inference, 2010), known here only through papers that cite it; Culberson's paper of 1985, known here through the paper of 1990; the experimental papers of Culberson and Munro (1989), Evans and Culberson (1994) and Taylor and Durand (2003); Culberson's thesis (1986), which the paper of 1990 cites for the difficulty; MathSciNet.
If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`code/simulate.cpp`](code/simulate.cpp): long random updates of real trees. [`code/spine.py`](code/spine.py): tests of the facts about the spine and the walkers.
- [`result.json`](result.json): the data for the front page.
