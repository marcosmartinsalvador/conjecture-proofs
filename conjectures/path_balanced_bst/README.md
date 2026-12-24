# Path-balanced search trees cost O(log n) per look-up (Sleator's path-balance heuristic)

**Theorem.** After every look-up in a binary search tree, rebuild the search path, and only the search path, into a complete
balanced tree. Then any sequence of m look-ups, in any starting tree with n ≥ 2 keys, visits at most C·(m + n)·log n nodes in
total, for a constant C. So a look-up takes amortized time O(log n), which is best possible.

**The whole proof is checked in Lean.** The rebuilding rule is Sleator's. The best bound found in the literature was larger by a factor 2^(log\* n)·(log\* n)²
(Dorfman, Kaplan, Kozma, Pettie and Zwick, 2018), who called closing the gap "a challenging open problem". The proof and the Lean version were made with Claude.
Whether these trees are as good as any other search tree on every sequence stays open.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Path-balanced search trees cost O(log n) per look-up", conjecture-proofs, 22 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/path_balanced_bst>.

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved: m look-ups in any starting tree with n keys cost O((m + n) log n) in total |
| Source | [D. Dorfman, H. Kaplan, L. Kozma, S. Pettie and U. Zwick, "Improved bounds for multipass pairing heaps and path-balanced binary search trees", arXiv:1806.08692](https://arxiv.org/abs/1806.08692), ESA 2018, section 1 |
| Machine check | **The whole proof.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem; about 1,700 lines of Lean in 8 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (22 December 2026). It says what the source asks |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A binary search tree keeps keys in order. To look up a key, one walks down from the root, and the cost is the number of nodes on the
way. If the tree is never changed, a bad tree stays bad. A *self-adjusting* tree is changed after each look-up by a simple fixed rule, in the hope that
in the long run it takes care of itself. The famous example is the splay tree of Sleator and Tarjan (1985), where m look-ups among n keys cost O((m + n) log n).

Sleator also proposed what may be the most natural rule: take the path that was just walked, and rebuild it as a balanced tree. The subtrees that
hung off the path are put back in the only way that the order of the keys allows. The rule is easy to state and turned out to be hard to analyse:

| Year | Bound for a look-up | Who |
|---|---|---|
| 1995 | log n · log log n / log log log n | Balasubramanian and Raman |
| 2015 | log n · log log n, with a short proof, for the variant that puts the looked-up key at the root | Chalermsook, Goswami, Kozma, Mehlhorn and Saranurak |
| 2018 | log n · 2^(log\* n) · (log\* n)² | Dorfman, Kaplan, Kozma, Pettie and Zwick |
| here | log n | |

No search tree can do better than log n on every sequence, so the bound is right up to the constant. The constant that comes out of this proof is
very large (about 3·10¹¹) and no attempt was made to lower it; in small experiments the cost of a look-up grew by about 2.5 each time n doubled.

## The statement as printed

From arXiv:1806.08692v1, section 1:

> In this paper we show that the amortized time of an access in a path-balanced BST is O(log n · (log\* n)² · 2^(log\* n)). The result, probably not tight, comes close to the
> information-theoretic lower bound of Ω(log n). Closing the gap remains a challenging open problem.

And the method, from its section 3:

> Let P^x denote the search path to x (i.e., the path from the root of T to x). The path-balance method re-arranges P^x into a complete balanced BST (with all levels
> complete, except possibly the lowest). Subtrees hanging off P^x are re-attached in the unique way given by the key-order.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> there is a real number C such that, for all n ≥ 2 and m, all trees T₀, T₁, ... and all keys x₀, x₁, ...: if T₀ is a binary search tree with n keys and, for every
> i < m, the key xᵢ is in Tᵢ and Tᵢ₊₁ is a result of looking up xᵢ in Tᵢ, then the costs of the m look-ups add up to at most C·(m + n)·log n.

The file defines the *search* for a key (the keys on the path and the subtrees that hang off it, both from left to right), the *cost* (the number of keys on
the path), a *complete* tree (its height is at most one more than the number of full levels at the top), and *a result of looking up x in T*: some complete tree B whose
keys are those of the path, with the hanging subtrees put in the places of its empty subtrees, from left to right.

Reading choices:

- **Any complete tree will do**, but it has to be complete, as in the source. When the lowest level is not full, its nodes may sit anywhere, and the choice may differ from one look-up to the next. The theorem covers all choices.
- **Starting tree.** It is arbitrary. The term n·log n pays for a bad start; for m ≥ n look-ups the total is O(m log n).
- **Successful look-ups.** As in the source, the key looked up is in the tree. (The proof does not use this.)
- **Keys** are natural numbers, all different. **log** is the natural logarithm; the base only changes C. For n = 1 every look-up costs 1 and log n = 0, so n ≥ 2 is needed.

[`Checks.lean`](Checks.lean) proves small facts that would fail if the definitions were wrong: a look-up keeps the keys and their order, so the tree stays a search tree; every look-up
can be carried out; and one worked example.

## Idea of the proof

**A potential.** As usual, one looks for a quantity that a tree with n keys can store, at most O(n log n) of it, so that every expensive look-up uses some of it up. The classical one, the sum
over all nodes of the logarithm of the size of the subtree below, is not enough here, because a balanced tree can push a small subtree down by more than a constant number of levels.

**What to remember.** D. Sinnamon and R. E. Tarjan, in a paper on heaps (arXiv:2307.02772), follow for each node how small it became when it was last linked, compared with its partner, and show that this
number cannot keep growing. They suggested that their methods might help with path-balanced trees, as Sinnamon had in his thesis (Princeton, 2022). Here each key p carries such a number as a label x(p) ≥ 1. Write ν(p) for the logarithm (base 2) of the size of p's subtree divided by that of its smaller child. The
potential is

```math
\sum_p \Big(C_1\sqrt{\nu(p)}-\log_2 x(p)\Big)+C_2\sum_{p\to c}\Big(\sqrt{\max(h(p,c),\,x(p))}-\sqrt{x(c)}\Big)^{+},
```

where the second sum is over the edges from a node p to a child c, and h(p,c) is the logarithm of the ratio of their sizes. The label may not be larger than ν(p)/16, or 1.

**One look-up.** The path falls apart into a list of hanging subtrees, read from left to right. The new balanced tree is built from this list bottom-up, like a knockout tournament. Each match either wastes some of
the sum of the square roots, or gives the new node a label close to the largest that its position allows. The labels of the new nodes are then larger than those of the old ones by a constant factor on average, so −Σ log x(p) goes down by an amount proportional
to the length of the path. The square roots make the errors add up: at height h of the new tree there are only about k/2^h nodes, and an error of size √J there is paid by a small multiple of (5/4)^h and of (4/5)^h·J.

**Turning left and right.** In a heap the partners are in a row. On a search path the sizes jump up and down when one reads the hanging subtrees from left to right. But their parents get smaller going down the path, and in the order of the keys the path is walked down once from each side,
so the total variation of all quantities along the list is at most a constant times log n, plus what the second sum of the potential pays.

The full argument, about two pages, is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 22 December 2026
(`tools/check_lean.sh path_balanced_bst --trusted-ref main --require-sandbox`, less than a minute), printed:

```
ACCEPTED  slug=path_balanced_bst  result : Claim  (Claim as defined in conjectures/path_balanced_bst/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: ae72f36ca674b330   proof sha256: b188a34ee805c3b1   files:Statement Reals Lists Trees After Before Checks Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts
`result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Reals.lean`](Reals.lean) | inequalities about square roots and logarithms | section 2 |
| [`Lists.lean`](Lists.lean) | total variation of a list of numbers | section 3 |
| [`Trees.lean`](Trees.lean) | labelled trees, the potential, the list of hanging subtrees | section 1 |
| [`After.lean`](After.lean) | the potential of the rebuilt tree | section 2 |
| [`Before.lean`](Before.lean) | the potential before the look-up | section 3 |
| [`Checks.lean`](Checks.lean) | tests of the definitions | |
| [`Proof.lean`](Proof.lean) | one look-up, all look-ups, `theorem result : Claim` | section 4 |

## Is it new?

**Fairly sure.** No proof of the bound O(log n), no sequence that breaks it, and no claim of either was found anywhere.

**What was searched** on 22 December 2026, before the proof was written in Lean and again after it was accepted:

- the works that cite the papers of 1995, 2018 and 2023 (OpenAlex and Semantic Scholar), and the full text of about twenty-four papers, eleven of them arXiv papers of 2026 on pairing heaps, splay
  trees and dynamic optimality, among them L. Xu and R. E. Tarjan, "Efficiency of the pairing heap" (arXiv:2612.27212, 16 December 2026). None treats path-balanced trees;
- the lists of recent arXiv papers of Tarjan, Sinnamon, Dorfman, Kaplan, Kozma, Pettie, Zwick and Iacono; arXiv, zbMATH Open, OpenAlex and Zenodo by topic;
- GitHub (code, commits, issues, pull requests and repositories), the public collections and registries of machine-found proofs listed in
  [the prior-art note](../../docs/prior-art.md), and general web searches.

**Who calls it open.** Dorfman, Kaplan, Kozma, Pettie and Zwick in 2018, in the words quoted above. In 2015 Chalermsook, Goswami, Kozma, Mehlhorn and Saranurak
([arXiv:1503.03105](https://arxiv.org/abs/1503.03105)) wrote about this rule and similar ones: "It remains an open question, whether such 'truly nonlocal' heuristics are necessarily bad, or if a different potential function
could show that they are good." In 2023 Sinnamon and Tarjan ended their paper with: "Perhaps our techniques could improve the analysis of this data structure as well."

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The path-balance rule | Sleator, as reported in the papers below | before 1995 |
| log n · log log n / log log log n | R. Balasubramanian and V. Raman, "Path balance heuristic for self-adjusting binary search trees", FSTTCS, pages 338–348 | 1995 |
| log n · 2^(log\* n) · (log\* n)²; the link between these trees and multipass pairing heaps | Dorfman, Kaplan, Kozma, Pettie and Zwick, [arXiv:1806.08692](https://arxiv.org/abs/1806.08692) | 2018 |
| **Following how small each node was at its last link, and the time-shifting argument**, for multipass pairing heaps, with the bound O(log n) there. The labels and the potential used here come from this | Sinnamon and Tarjan, [arXiv:2307.02772](https://arxiv.org/abs/2307.02772) | 2023 |

What was not found before is how to turn that argument into a potential for search trees, with paths that turn left and right (sections 1 to 3 of [`PROOF.md`](PROOF.md)).

**Not searched, or not readable:** Google Scholar, MathSciNet and DBLP, which do not open from the machines used here, and the text of the paper of 1995, whose bound is taken from the later papers. If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`result.json`](result.json): the data for the front page.
