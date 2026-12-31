# The Klarner–Rivest upper bounds for polyominoes stay above the growth constant (conjecture of 1973)

**Theorem.** Let θ be the growth constant of polyominoes and λ₁, λ₂, … the upper bounds for θ that the procedure of Klarner and Rivest gives. There is a number c > θ with λ_i ≥ c for all large i. So the λ_i do not converge to θ, and the conjecture that they do is false.

**The whole theorem is checked in Lean.** Klarner and Rivest made the conjecture in 1973; it is also a problem in a list by Chvátal, Klarner and Knuth of 1972. No earlier answer was found. The theorem gives no useful value for c: how far above θ the bounds end stays open. The proof was found with Claude, which also wrote the Lean version.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "The Klarner–Rivest upper bounds for polyominoes stay above the growth constant", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/polyomino_upper_procedure>.

| | |
|---|---|
| Kind | Full resolution (a disproof) |
| Outcome | Disproved: the bounds do not converge to the growth constant |
| Source | D. A. Klarner and R. L. Rivest, "A procedure for improving the upper bound for the number of n-ominoes", [Canad. J. Math. 25 (1973), 585–602](https://doi.org/10.4153/CJM-1973-060-4), page 599 |
| Machine check | **The whole theorem.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) says that the bounds do not tend to θ, and that for some c > θ they are at least c from some i on; about 2,000 lines of Lean. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the paper by a separate session that did not write it (31 December 2026). It says what the paper says, with one choice about a condition on page 600, explained [below](#what-is-proved). A program written from page 594 of the paper alone gives the same numbers of twigs for i ≤ 7 |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

A *polyomino* is a connected figure made of unit squares, like the pieces of Tetris. Let t(n) be the number of polyominoes with n squares, where two that differ by a translation count as one: 1, 2, 6, 19, 63, 216, … Klarner proved in 1967 that t(n) grows like θⁿ for some number θ. Its value is not known exactly. It is about 4.06.

To bound θ from above, Klarner and Rivest build polyominoes from *twigs*. A twig is a piece of a polyomino with some *dead* squares, which are finished, and some *open* squares, at which another twig can be attached. For each i they take the set C_i of all twigs with i dead squares, and those with fewer dead squares and no open ones. Every polyomino is a chain of twigs from C_i, so the number of such chains gives an upper bound λ_i for θ.
Chains count more than polyominoes: what is attached at two different open squares may overlap, and nothing checks that. With larger twigs more overlaps are excluded, and the bounds improve:

| i | 1 | 4 | 6 | 8 | 10 | 21 |
|---|---:|---:|---:|---:|---:|---:|
| λ_i | 4.8285 | 4.7962 | 4.7381 | 4.6910 | 4.6496 | 4.5252 |

The first five are from the paper of 1973. The last one is from [Barequet and Shalah](https://arxiv.org/abs/1906.11447) (2019), whose own numbers are slightly larger than those of 1973 from i = 6 on. Do the bounds come down to θ in the end, if the twigs may be as large as one likes? Klarner and Rivest conjectured that they do.

**They do not.** However large the twigs are, the bounds stay above some fixed number that is larger than θ. Better upper bounds for θ down to θ itself need another method.

## The statement as printed

Klarner and Rivest, page 599, where θ = lim t(n)^(1/n):

> Of course, this implies lim λ_i = λ exists, but we only know that λ ≥ θ. We conjecture that λ = θ.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> the numbers λ_i do not tend to θ, and there is a number c > θ such that λ_i ≥ c for all large i.

- **Polyominoes.** One from each translation class: the one whose bottom row has its leftmost square at (0, 0). θ is defined as the upper limit of t(n)^(1/n), which is the limit.
- **Twigs.** A twig is written as the word in L₁, …, L₅ that builds it, as in the paper. `step` puts one of the five pieces on the first open square of the queue.
- **The bounds.** λ_i is the upper limit of ℓ_i(n)^(1/n), where ℓ_i(n) is the number of finite sequences of twigs from C_i whose weights multiply to xⁿyⁿ: the paper's formulas (11) and (12), written out as a count.
- **One condition in the paper is not used as printed.** On page 600 a new piece must satisfy a condition (∗) with two halves. The second half says that newly forbidden squares may not lie on squares of the twig. This cannot be meant: the method would then miss some polyominoes, already one with five squares, and its numbers would not be upper bounds.
  Barequet and Shalah noticed this in 2019 (appendix A of their paper) and concluded that the program of 1973 most probably did not use it. The paper's own Table 1 confirms it: with the second half, C₄ would have 397 elements, not 409. Without it, [`code/ci.cpp`](code/ci.cpp) gives the whole table, all sizes and all bounds, and [`Checks.lean`](Checks.lean) proves the sizes 5, 21, 93, 409. The theorem here is about the method without the second half.
- **The twigs are the paper's.** Page 596 defines them without the condition (∗): partial spanning trees of polyominoes, made by the procedure. [`Meaning.lean`](Meaning.lean) proves that this is what the words of `Statement.lean` are: they are the beginnings of the words without open squares, and those correspond one to one to the connected sets of squares that contain the root and avoid the four squares next to it that are forbidden at the start.
- Not proved: any value for the limit of the λ_i. The c of the proof is only very slightly larger than θ.

## Idea of the proof

**Many open squares.** Some twigs have a fixed share of their squares open: grow a tree in the shape of the letter H again and again, so that all its tips are reached at the same moment. For every i ≥ 13 there is such a twig with i dead and at least i/26 open squares.

**Open squares are worth more than any price.** Let G(y) be the sum of y^(number of squares) over the twigs with no open squares; they are the polyominoes with a marked square on the edge, more or less. If G is infinite at y = 1/θ, then at some y₀ slightly below 1/θ it is so large that finishing the i/26 open squares in all possible ways, each on its own, outweighs the i squares paid for the tree.
Then the chains made of H-trees and finished twigs alone already grow at least like (1/y₀)ⁿ, with the same y₀ for every large i. So λ_i ≥ 1/y₀ > θ.

**Why G is infinite.** This is where the plane is used. Let V_k be 2^k times the weight of the polyominoes of width or height between 2^k and 2^(k+1). A polyomino of size about 2^k can be cut in two in at least 2^(k−2) ways, and the two parts, which touch, can be placed in only about 4^k ways. This gives V_(k+2) ≤ 1024 (V_k + V_(k+1) + V_(k+2))².
So if two neighbouring V's were very small at 1/θ, then also a little further, at some z > 1/θ, and all later V's would be trapped below the same small number there. Then t(n) would grow more slowly than (1/z)ⁿ, against the definition of θ. So the V_k are not small, again and again, and their sum is infinite. Two more squares in front of a well-chosen row turn a polyomino into one that G counts, and a polyomino of size about 2^k has 2^k such rows. So G is infinite too.

The full argument is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole theorem is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 31 December 2026 (`tools/check_lean.sh polyomino_upper_procedure --trusted-ref origin/main --require-sandbox`), printed:

```
ACCEPTED  slug=polyomino_upper_procedure  result : Claim  (Claim as defined in conjectures/polyomino_upper_procedure/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: e31c9df1061d5825   proof sha256: 55c1599dfac19ea6   files:Statement Shapes Cut Forest HTree Guided End Rows Limit Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source says is a judgement made by reading [`Statement.lean`](Statement.lean) next to it.

| File | What it proves |
|---|---|
| [`Shapes.lean`](Shapes.lean) | connected sets, translations, the size of a polyomino |
| [`Guided.lean`](Guided.lean) | every connected set with a free root comes from a twig without open squares |
| [`Rows.lean`](Rows.lean) | such twigs are at least as many as rows of polyominoes; θ is finite |
| [`Cut.lean`](Cut.lean) | cutting a polyomino in two, and the inequality for the V_k |
| [`Limit.lean`](Limit.lean) | G is infinite at 1/θ |
| [`Forest.lean`](Forest.lean), [`HTree.lean`](HTree.lean) | the twigs with many open squares |
| [`End.lean`](End.lean) | the chains of H-trees and finished twigs, and the end of the proof |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` |
| [`Checks.lean`](Checks.lean), [`Meaning.lean`](Meaning.lean) | tests of the definitions; not used in the proof |

## Is it new?

**Fairly sure.** The searches found nobody who had settled this conjecture, or who discussed it after 1973.

**What was known.**

| Statement | Who | When |
|---|---|---|
| The procedure, λ₁₀ ≤ 4.649551, and the conjecture | Klarner and Rivest, [Canad. J. Math. 25](https://doi.org/10.4153/CJM-1973-060-4); report STAN-CS-72-263 | 1973, 1972 |
| The conjecture as an open problem: "Prove or disprove our conjecture" | Chvátal, Klarner and Knuth, "Selected combinatorial research problems", problem 3, report STAN-CS-72-292 | 1972 |
| λ₂₁ ≤ 4.5252 with their version of the same procedure; the slip in the condition (∗) | Barequet and Shalah, [arXiv:1906.11447](https://arxiv.org/abs/1906.11447) | 2019 |
| Another method, θ ≤ 4.5238; whether its bounds converge to θ is asked there, and is a different question | Bui, [arXiv:2511.00461](https://arxiv.org/abs/2511.00461) | 2025 |
| θ ≤ 4.29569 | Épi, [arXiv:2610.24944](https://arxiv.org/abs/2610.24944) | 2026 |

**What was searched**, on 31 December 2026, before and after the proof: arXiv, zbMATH, OpenAlex, Zenodo, GitHub, the public lists of results found with AI, and the titles of the papers that cite the paper of 1973. One of the public lists did not answer.

## Files

- [`Statement.lean`](Statement.lean), [`Proof.lean`](Proof.lean) and the files named above: the Lean statement and proof
- [`PROOF.md`](PROOF.md): the proof in words
- [`code/ci.cpp`](code/ci.cpp): counts the twigs of C_i and computes λ_i; gives Table 1 of the paper in a few seconds
- [`code/strict.cpp`](code/strict.cpp): the same with the condition (∗) as printed
- [`code/htree.py`](code/htree.py): grows the H-tree and checks every step
