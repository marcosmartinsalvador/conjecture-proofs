# Symmetric chains in L(m,n): yes for every m, once n is large (part of a question of Stanley)

**Theorem.** For every fixed m ≥ 5 there is a number n₀ such that, for all n ≥ n₀, the partitions that fit in an m × n box, ordered by
inclusion, can be split into symmetric chains. In other words, L(m,n) has a symmetric chain decomposition for every m and all large n.

**The whole proof is checked in Lean.** Stanley asked in 1980 whether L(m,n) has such a decomposition for all m and n. It was known for m ≤ 6 and every n
(Lindström, Riess, West, Wen), and for larger m only for n ≤ 6 and some small boxes. The proof gives no value for n₀, so for each m ≥ 7
finitely many n are left, and the full question stays open. The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Symmetric chains in L(m,n) for every m and all large n", conjecture-proofs, 22 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/stanley_lmn_scd>.

| | |
|---|---|
| Kind | Partial result: every m, but only for large n |
| Outcome | Proved: for every m ≥ 5 there is n₀ such that L(m,n) has a symmetric chain decomposition for all n ≥ n₀ |
| Source | [R. P. Stanley, "Weyl groups, the hard Lefschetz theorem, and the Sperner property", SIAM J. Algebraic Discrete Methods 1 (1980), 168–184](https://doi.org/10.1137/0601021), section 7 |
| Machine check | **The whole proof of the theorem above.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem; about 13,600 lines of Lean in 58 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (22 December 2026). It says what the source asks, for m ≥ 5 and large n only |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

Take a box with m rows and n columns, and look at all ways to fill it with m left-aligned rows of squares, each row at least as long as the one before. These are the *partitions*
that fit in the box. One partition lies below another if it is contained in it. The ordered set obtained in this way is called L(m,n).

At the bottom is the empty box, at the top the full one, and the *level* of a partition is its number of squares, from 0 to mn. The levels grow in size up to the middle and then shrink
again, symmetrically. A *symmetric chain* starts at some level r, adds one square at a time, and stops at level mn − r. The question is whether all partitions can be divided into chains of
this kind, with every partition in exactly one chain. For the subsets of a finite set the answer has been known since 1951 (de Bruijn, Tengbergen and Kruyswijk). For L(m,n) it would explain in the simplest way why
the numbers of partitions in the levels go up and then down.

| m (the smaller side) | Every n? | Who |
|---|---|---|
| 1, 2 | yes | classical |
| 3 | yes | Lindström 1980; Riess 1978 |
| 4 | yes | West 1980; Riess 1978 |
| 5 | yes | Wen 2024 (checked in Lean by Google DeepMind, 2026) |
| 6 | yes | Wen 2026, a computer-assisted preprint |
| every m | all large n | here |

The earlier proofs give explicit chains for one value of m, found with longer and longer lists of cases. The proof here is different: it gives no explicit chains, and treats all m in the same way.

**What is not proved.** Nothing is said about how large n must be. For a given m ≥ 7 the theorem leaves finitely many boxes, but as n₀ is not known this is not a computation that anyone could
carry out now. Because L(m,n) and L(n,m) are the same order, the same holds for every fixed n and all large m; this remark is not part of the Lean statement.

## The statement as printed

From the paper of 1980, section 7:

> Our open problem is the following: Are all the posets Q^X of Theorem 2.4 (or at least the special cases W^J of Theorem 3.1) symmetric chain orders? [...] However, we do not know for instance
> whether L(m, n) and M(n) are always symmetric chain orders.

A *symmetric chain order* is a ranked order that can be divided into symmetric chains. This page is about L(m,n) only.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> for every m ≥ 5 there is n₀ such that for every n ≥ n₀ there is a symmetric chain decomposition D of L(m,n).

The file defines L(m,n) as the weakly increasing m-tuples with entries in {0, ..., n}, compared entry by entry; the entries are the lengths of the rows. The rank is the sum of the entries. D is a finite set of
subsets of L(m,n) such that

- every element of L(m,n) lies in exactly one member of D;
- every member of D is a chain, and the ranks that occur in it are exactly r, r + 1, ..., mn − r, for some r with 2r ≤ mn.

Choices made in reading the source:

- **Chains.** Two elements of a chain cannot have the same rank, so a member of D has one element of each rank from r to mn − r. That is a saturated chain, symmetric about the middle, as in the source.
- **m ≥ 5.** The proof uses it. For m ≤ 6 the answer is known for every n, by the papers in the table, so the new cases start at m = 7.

[`Checks.lean`](Checks.lean) proves small facts that would fail if the definitions were wrong: L(2,2) has 1, 1, 2, 1, 1 elements in its five ranks; neighbours in a chain are neighbours in the order; the number of chains
equals the number of elements in the middle rank; and L(1,n) is a single chain.

## Idea of the proof

**From the middle outwards.** Start at the middle level, where every partition is a chain by itself (or, if mn is odd, with pairs from the two middle levels), and make the chains longer by one step at both ends at the same time. A step from level i + 1 to level i needs two
matchings, one for the lower ends and one for the upper ends, that use the same chains. By Hall's theorem they exist if small and large sets of partitions have enough neighbours in the next level.

**The obstacle.** The inequality that makes this easy for subsets of a finite set (a set that fills a given share of its level has neighbours that fill at least the same share of the next) is false in L(m,n). It fails for partitions to which only one
square can be added. The main part of the proof shows that these are the only obstruction, up to an error smaller than 1; and since the sizes of sets are integers, an error smaller than 1 does no harm. Sets of medium size are treated in the cube {0, ..., n}^m, where
the inequality holds with something to spare, and carried over with Burnside's lemma. For small sets the rows are cut off one at a time, and an isoperimetric inequality does the rest. So the chains can be continued from the middle to a level that does not depend on n.

**The last levels.** One cannot continue like that to the bottom, because there the levels are small and irregular. But this is not needed. If at some level each chain ends exactly at the mirror image of its beginning, then the lower
part can be completed in any way, by a theorem of Stanley, and the upper part as its mirror image. So it is enough to control which upper end belongs to which lower end.

**Freedom.** Mark a finite number of chains with tokens. The proof shows that tokens can be led to any prescribed places. When three of them pass through a certain hexagon in L(m,n), there are two ways through it, which differ by a cyclic exchange of
the three. So the marked chains can exchange their ends by any even permutation. By filling a corner of a level with tokens, one gets a level where a fixed share of all chains can be permuted freely. This share then grows from level to level, because in every
step one can let more of the unmarked chains end, until all chains are free. Then the ends can be arranged as mirror images.

The tokens have to be prepared at a very high level, and this is why the proof gives no bound for n₀. A fuller account, with a pointer to the Lean theorem for each step, is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 22 December 2026
(`tools/check_lean.sh stanley_lmn_scd --trusted-ref main --require-sandbox`, about nine minutes), printed:

```
ACCEPTED  slug=stanley_lmn_scd  result : Claim  (Claim as defined in conjectures/stanley_lmn_scd/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 5d995a0a2346e208   proof sha256: fb5af90d66c25241   files:Statement States Hall QBasic QMid QStrict CubeSet CubeNmp CubeAlBe CubeGain Sorted Fixed SortedGain NmpS Cover Flow Iso Tight NC Box BoxGain Ratio BoxLarge Slice Step Recur TopGG RecurTop SmallSets Upper Lower Peck StF SPUp LowSize Asm Bdd Leg Legs Fl Cfg Ins Deep Insert Prog Gate ModeOne Fill Corner Rest RestTwo Hub Grow RateA RateB Evol Checks Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts
`result : Claim` with the three standard axioms only. Whether `Claim` says what the source asks, for large n, is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

| Files | What they prove | [`PROOF.md`](PROOF.md) |
|---|---|---|
| [`States.lean`](States.lean), [`Hall.lean`](Hall.lean), [`Peck.lean`](Peck.lean), [`StF.lean`](StF.lean) | one step outwards; the middle; how the two halves are joined at the end | section 1 |
| [`QBasic.lean`](QBasic.lean), [`QMid.lean`](QMid.lean), [`QStrict.lean`](QStrict.lean), [`CubeSet.lean`](CubeSet.lean), [`CubeNmp.lean`](CubeNmp.lean), [`CubeAlBe.lean`](CubeAlBe.lean), [`CubeGain.lean`](CubeGain.lean) | level sizes of the cube; sets of medium size in the cube | section 2 |
| [`Sorted.lean`](Sorted.lean), [`Fixed.lean`](Fixed.lean), [`SortedGain.lean`](SortedGain.lean), [`NmpS.lean`](NmpS.lean) | the same for partitions, with Burnside's lemma | section 2 |
| [`Cover.lean`](Cover.lean), [`Flow.lean`](Flow.lean), [`Iso.lean`](Iso.lean), [`Tight.lean`](Tight.lean), [`NC.lean`](NC.lean) | small sets, when the box has no ceiling | section 3 |
| [`Box.lean`](Box.lean), [`BoxGain.lean`](BoxGain.lean), [`Ratio.lean`](Ratio.lean), [`Slice.lean`](Slice.lean), [`Step.lean`](Step.lean), [`BoxLarge.lean`](BoxLarge.lean), [`Recur.lean`](Recur.lean), [`TopGG.lean`](TopGG.lean), [`RecurTop.lean`](RecurTop.lean), [`SmallSets.lean`](SmallSets.lean) | small sets in the box, by induction on the number of rows | section 3 |
| [`Upper.lean`](Upper.lean), [`Lower.lean`](Lower.lean), [`SPUp.lean`](SPUp.lean), [`LowSize.lean`](LowSize.lean) | every level above a constant one can be reached | section 4 |
| [`Asm.lean`](Asm.lean), [`Bdd.lean`](Bdd.lean), [`Leg.lean`](Leg.lean), [`Legs.lean`](Legs.lean), [`Fl.lean`](Fl.lean), [`Cfg.lean`](Cfg.lean) | steps in which tokens go to prescribed places | section 5 |
| [`Ins.lean`](Ins.lean), [`Deep.lean`](Deep.lean), [`Insert.lean`](Insert.lean), [`Prog.lean`](Prog.lean), [`Gate.lean`](Gate.lean) | any places can be prescribed; all even permutations | section 5 |
| [`ModeOne.lean`](ModeOne.lean), [`Fill.lean`](Fill.lean), [`Corner.lean`](Corner.lean), [`Rest.lean`](Rest.lean), [`RestTwo.lean`](RestTwo.lean) | a fixed share of a level becomes free | section 6 |
| [`Hub.lean`](Hub.lean), [`Grow.lean`](Grow.lean), [`RateA.lean`](RateA.lean), [`RateB.lean`](RateB.lean), [`Evol.lean`](Evol.lean) | the free part grows until it is everything | section 7 |
| [`Checks.lean`](Checks.lean) | tests of the definitions | |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | end of section 7 |

## Is it new?

**Fairly sure.** No theorem for every m, and none for any m ≥ 7, was found anywhere, nor a claim of one.

**What was searched** on 21 and 22 December 2026, before the proof was written in Lean and again after it was finished:

- arXiv, zbMATH Open, OpenAlex and Zenodo by topic: "symmetric chain" together with L(m,n), Young's lattice, partitions in a box, Grassmannian, plethysm, "sufficiently large", "asymptotic" and "normalized matching"; and
  the works that cite the papers of West (1980), Wen (2004, 2024, 2026), Dhand and Dorward;
- GitHub (code, commits, issues, pull requests and repositories), the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md), MathOverflow, Google Scholar, and general web searches.

**Who calls it open.** Stanley in 1980, in the words quoted above; D. B. West's list of open problems; R. Dorward ([arXiv:2606.15891](https://arxiv.org/abs/2606.15891), June 2026); and A. Bingham, N. F. Díaz Morera and Ö. Uğurlu
([arXiv:2611.12707](https://arxiv.org/abs/2611.12707), November 2026).

**Closest earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| L(m,n) is symmetric, unimodal and strongly Sperner, for all m and n. The proof here uses a part of this and proves it again in [`Peck.lean`](Peck.lean) | Stanley; an elementary proof by R. A. Proctor | 1980, 1982 |
| L(5,n), every n | X. Wen, [arXiv:2212.02700](https://arxiv.org/abs/2212.02700), Enumer. Comb. Appl. 4 (2024) | 2024 |
| L(6,n), every n | X. Wen, [arXiv:2604.23042](https://arxiv.org/abs/2604.23042) | 2026 |
| Symmetric chains for "sufficiently generic" partitions, which do not cover all of L(m,n) | V. Dhand, [arXiv:1111.2064](https://arxiv.org/abs/1111.2064) | 2014 |
| Chain decompositions that may miss a small share of L(m,n), for large n | S. David, H. Spink and M. Tiba, [arXiv:1703.10954](https://arxiv.org/abs/1703.10954) | 2017 |
| A conjecture about the number of decompositions for fixed m and growing n, which would imply the theorem here; proved for m = 2 | R. Dorward, [arXiv:2606.15891](https://arxiv.org/abs/2606.15891) | 2026 |

**Not searched, or not readable:** MathSciNet, which does not open from the machines used here, and O. Zjevik's master's thesis on symmetric chain decompositions (University of Minnesota, 2014). A group that publishes machine-found
proofs announced on 21 December 2026 that it is trying the case m = 7 for every n; no result was public on 22 December. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
