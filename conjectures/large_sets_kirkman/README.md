# Sylvester's schoolgirls: every size except possibly at most 14,326

**Theorem.** For every v ≡ 3 mod 6, except possibly for at most 14,326 values, all of them at most 5,103,495, there is a large set of Kirkman triple systems of order v. That is a set of v − 2 timetables for v schoolgirls who walk in groups of three, such that in each timetable any two girls walk together exactly once, and any three girls form a group in exactly one timetable.

**Checked in Lean, in full.** This is a partial answer. Sylvester raised the question in 1850 for 15 girls; for every v ≡ 3 mod 6 it stays open. Keevash proved in 2018 that all large v work, but without saying from where on. New here is the explicit number. The values left out are sizes this proof does not reach, not sizes that are open: every v below 200 is known. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [written proof](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "Sylvester's schoolgirls: every size except possibly at most 14,326", conjecture-proofs, 26 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/large_sets_kirkman>.

| | |
|---|---|
| Kind | Partial result: all v ≡ 3 mod 6 but at most 14,326 values, where the question asks for all of them |
| Outcome | Every size from 5,103,501 on, and most below |
| Source | [C. Wang, "A new recursive construction for large sets of Kirkman triple systems"](https://arxiv.org/abs/2607.21521), arXiv:2607.21521 (July 2026), pages 1 and 11 |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption; 11,279 lines of Lean in 76 files, 29 MB, most of it data. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source, line by line, by a separate session that wrote neither the statement nor the proof (26 December 2026) |
| New? | Fairly sure, for the explicit number. See [is it new?](#is-it-new) |

## Overview

In 1850 Kirkman asked how fifteen schoolgirls can walk out in five groups of three on seven days, so that any two walk together exactly once. Such a timetable for v girls is called a Kirkman triple system of order v. It has (v − 1)/2 days, and it exists exactly when v leaves the remainder 3 on division by 6 (Ray-Chaudhuri and Wilson, 1971).

Fifteen girls form 455 groups of three, and one timetable uses 35 of them. Sylvester asked whether 13 timetables, one for each week of a school term, can use up all 455 groups, each exactly once. Denniston found the answer in 1974: yes. For v girls the question is whether v − 2 timetables can use every group of three exactly once. This is called a large set of Kirkman triple systems, LKTS(v). If the timetables need not split into days, it was settled by Lu and Teirlinck by 1991. With the days it is open.

What was known: single sizes and families of sizes, among them every v below 200; and, from a general theorem of Keevash, every v that is large enough, with no number given. This page gives a number: every v ≡ 3 mod 6 above 5,103,495 works. Below that, all but at most 14,326 of the 850,583 sizes do.

**What is not proved.** That the 14,326 values work too. They are listed in [`sizes_not_reached.txt`](sizes_not_reached.txt); the smallest is 93, which Wang has. The list depends on which small pieces were found by computer, and more pieces would shorten it.

## The statement as printed

Wang, page 1:

> A large set of Kirkman triple systems of order v, denoted by LKTS(v), is an LSTS(v) in which every constituent STS(v) is resolvable.
>
> The existence problem for LKTSs was posed by Sylvester in connection with Kirkman's schoolgirl problem.

And on page 11, about the general problem:

> An asymptotic theorem for all sufficiently large admissible orders, combined with direct constructions for the remaining finite set, would give a complete solution of the LKTS existence problem.

Here STS(v) is a Steiner triple system: triples of v points with every two points in exactly one of them. LSTS(v) is a set of v − 2 of them on the same points with no triple in common. Resolvable means that the triples can be sorted into days. The admissible orders are v ≡ 3 mod 6.

## What is proved

[`Statement.lean`](Statement.lean) defines, for v girls numbered by `Fin v`:

- `IsKirkman v K`: K is a set of days; each day is a set of groups of three girls such that every girl is in exactly one group; and for any two girls there is exactly one pair of a day and a group of that day with both in it.
- `IsLargeSet v S`: every member of S is such a timetable, and every set of three girls is a group in exactly one member of S.

`Claim` says: there is a finite set X with at most 14,326 elements, all at most 5,103,495, such that for every v with v % 6 = 3 that is not in X there is a large set.

The statement does not mention the number v − 2, because it follows. [`Facts.lean`](Facts.lean) proves this, and small facts that test the definitions: every day has v/3 groups, a timetable has (v − 1)/2 days, a large set has v − 2 timetables, and a timetable for two or more girls needs v % 6 = 3.

The theorem does not say that a large set is missing for any v in X. Which values are in X is visible in the proof (`gaps` in `Cnt.lean`), not in the statement.

## Idea of the proof

Put v = 6n + 3 and split the girls into n sixes and three extra girls. As earlier authors did, look for two kinds of building blocks. A block of the *first kind* with k sixes handles all triples of girls from three different sixes. A block of the *second kind* with n sixes also handles the three extra girls, and gives a large set for 6n + 3 girls directly.

**Gluing.** Take a design whose points are the n sixes and one more point, "infinity", such that every three points lie in exactly one set of the design. Put a block of the second kind on every set through infinity and one of the first kind on every other set. The days fit together, because the sets through two given points split all other points. This is a known way of building; the version here is proved from the start. Some sets through infinity may be left empty and filled with large sets, so that only large sets are needed there, not blocks.

**The design.** For this one needs a design in which all sets are small although the number of points is large. The one used here lives on a product of finite planes, of orders p₁ ≤ … ≤ p_m. It has u + t parallel layers of w = p₁⋯p_m points each, and t of the layers may be cut to any sizes r₁, …, r_t. All other sets have at most p_m + 1 points; they come from lines, and from conics such as x² − xy − cy² + … = 0, which meet every line in at most two points. So large sets for n = w and n = r₁, …, r_t give one for n = uw + r₁ + … + r_t, and the blocks needed are small.

**The blocks.** 24 blocks of the first kind (5 to 46 sixes) and 11 of the second kind (4 to 17 sixes) were found by computer, together with ten small large sets, for 15 to 225 girls. A few more come from known designs with sets of five or six points.

**The count.** Lean runs through 696 uses of the rule and marks all sizes reached up to n = 21,300,000. The last one missed is n = 850,582. From there on, the rule with planes of orders 8 and 9 and seven full layers reaches everything: 186 steps lead up to a point from which products of eights and nines leave no gap, and induction does the rest.

The [written proof](PROOF.md) is about six pages.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 26 December 2026
(`tools/check_lean.sh large_sets_kirkman --trusted-ref origin/main --require-sandbox`), printed:

```
ACCEPTED  slug=large_sets_kirkman  result : Claim  (Claim as defined in conjectures/large_sets_kirkman/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: e9d800973ff6fbca   proof sha256: cccf89c830f3970e   files:Statement Basic Glue Glue2 GlueO Conic Mas Fill Trunc Rec Small Plain Main Num Bit Tail Last Chk Fam Snd Snd2 Trip FamR Out P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P18 P19 P20 P21 P23 P24 P28 P29 P31 P32 P38 P46 S4 S5 S6 S7 S8 S9 S10 S11 S13 S14 S17 Raw Dir D2 D3 D5 D12 D13 D17 D23 D27 D33 D37 S22 Des3 S86 Cnt Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

The [second checker](../../docs/verification.md#a-second-checker-not-leans-own), nanoda, which shares no code with Lean, was run on the same files the same day (`scripts/second_checker.sh large_sets_kirkman`) and accepted `result : Claim`, with 30,835 definitions and theorems re-checked. All blocks and small large sets were also checked by separate programs, straight from their definitions: see [`code/`](code/) and Section 7 of the [written proof](PROOF.md).

## Is it new?

**Fairly sure**, for the explicit number. The searches found no earlier theorem that names a size from which on every v ≡ 3 mod 6 works, or a finite list outside which it does.

That all large v work is not new: it is Theorem 1.3 of Keevash (2018) for q = 3, on "complete resolutions", which splits all triples into Steiner triple systems and each of these into days. The paper of 2026 quoted above still speaks of such a theorem as something to be found, but Keevash's theorem covers it.

**What was searched**, on 24 and 26 December 2026: arXiv, zbMATH Open, OpenAlex, Zenodo, Hexagon, aiXiv and GitHub, under the names of the object (large sets and overlarge sets of Kirkman triple systems, LKTS, large sets of resolvable designs, Sylvester's problem, Kirkman's schoolgirl problem); the papers that build on the sources below; and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md).

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| LKTS(15) | R. H. F. Denniston, Discrete Math. 9 | 1974 |
| LKTS(3v) from LKTS(v), under a condition; more sizes | R. H. F. Denniston, J. Combin. Theory Ser. A 26 | 1979 |
| The two kinds of blocks, and a reduction of the whole problem to finitely many of them | J. Lei, Discrete Math. 279; Y. Chang, J. Zhou, J. Combin. Theory Ser. A 120 | 2004; 2013 |
| Large sets on q + 2 points from one system and its translates, many prime powers q below 400 | H. Zheng, Y. Chang, J. Zhou, Des. Codes Cryptogr. 83 and 85 | 2017 |
| All large v ≡ 3 mod 6, with no explicit number | P. Keevash, [arXiv:1802.05900](https://arxiv.org/abs/1802.05900), Theorem 1.3 | 2018 |
| The first step of that reduction (6 sixes), and all orders 2^(2n+1) + 1 | J. Xu, L. Ji, Discrete Math. 344 | 2021 |
| LKTS(7q + 2) from LKTS(q + 2), among them 93 and 177; every v below 200 but 57 and 87 | C. Wang, [arXiv:2607.21521](https://arxiv.org/abs/2607.21521) | July 2026 |
| LKTS(57) and LKTS(87), with a Lean proof | [kialo29](https://github.com/kialo29/kirkman-57-87) | 16 December 2026 |

**Not searched, or not readable:** MathSciNet; Y. Chang, H. Zheng and J. Zhou (2019), on related designs. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean): the proof, which rests on the other `.lean` files. The [written proof](PROOF.md) says at its top which file holds what.
- [`Facts.lean`](Facts.lean): small facts that test the definitions.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`sizes_not_reached.txt`](sizes_not_reached.txt): the 14,326 values that the proof does not reach.
- [`blocks/`](blocks/): the blocks and the small large sets as data. [`code/`](code/): programs that check them, and Theorem D's design on small cases.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
