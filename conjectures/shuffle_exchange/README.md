# The shuffle-exchange conjecture is false (Beneš, 1975)

**Theorem.** Send 2ⁿ packets through 2n − 1 rounds, each a perfect shuffle followed by a column of two-way switches on neighbouring
places. For every n ≥ 5, so from 32 packets up, some order of the packets cannot be reached, whatever the switches do. With k-way
switches and kⁿ packets, the same holds for every k ≥ 3 and every n ≥ 3.

**The whole proof is checked in Lean.** The network is Stone's (1971); the conjecture that 2n − 1 rounds always suffice comes from Beneš (1975). It is true for n = 2, and for two-way
switches with n = 3 and 4, by earlier work of others. So every case is now decided. **What was still open** was the two-way case, the conjecture as Ngo and Du state it (2001),
and k ≥ 3 with n ≥ 4. The form for every k on the Open Problem Garden was already false: Chojecki (July 2026) settled k ≥ 3 with n = 3. How many rounds are needed in general stays
open; for 32 packets it is exactly 10. The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 24 December 2026: [doi:10.5281/zenodo.25907949](https://doi.org/10.5281/zenodo.25907949). This page is the current version.

**How to cite.** Marcos Martín Salvador, "The shuffle-exchange conjecture is false", conjecture-proofs, 24 December 2026, [doi:10.5281/zenodo.25907949](https://doi.org/10.5281/zenodo.25907949).

| | |
|---|---|
| Kind | Full resolution (a disproof) |
| Outcome | Disproved: for k = 2 and every n ≥ 5, and for every k ≥ 3 and n ≥ 3, by one explicit order for each size |
| Source | V. E. Beneš, "Proving the rearrangeability of connecting networks by group calculations", Bell System Tech. J. 54 (1975), 421–434; H. S. Stone, "Parallel processing with the perfect shuffle", IEEE Trans. Computers C-20 (1971), 153–161; as stated by V. Lioubimov, [Shuffle-Exchange Conjecture](http://www.openproblemgarden.org/op/shuffle_exchange_conjecture), Open Problem Garden (2009) |
| Machine check | **The whole proof.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 800 lines of Lean. See [machine check](#machine-check) |
| Review | The Lean statement was compared with Beneš's text, the Open Problem Garden page and Ngo and Du's statement by a Claude session that did not write it (24 December 2026), with test files of its own. It says what they ask. The same session ran the checker again and repeated the search for earlier work |
| New? | Fairly sure for two-way switches, and for k ≥ 3 with n ≥ 4. The case k ≥ 3, n = 3 is Chojecki's, so the form for every k was already false. See [is it new?](#is-it-new) |

## Overview

Take a pack of 2ⁿ packets in a row. A *perfect shuffle* cuts the row in two halves and interleaves them. After it, a column of
*switches* looks at places 1 and 2, places 3 and 4, and so on; each switch either swaps its two packets or leaves them. Shuffle and
switches together are one round. The same hardware is used again in every round, which is why Stone proposed this network in 1971 for parallel computers.

How many rounds are needed to bring the packets into any order one likes? Fewer than 2n − 1 rounds are never enough, for a simple reason. The
*shuffle-exchange conjecture* says that 2n − 1 rounds are always enough. That is the number of rounds of the network of Beneš, which has the same
number of switches, wired differently, and does reach every order.

For 8 and 16 packets the conjecture is true. It was believed in general: Ohta (2023) lists the network of nine rounds for 32 packets among those known to reach
every order, and writes that "it appears that the conjecture is correct for any value of n". Proofs for all n were published: Feng and Seo (1994), found incomplete by
Kim, Yoon and Maeng (1997); Bashirov (2001), which the Open Problem Garden calls flawed, though not refuted in print; and Çam (2003), refuted by Bao, Hwang and Li (2006).
**This page shows that the statement itself is false from 32 packets on.** For 32 packets, numbered 0 to 31, one
order that nine rounds cannot reach sends packet 0 to place 0, packet 1 to place 12, packet 2 to place 16, and so on:

```
 0 12 16  4  8 24 20 28    1  5 17 13  9 25 21 29    2  6 18 14 10 26 22 30    3  7 19 15 11 27 23 31
```

Such orders are rare: more than a thousand random orders of 32 packets were tried by computer, and nine rounds were enough for each of them. If the
places of packets 1 and 3 are exchanged in the order above, nine rounds are enough for it too.

It was known that 3n − 4 rounds always suffice (Varma and Raghavendra, 1988), and 3n − 5 for n ≥ 4 (Ngo and Du, 2000, from the case n = 4). So 32 packets need exactly 10 rounds. For n ≥ 6 the number lies between 2n and 3n − 5.

## The statement as printed

V. Lioubimov, "Shuffle-Exchange Conjecture", Open Problem Garden, posted on 27 November 2009, read on 24 December 2026. The page defines d(k, n) for k, n ≥ 2 as the
smallest d ≥ 2 for which the symmetric group 𝔖 on all words of length n over an alphabet of k letters equals

> (σ𝔊)^d := σ𝔊σ𝔊…σ𝔊 (d times),

where σ is the shuffle σ(x₁x₂…xₙ) = x₂…xₙx₁, and 𝔊, the exchange group, consists of all permutations of the words that preserve their first n − 1 letters. The conjecture:

> d(k,n) = 2n − 1, for all k, n ≥ 2.

A place in the row is a word, its number written in base k; σ is the perfect shuffle, and 𝔊 is one column of switches. The page says that the question goes back to Stone and Beneš, and that
the case k = 2 has had most of the attention.

Beneš (1975, section VI) puts the same wiring between all columns of switches. He calls d + 1 the fewest columns in which every input switch can reach every output switch, and
conjectures, for any wiring, that 2d + 1 columns reach every order and that fewer do not. For the shuffle on kⁿ places d = n − 1, so 2n − 1 columns, with 2n − 2 shuffles between them.
That is (σ𝔊)^(2n−1) with one shuffle taken off the front, so it reaches every order exactly when (σ𝔊)^(2n−1) does. His conjecture for any wiring was refuted in July 2026 (Chojecki; A. A. Raoui on Zenodo). Ngo and Du (2001)
state the two-way case: Beneš "conjectured in 1975 that 2n-1-stages are necessary and sufficient for shuffle-exchange networks to route all N! (N = 2^n) perfect matchings".

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> for every n ≥ 5, (σ𝔊)^(2n−1) is not the set of all permutations of the words of length n over 2 letters; and for every k ≥ 3 and every n ≥ 3, (σ𝔊)^(2n−1) is not
> the set of all permutations of the words of length n over k letters.

Reading choices:

- **d(k, n) itself is not in the Lean statement.** If (σ𝔊)^d is everything, then so is (σ𝔊)^(d+1). So the claim says d(k, n) ≥ 2n, and the conjectured value 2n − 1 is wrong.
- **Shuffle first or switches first** makes no difference to whether everything is reached; the proof begins with this (`stages_univ` in [`Columns.lean`](Columns.lean)).
- **The orders are explicit** in the proof ([`OrderTwo.lean`](OrderTwo.lean), [`BigSwitches.lean`](BigSwitches.lean)); the claim only says that there is one.
- **The cases in which the conjecture is true** are other people's theorems and are not proved here.

[`Checks.lean`](Checks.lean) proves small facts that would fail if the definitions were wrong: the shuffle moves the first letter to the end, a switch changes only the last letter, and
for four packets three rounds reach every order and two do not.

## Idea of the proof

**Columns.** Write the input place of a packet as a word a₁…aₙ and its output place as b₁…bₙ. A round drops the first letter and appends a new one. So 2n − 1 rounds
realise an order exactly when one can choose n − 1 middle letters m₁, …, mₙ₋₁ for each packet so that in

```
a₁ … aₙ  m₁ … mₙ₋₁  b₁ … bₙ
```

every n consecutive columns tell all packets apart. (Linial and Tarsi studied the question in this form in 1989.)

**Switches with three or more legs.** Group the packets into bundles by their last two input letters. Choose the order so that each bundle stays
together: its packets agree in their first two output letters too. The windows that contain only aₙ, or only b₁, then force certain bundles to use exactly the same set of middle words. Now exchange the
outputs of one packet x of one bundle and one packet y of another. The set of middle words of a third bundle is then forced to be the old set with the word of x
replaced by the word of y. But by the windows with two input letters, or two output letters, each such set contains every word exactly once if m₁ is left out, and also if mₙ₋₁ is left out. A set like that is determined by all its members but one. So x and y have the
same middle word, and this contradicts the choice of the bundles. For n = 3 this is Chojecki's argument; the letters in between are carried along and change nothing.

**Two-way switches.** With two letters there are too few bundles for that, and the conjecture is true for n = 3 and 4. Use the last three input letters, so eight bundles. The windows with
one and two outer letters force mₙ₋₁ = m₁ + (a function of m₂, …, mₙ₋₂) + (a bit that depends on the bundle), and force bundles to share their
middle words as before. Again exchange the outputs of one x and one y. The windows on the input side now say that x and y agree in all of m₁, …, mₙ₋₃ and so differ in mₙ₋₂. The windows on the
output side say that they agree in all of m₃, …, mₙ₋₁. **For n ≥ 5 the letter mₙ₋₂ is on the second list, a contradiction.** For n = 4 it is not, and there the conjecture is true.

The full argument is one page for each part: [`PROOF.md`](PROOF.md).

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 24 December 2026
(`tools/check_lean.sh shuffle_exchange --trusted-ref main --require-sandbox`, about two minutes), printed:

```
ACCEPTED  slug=shuffle_exchange  result : Claim  (Claim as defined in conjectures/shuffle_exchange/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 6b78a9b2818a0214   proof sha256: 0d68ca6f9e79a654   files:Statement CoreTwo Columns OrderTwo TwoWay CoreK BigSwitches Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

| File | What it proves |
|---|---|
| [`Columns.lean`](Columns.lean) | from a routing to the columns, for all k and n |
| [`CoreTwo.lean`](CoreTwo.lean), [`OrderTwo.lean`](OrderTwo.lean), [`TwoWay.lean`](TwoWay.lean) | two-way switches: the argument, the order, the two put together |
| [`CoreK.lean`](CoreK.lean), [`BigSwitches.lean`](BigSwitches.lean) | three or more legs: the argument; the order and the rest |
| [`Checks.lean`](Checks.lean) | small tests of the definitions |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` |

The order of 32 packets was also tested without Lean, by two programs that describe the network in different ways and with two SAT solvers: nine rounds do not reach it, ten do
([`scripts/`](scripts/)).

## Is it new?

**Fairly sure for two-way switches,** the case studied since Stone and the conjecture as Ngo and Du state it, and for k ≥ 3 with n ≥ 4. No counterexample and no claim of one was found for these cases. The case k ≥ 3, n = 3 was known.

**What was searched**, on 24 December 2026: arXiv, zbMATH Open, OpenAlex, Zenodo and Hexagon by topic; GitHub (code, commits, issues and repositories) and the public collections and registries of machine-found
proofs listed in [the prior-art note](../../docs/prior-art.md); general web searches; the Open Problem Garden page and its bibliography.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The network; n² rounds suffice | Stone | 1971 |
| The conjecture is true for n = 3, k = 2 | Raghavendra and Varma; Linial and Tarsi; others | 1987 on |
| At most 3n − 4 rounds are needed for k = 2 | Varma and Raghavendra | 1988 |
| A published proof of the conjecture for k = 2 (Feng and Seo 1994) is incomplete | Kim, Yoon and Maeng | 1997 |
| The conjecture is true for n = 4, k = 2; so at most 3n − 5 rounds for n ≥ 4 | Raghavendra (by computer); Ngo and Du; Dai and Shen | 1995, 2000, 2008 |
| The published proof of the conjecture for k = 2 (Çam 2003) is wrong | Bao, Hwang and Li, Theoret. Comput. Sci. 352 | 2006 |
| Nine rounds for 32 packets listed as known to reach every order (not tested there) | Ohta, WSEAS Trans. Circuits Syst. 22 | 2023 |
| **The conjecture is false for n = 3 and every k ≥ 3**, where 6 rounds are needed | Chojecki, [arXiv:2607.15296](https://arxiv.org/abs/2607.15296) | July 2026 |
| Beneš's conjecture for any wiring is false (other wirings, not the shuffle) | Chojecki, same paper; A. A. Raoui, Zenodo 21287099 | July 2026 |
| A Lean proof that the conjecture fails for k = 3, n = 3 | the public collection lefttosolve2/open-math-agents | November 2026 |

Part 2 here extends Chojecki's argument to longer words. Part 1 needed a different order and a different last step.

**Not readable:** the papers of Stone, Çam, Bao–Hwang–Li, Feng–Seo, Kim–Yoon–Maeng, Bashirov, Varma–Raghavendra and Ngo–Du, which are cited through the Open Problem Garden page,
Chojecki's paper, abstracts and zbMATH reviews; MathSciNet. Beneš's paper (archive.org scan) and Ohta's were read. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`scripts/`](scripts/): programs that build the orders and test them.
- [`result.json`](result.json): the data for the front page.
