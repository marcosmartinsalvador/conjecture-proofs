# Dudeney's round table problem: a seating plan for every number of people

**Theorem.** For every n ≥ 3, the same n people can be seated at a round table on
(n − 1)(n − 2)/2 days so that every person sits between every two others on exactly one day. In
the language of graphs: the complete graph $`K_n`$ has a set of Hamilton cycles in which every
path with two edges occurs exactly once.

**The whole theorem is checked in Lean.** H. E. Dudeney posed the problem in 1905. For even n it
was solved by M. Kobayashi, Kiyasu-Zen'iti and G. Nakamura in 1993. **New here is every odd n**:
only special odd numbers were known before, and a survey of 2019 names 51 and 53 as the smallest open
ones. The proof and the Lean version were made with Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [a program that prints the plans](plan.py)

**Archived copy.** Zenodo, version 1 of 22 December 2026: [doi:10.5281/zenodo.25907943](https://doi.org/10.5281/zenodo.25907943). This page is the current version.

**How to cite.** Marcos Martín Salvador, "Dudeney's round table problem", conjecture-proofs, 22 December 2026, [doi:10.5281/zenodo.25907943](https://doi.org/10.5281/zenodo.25907943).

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved: for every n ≥ 3 there is a plan of (n − 1)(n − 2)/2 days in which every person sits between every two others exactly once |
| Source | H. E. Dudeney, [*Amusements in Mathematics*](https://www.gutenberg.org/ebooks/16713) (1917), no. 273, first posed for six people in the *Daily Mail* in October 1905. Called unsettled for odd n by M. Kobayashi, B. McKay, N. Mutoh and G. Nakamura, J. Combin. Math. Combin. Comput. 75 (2010) 167–174, and by N. Mutoh, [J. Combin. Des. 34 (2026) 388–409](https://doi.org/10.1002/jcd.70017) |
| Machine check | **The whole theorem, odd and even n.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 10,500 lines of Lean in 43 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with Dudeney's text by a separate session that did not write it (22 December 2026). It says what he asks |
| New? | Odd n: found nowhere. Even n: known since 1993. So partly anticipated. See [is it new?](#is-it-new) |

## Overview

Six friends dine at a round table on ten days. Can they change places so that nobody ever has the
same two neighbours twice? Henry Ernest Dudeney, the English inventor of puzzles, asked this in the
*Daily Mail* in October 1905, and then for any number of people.

Take one of n people. The other n − 1 form (n − 1)(n − 2)/2 pairs, and on each day the person sits
between one of them. So a plan without a repetition has at most (n − 1)(n − 2)/2 days, and if it has that
many, every person sits between every two others exactly once. Dudeney asks for a plan of this full
length. For five people it has six days:

```
0 4 1 2 3     1 4 2 0 3     2 4 0 1 3     0 1 2 4 3     1 2 0 4 3     2 0 1 4 3
```

Mathematicians call such a plan a *Dudeney set*: a set of Hamilton cycles of the complete graph
$`K_n`$ in which every path with two edges occurs exactly once.

In *The Canterbury Puzzles* (no. 90) Dudeney wrote that the odd numbers "are extremely difficult", that he had at last
discovered "a subtle method for solving all cases", and that he had written out plans for every number up to 25. There and in
*Amusements in Mathematics* he printed plans for up to twelve people but not the method, and he left his readers the case of 13,
"an extraordinarily hard nut".

Even n was settled in 1993. For odd n, plans were known for n = 2^e + 1, for n = p + 2 with p a
prime that satisfies certain conditions, and for some single numbers. **This page settles the odd numbers, and with them the
problem.** The same construction also gives a new proof for the even ones.

The program [`plan.py`](plan.py) prints the plan for any number of people. For 13 people it needs six
starting days:

```
$ python3 plan.py 13 --starts
Add 0, 1, ..., 10 (mod 11) to the numbers of these 6 days; A and B stay the same:
0 B 1 10 8 3 6 5 4 7 2 9 A
0 7 4 10 1 8 3 2 9 5 6 B A
0 3 8 B 4 7 9 2 5 6 1 10 A
0 5 6 8 3 B 9 2 10 1 4 7 A
0 9 2 1 10 6 5 B 7 4 3 8 A
0 1 10 B 2 9 3 8 4 7 5 6 A
```

Adding 0 to 10 to the numbers gives the 66 days.

## The statement as printed

H. E. Dudeney, *Amusements in Mathematics* (1917), no. 273, "The Round Table"
([Project Gutenberg](https://www.gutenberg.org/ebooks/16713)):

> Seat the same *n* persons at a round table on (*n* − 1)(*n* − 2)/2 occasions so that no person shall ever have the
> same two neighbours twice. This is, of course, equivalent to saying that every person must sit once, and once
> only, between every possible pair.

The modern form, from M. Kobayashi, B. McKay, N. Mutoh and G. Nakamura, "Black 1-factors and Dudeney sets",
J. Combin. Math. Combin. Comput. 75 (2010) 167–174:

> A set of Hamilton cycles in the complete graph Kₙ is called a Dudeney set if every path of length two lies on exactly
> one of the cycles. It has been conjectured that there is a Dudeney set for every complete graph. It is known that there
> exists a Dudeney set for Kₙ when n is even, but the question is still unsettled when n is odd.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), importing only Mathlib). `Claim` says:

> for every n ≥ 3 there are (n − 1)(n − 2)/2 seatings of n people such that, for every three
> different people x, y, z, there is exactly one day on which y sits between x and z.

A *seating* is a one-to-one correspondence between the chairs and the people. The chairs are the integers mod n, so chair i
is next to the chairs i − 1 and i + 1. *y sits between x and z* means that the two chairs next to y's are taken by x and z, on
either side.

Reading choices:

- **Which of Dudeney's two sentences.** `Claim` is the second one, "once, and once only, between every possible pair". The first, "no
  person shall ever have the same two neighbours twice", is the same for this number of days; Dudeney says "of course", and
  [`Checks.lean`](Checks.lean) proves it (`dudeneys_words`).
- **The number of days.** (n − 1)(n − 2)/2 is as many as there can be: [`Checks.lean`](Checks.lean) also proves that no plan
  without a repetition is longer (`no_longer`).
- **Seatings and Hamilton cycles.** A seating is a Hamilton cycle together with a starting chair and a direction, and neither matters
  for who sits between whom.

## Idea of the proof

**Turning a few starting days.** Write m = 2r + 1, and take as people the numbers mod m and one more, ∞. Pair the people as
F = {x, −x}, with 0 and ∞ together. If M is another way to pair them all up, F and M together may form one single round,
F-pairs and M-pairs in turn. Each such round gives m days by adding 1, 2, 3, … to all numbers.

**The first point: almost anything works.** Let U be the pairs of people whose sum mod m, written as a number from 0 to 2r, is odd (and ∞ with x if 2x is odd in this
sense). Split U in any way into r pairings that each form one round with F. Then the
rm days are a plan for 2r + 2 people. Every path of two edges is counted once, because it becomes a path with an F-pair
in two ways, and of the two sums s and −s exactly one is odd. If moreover each of the pairings
contains a pair with sum 1, one more person can be put inside these pairs, and this gives a plan for 2r + 3 people. In
earlier work the pairings were rigid, all pairs with a fixed sum for example, and that forced conditions on m such as being a prime. Here
only a splitting of U is needed, and there is a lot of freedom.

**Splittings from a circular order.** Put 1, 2, …, r on a circle in some order. If the order fits the signs, the zigzag
pattern of Walecki splits U into r pairings which all form one round with F. For r odd, for instance, any order of the blocks
{1, 2}, {3, 4}, … will do. That proves the theorem for even n.

**One exchange.** For odd n every pairing must contain a pair with sum 1. The orders are chosen so that just one
pairing Q has none, while another, P, has two. Then P and Q are exchanged on a part of the people that is closed under
both. After that both have one. The only question is whether both still form a single round. When r is not divisible by 4, this comes down to
a walk along the blocks and a counter mod 3, and sixteen families of orders together with fourteen single orders make the counter
come out right. When r is divisible by 4 the order is fixed and the two new rounds are written down. Eleven small odd numbers are done by
lists.

The full argument is in [`PROOF.md`](PROOF.md).

## Machine check

**The whole proof is checked in Lean.** The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this
repository on 22 December 2026 (`tools/check_lean.sh dudeney_round_table --trusted-ref main --require-sandbox`, about
17 minutes), printed:

```
ACCEPTED  slug=dudeney_round_table  result : Claim  (Claim as defined in conjectures/dudeney_round_table/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: b3501184a7141b04   proof sha256: afd80c96c812a036   files:Statement Count Cycle Reduction Scheme OddOrder OddSwap OddGood OddDone Odd01 Odd02 Odd03 Odd04 Odd05 Odd06 Odd07 Odd08 Odd09 Odd10 Odd11 Odd12 Odd13 OddSmall TwoOrder Strand TwoSwap TwoGood TwoDone Two01 Two02 Two03 AnyOrder AnySwap Four FourRound FourDone Eight EightRound EightDone Raw Small Checks Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The same fingerprints were printed in the repository where the work was done, and `REVIEW.md` in the last line is the review
file there. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim`
says what the source asks is a judgement made by reading [`Statement.lean`](Statement.lean) next to the source.

How the Lean proof follows [`PROOF.md`](PROOF.md):

| File | What it proves | `PROOF.md` |
|---|---|---|
| [`Count.lean`](Count.lean), [`Cycle.lean`](Cycle.lean) | counting paths instead of checking "exactly once"; rounds | section 1 |
| [`Reduction.lean`](Reduction.lean) | Proposition 1, and the exchange (Proposition 3) | sections 1 and 3 |
| [`Scheme.lean`](Scheme.lean) | Proposition 2, splittings from a circular order | section 2 |
| [`OddOrder.lean`](OddOrder.lean), [`OddSwap.lean`](OddSwap.lean), [`OddGood.lean`](OddGood.lean), [`OddDone.lean`](OddDone.lean) | n = 4h + 5: the two new rounds, from conditions on the order alone | section 4 |
| `Odd01.lean` to `Odd13.lean`, [`OddSmall.lean`](OddSmall.lean) | the thirteen families and fourteen single orders for n = 4h + 5 | section 4 |
| [`Strand.lean`](Strand.lean), [`TwoOrder.lean`](TwoOrder.lean), [`TwoSwap.lean`](TwoSwap.lean), [`TwoGood.lean`](TwoGood.lean), [`TwoDone.lean`](TwoDone.lean), `Two01.lean` to `Two03.lean` | the same for n = 4h + 3 with h odd | section 5 |
| [`AnyOrder.lean`](AnyOrder.lean), [`AnySwap.lean`](AnySwap.lean), [`Four.lean`](Four.lean), [`FourRound.lean`](FourRound.lean), [`FourDone.lean`](FourDone.lean), [`Eight.lean`](Eight.lean), [`EightRound.lean`](EightRound.lean), [`EightDone.lean`](EightDone.lean) | r divisible by 4 | section 6 |
| [`Raw.lean`](Raw.lean), [`Small.lean`](Small.lean) | the small numbers, by lists that Lean checks | section 7 |
| [`Checks.lean`](Checks.lean) | Dudeney's own words are the same as `Claim`; no plan is longer | |
| [`Proof.lean`](Proof.lean) | `theorem result : Claim` | section 7 |

The program [`plan.py`](plan.py) is a second, independent test. It builds the plans as [`PROOF.md`](PROOF.md) says and then counts, without using the
method, who sat between whom. It was run for every number of people from 3 to 300.

## Is it new?

**Every odd n: found nowhere. Every even n: known since 1993. So the grade is "partly anticipated".**

**Who calls it open for odd n.** Kobayashi, McKay, Mutoh and Nakamura in 2010, in the words quoted above; the survey by Kobayashi, Kotani,
Mutoh and Nakamura (2019), which gives n = 51 and 53 as the smallest open cases; and N. Mutoh in a paper accepted in April 2026,
which says that existence has been proved for even n, for n = 2^k + 1, for some n = p + 2 and for single numbers.

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The problem; plans for up to 12 people | Dudeney, *Daily Mail*; *The Canterbury Puzzles*, no. 90; *Amusements in Mathematics*, no. 273 | 1905 to 1917 |
| n = q + 1 for q a power of a prime | Nakamura, Kiyasu-Zen'iti and Ikeno, Comment. Math. Univ. St. Paul. 29 | 1980 |
| **Every even n** | Kobayashi, Kiyasu-Zen'iti and Nakamura, [J. Combin. Theory Ser. A 63, 26–42](https://doi.org/10.1016/0097-3165(93)90022-z) | 1993 |
| n = 2^e + 1; n = p + 2 for a prime p under conditions; and single odd numbers such as 11, 23, 27, 75 and 91 | several papers of Heinrich, Kiyasu-Zen'iti, Kobayashi, McKay, Mutoh and Nakamura, listed in the survey, J. Combin. Math. Combin. Comput. 109, 47–59 | 1991 to 2010 |
| **Turning a few starting rounds, and putting one more person inside suitable pairs**, which is how the proof here begins too | Kobayashi, Nakamura and their co-authors | 1991 to 2010 |

What was not found before is that any splitting of U will do, the splittings from circular orders, and the exchange that repairs
the one bad pairing (sections 1 to 6 of [`PROOF.md`](PROOF.md)). The proof for even n is different from the one of 1993.

**What was searched**, on 22 December 2026, before the proof and again after it:

- arXiv, zbMATH Open, OpenAlex and Zenodo, under every name that the problem has had (Dudeney set, round table problem, Kotzig's perfect sets,
  coverings of 2-paths by Hamilton cycles, perfect sets of Euler tours);
- GitHub (code, commits, issues, pull requests and repositories), the public collections and registries of machine-found proofs listed in
  [the prior-art note](../../docs/prior-art.md), and the Lean statements of `google-deepmind/formal-conjectures`, which do not have this problem;
- Google Scholar;
- general web searches.

Read in full: the paper of 1993, the survey of 2019, the paper of 2010 and Mutoh's paper of 2026.

**Not searched, or not readable:** MathSciNet; the paper of 1991 (Heinrich, Kobayashi and Nakamura, Discrete Math. 92) and parts of three papers of 1995 to 2002 on n = p + 2,
which are known here through the survey; Japanese journals beyond their titles. If you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
  Small programs wrote `Odd01.lean` to `Odd13.lean`, `Two01.lean`, `Two02.lean` and the lists; they are not included, since nothing rests on them.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`plan.py`](plan.py): prints the plan for any number of people and checks it. It reads the orders and lists from the Lean files.
- [`result.json`](result.json): the data for the front page.
