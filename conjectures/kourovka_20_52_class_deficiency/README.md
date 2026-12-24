# Kourovka problem 20.52: the odd half

**Partial result, checked in Lean, and cited in the Kourovka Notebook.** For every odd m, and every m in which 2 occurs to an odd power, there is a non-abelian group G of odd order with |G| − k(G) = 16m. The problem asked for such a group for every m, and **the answer to that is no, by others**: no group of odd order works for m = 2¹⁴ = 16384. That was announced on 28 November 2026, the day after this page, and proved in Lean by two people on 15 December. See [the full answer](#the-full-answer-by-others).

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [the full answer, by others](#the-full-answer-by-others)

**Archived copy.** Zenodo, version 1 of 5 December 2026: [doi:10.5281/zenodo.24858377](https://doi.org/10.5281/zenodo.24858377). This page is the current version.

**How to cite.** Marcos Martín Salvador, "Kourovka problem 20.52: the odd half", conjecture-proofs, 27 November 2026, [doi:10.5281/zenodo.24858377](https://doi.org/10.5281/zenodo.24858377).

| | |
|---|---|
| Kind | Partial result. The problem as a whole has been answered (no) by others |
| Outcome | Yes for every odd m and every m in which 2 occurs to an odd power. As a whole the answer is no: m = 2¹⁴ is impossible (others, November and December 2026) |
| Source | [*Unsolved Problems in Group Theory. The Kourovka Notebook*, No. 21, edited by E. I. Khukhro and V. D. Mazurov, arXiv:1401.0300v50 (November 2026), problem 20.52, posed by D. MacHale](https://arxiv.org/abs/1401.0300) |
| Machine check | Lean 4.36.0 with Mathlib v4.36.0; accepted on 2026-11-27 |
| New? | Partly anticipated: every case up to 2¹¹⁹ was published first; the infinite family is new. See [is it new?](#is-it-new) |
| Registry | [PALOMAR-2026-11-27-000085](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-27-000085&version=1) on the Palomar registry, registered on 2026-11-27. Palomar checked the proof again itself; its review is automated, not a mathematician's. The registered files are in [conjecture-proofs-palomar](https://github.com/marcosmartinsalvador/conjecture-proofs-palomar/tree/cc2c9abe671ff1219cd8d573aeac3436ff1dd176/kourovka_20_52_class_deficiency) |

## Overview

For a group G of odd order, the number of elements minus the number of conjugacy classes is always a multiple of 16 (Burnside). The problem asks whether every multiple 16m is reached by some non-abelian group of odd order.

**What is proved.** Yes for every odd m, and for every m in which 2 occurs to an odd power (m = 2, 6, 8, 10, 14, 18, 22, 24, …). That is five sixths of all m. One family of groups does it.

**What is not proved.** Anything for m = 4, 12, 16, 20, 28, … (2 to an even power, at least 2), beyond what was already known.

### The full answer, by others

The problem asks whether every m > 0 occurs. It does not: m = 2¹⁴ = 16384 is impossible, and it is the smallest one that is. This agrees with the result here, since 14 is even.

- **H. Jiao**, GitHub repository [`MortisQAQ/kourovka-20-52`](https://github.com/MortisQAQ/kourovka-20-52), 28 November 2026: the first public claim, an unrefereed note, that no group of odd order has |G| − k(G) = 16 · 2¹⁴ and that every smaller positive multiple of 16 occurs.
- **Lean proofs**, all of m = 2¹⁴ being impossible: [`SohaibAli9/math-research`](https://github.com/SohaibAli9/math-research) (15 December 2026, [PALOMAR-2026-12-18-000152](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000152)); [`tonerio/kourovka_20_52_disproof`](https://github.com/tonerio/kourovka_20_52_disproof) (15 December 2026, [PALOMAR-2026-12-18-000126](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000126)), which also proves that every smaller m occurs; and [`Presencis-com/kourovka-20-52-disproof`](https://github.com/Presencis-com/kourovka-20-52-disproof) (17 December 2026).
- Google DeepMind's collection `formal-conjectures` has [marked the problem as disproved](https://github.com/google-deepmind/formal-conjectures/commit/8bbd284598464d7935ef944a22d88a0669a2c265) since 21 December 2026.

These proofs were not run again here. What stands from this page is the positive half: one family of groups that works for five sixths of all m.

## The statement as printed

*Unsolved Problems in Group Theory. The Kourovka Notebook*, No. 21, edited by E. I. Khukhro and V. D. Mazurov, arXiv:1401.0300v50 (November 2026), problem 20.52, posed by D. MacHale.

> **20.52.** A famous result of Burnside states that if $k(G)$ is the number of
> conjugacy classes of a finite group $G$ of odd order, then $|G|- k(G)$ is
> divisible by 16. Is it true that for every integer $m > 0$ there exists a
> finite non-abelian group $G(m)$ of odd order such that
> $|G(m)| - k(G(m)) = 16m$? *D. MacHale*

## What is proved

`Statement.lean` defines `Attained m`: there is a type `G` with a group
structure, finite, with `Nat.card G` odd, with two elements that do not
commute, and with `Nat.card G = Nat.card (ConjClasses G) + 16 * m`. `Claim`
says: every `m > 0` that is odd, or with `padicValNat 2 m` odd, is attained.

How the definitions compare with the Notebook:

- `Claim` is **not** the problem. The problem asks for every `m > 0`; `Claim`
  covers odd `m` and `m` in which 2 occurs to an odd power. Nothing is said
  about `m = 4, 12, 16, 20, ...`. For every `m > 0` the statement is false
  ([others](#the-full-answer-by-others)).
- "Non-abelian" is `∃ x y, x * y ≠ y * x`. "Odd order" is `Odd (Nat.card G)`
  together with `Finite G`. `k(G)` is `Nat.card (ConjClasses G)`, Mathlib's
  type of conjugacy classes. The equation is written with `+` because natural
  subtraction would hide nothing here (k(G) <= |G|) but is easier to misread.
- `G : Type` (the lowest universe) is no loss: every finite group has a copy
  there, and the claim is an existence statement.
- `padicValNat 2 m` is the exponent of 2 in `m` (Mathlib's definition; in this
  Mathlib it equals `multiplicity 2 m` by `Nat.padicValNat_def`).

`Proof.lean` (about 290 lines): Part 1 builds the group on triples
`(x, y, s)` in `Z/n x Z/a x Z/3` with `(x,y,s)(x',y',t) = (x + u^s x', y + y',
s + t)`. Part 2 counts commuting pairs, `a^2 (n^2 + 8n)` (`card_comm`), by
splitting on `(s, t)`: `n^2` pairs `(x, x')` for `s = t = 0` and `n` otherwise,
because `1 - u` and `1 - u^2` are units (their product is 3). Mathlib's
`card_comm_eq_card_conjClasses_mul_card` turns that into `3 k(G) = a (n + 8)`.
Part 3 (`attained_of`, `result`) plugs in `n = 7, u = 2` for odd `m` and
`n = 12y^2 + 1, u = 6y^2 + 3y, y = 2^i` for `m = 2^(2i+1) b`.

A guard the checker does not give: `check.g` builds the same groups in GAP for
j = 1, 3, ..., 11 and gets the same class numbers.

## Idea of the proof

Write m = 2ʲa with a odd. If a group G works for m, then G × ℤ/a′ works for ma′ (a′ odd), so the question is exactly whether 2ʲ⁺⁴ has the form |G| − k(G) for every j ≥ 0.

Take an odd n and a residue u of multiplicative order 3 modulo n for which 1 − u and 1 − u² are units (their product is 3). Let ℤ/3 act on ℤ/n by multiplication by u and form G = (ℤ/n ⋊ ℤ/3) × ℤ/a with a odd. Counting commuting pairs gives a²(n² + 8n), so 3·k(G) = a(n + 8), and therefore

$$|G| - k(G) = 3an - \frac{a(n+8)}{3} = \frac{8a(n-1)}{3}.$$

- n = 7, u = 2 gives 16a: every odd m.
- n = 12y² + 1, u = 6y² + 3y with y = 2ⁱ gives 32ay² = 16 · 2²ⁱ⁺¹ · a: every m in which 2 occurs to the odd power 2i + 1.

`check.g` builds the same groups in GAP for j = 1, 3, …, 11 and gets the same class numbers; its output is in `check_output.txt`.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh) printed:

```
ACCEPTED  slug=kourovka_20_52_class_deficiency  result : Claim  (Claim as defined in conjectures/kourovka_20_52_class_deficiency/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: fd8e24fd1fb928ba   proof sha256: 52426f813183083e   files:Statement Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

This says that Lean's kernel accepts `result : Claim`, that the proof rests on no axioms beyond the three standard ones, and which versions were used. It does not say that `Claim` is a faithful reading of the source; that was compared by hand in a separate review, and the reading choices are listed above. See [how results are checked](../../docs/verification.md).

## Is it new?

**Partly anticipated.** Several groups worked on this problem in the same weeks. For the half proved here, the search of 2 December 2026 found:

- **Alper Ferudun**, "Groups of Odd Order with Conjugate Deficiency 16m (Kourovka Notebook Problem 20.52)", Zenodo, 27 October 2026, [DOI 10.5281/zenodo.23685551](https://doi.org/10.5281/zenodo.23685551), an unrefereed note. It reduces the question to m = 2ʲ, as the 2013 paper below does, and gives a group for every j ≤ 13 and, by a computer-assisted search with certificates, for every j ≤ 120 except 14, 34 and 64. That includes every odd j up to 119, so every m in which 2 occurs to an odd power, up to 2¹¹⁹, was settled there first. Its groups for odd j ≤ 13 include the family used here (C_N ⋊ C₃ with N = 3·2ʲ⁺¹ + 1), but it checks each case separately and says that no family covering all j is known to it. What is new here is the proof that the family works for every odd j, so for infinitely many values (first new case: j = 121), with a Lean proof.
- **`TRBF/kogaion`**, a public repository, file `problems/kourovka-20-52-machale-order-minus-classes/lit_check.md`, committed on 27 November 2026 at 15:31 UTC: it states the same family for every odd j, with the same reason (−3 is a square modulo every prime factor of N). That is the same day as the proof here (accepted by the checker at 15:27 UTC, public at 17:20 UTC), and the two were found independently.
- **The Kourovka Notebook** itself, [arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300) (30 November 2026), now has a "Comment of 2026" under problem 20.52 saying that a group exists for every odd m and every m in which 2 occurs to an odd power, citing this result and this repository.

**The grade before 2 December 2026 was "fairly sure; the proof is short"**, on this record. The question comes from a 2013 paper: S. M. Buckley and D. MacHale, "Conjugate deficiency in finite groups", Irish Math. Soc. Bulletin 71 (2013), 13 to 19, Problem 5. That paper was read in full. It already gives a group for every m below 512, by nine single examples, so below 512 nothing here is new. Four of those examples are the first groups of the family used here, but the paper says it sees no clear enough pattern, and does not have the family. What seemed to be added here was that pattern: one proof for all odd powers of two, with first new value m = 512. Ferudun's note, found later, moves the first new case to j = 121.

Another public project, `JUrban/kour1`, read the 2013 paper, checked every group of odd order up to 1727 and found every m ≤ 64. Its notes describe the same kind of group for m = 1, 2, 4, 8, 16, 32 and say that the general question remains unresolved there. Those notes are how the 2013 paper was found for this result. At the time no other public project was found with an answer; see [the full answer](#the-full-answer-by-others) for those that came later.

On 2 December 2026 the papers that cite the 2013 paper were also searched, through a citation index: there are three (2015, 2016 and an August 2026 preprint on Kourovka problem 21.88), and none is on this question. MathSciNet was not searched.

What was searched, and what could not be, is in [the prior-art note](../../docs/prior-art.md). No search can show that nobody did this before; if you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Proof.lean`](Proof.lean): the proof, `theorem result : Claim`
- [`Statement.lean`](Statement.lean): the statement, as a Lean definition `Claim : Prop`
- [`check.g`](check.g): a GAP script that rebuilds the groups and counts their classes (not part of the Lean proof)
- [`check_output.txt`](check_output.txt): the output of `check.g`
- [`result.json`](result.json): the data behind this result's entry in the catalogue
