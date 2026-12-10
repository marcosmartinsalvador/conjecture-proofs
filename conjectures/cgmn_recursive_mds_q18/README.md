# A recursively differentiable quasigroup of order 18

**Partial result, checked in Lean: the last open case of the Couselo–González–Markov–Nechaev conjecture.** There is a full recursive [4, 2, 3]₁₈ code, that is, a quasigroup of order 18 whose recursive derivative is again a quasigroup. Only this case, q = 18, is proved here. Every other case of the conjecture was settled earlier by other people (one of them in a note that is not refereed), so with those results the conjecture holds for every q ∉ {2, 6}. What rests on others, and what could not be read, is set out in the [overview](#overview).

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

| | |
|---|---|
| Kind | Partial result: the case q = 18 of the conjecture, which was the last open case |
| Outcome | Case q = 18 proved; with the earlier cases cited below, the conjecture holds for every q ∉ {2, 6} |
| Source | [E. Couselo, S. González, V. T. Markov, A. A. Nechaev, "Recursive MDS-codes and recursive differentiable quasigroups", Discrete Math. Appl. 8(3) (1998) 217–245](https://doi.org/10.1515/dma.1998.8.3.217); conjecture as stated by [P. I. Klimov, arXiv:2604.01105v2 (16 June 2026)](https://arxiv.org/abs/2604.01105) |
| Earlier cases (not from here) | All q except 2, 6, 14, 18, 26, 42: Couselo, González, Markov, Nechaev (1998). q = 42: Markov, Nechaev, Skazhenik, Tveritinov (2008/09). q = 26: Klimov (2026). q = 14: Nithil R, [Zenodo note](https://doi.org/10.5281/zenodo.21499739) (23 July 2026), not refereed |
| Machine check | Lean 4.36.0 with Mathlib v4.36.0; accepted on 2026-12-05, and again on 2026-12-10 after a comment was corrected. The Lean statement is the case q = 18 only |
| How the table was found | A computer search (SAT solver, a few seconds) in a family of tables that the q = 14 note had set up and named as the natural next step for order 18 |
| New? | Fairly sure, with one small gap: Russian-language literature could not be searched in full. See [is it new?](#is-it-new) |

## Overview

A *full 2-recursive code* of length 4 over an alphabet Ω with q letters is built from one rule f : Ω × Ω → Ω. Its words are (a, b, c, d) where a and b are arbitrary, c = f(a, b) and d = f(b, c): each letter after the second is computed from the two before it, always with the same rule. There are q² words. Such a code is called a [4, 2, 3]_q code when any two of its words differ in at least 3 of the 4 places, which is the best possible for q² words of length 4 (an MDS code).

Couselo, González, Markov and Nechaev showed in 1998 that this happens exactly when f is a quasigroup operation (its table is a Latin square) and so is its *recursive derivative*, the operation a ∗₁ b = b ∗ (a ∗ b). Such an f is called a *recursively differentiable quasigroup*. No [4, 2, 3]_q code of any kind exists for q = 2 or q = 6, because there is no pair of orthogonal Latin squares of those orders. Their conjecture is that a recursive one exists for every other q. They proved it for every q except 14, 18, 26 and 42. The case 42 was settled in 2008/09, 26 by Klimov in 2026 and 14 by a note on Zenodo in July 2026, which says that 18 is the sole remaining case. Papers of 2023 to 2026 by the specialists (Syrbu, 2023; Klimov, 2026) still list 18 as open.

**What is proved.** An explicit operation f on an 18-element set such that f is a quasigroup, its recursive derivative is a quasigroup, and the full 2-recursive code of length 4 with rule f has minimum distance 3. So the case q = 18 holds. The whole statement is checked in Lean.

**What is not proved here.** The other cases of the conjecture. They are cited, not proved or formalised here:

- the general case (every q except 2, 6, 14, 18, 26, 42) is the 1998 paper's theorem. **That paper could not be opened from here**; it was seen only through its zbMATH review, which states the theorem. Its proof was not read;
- q = 42 is the paper of Markov, Nechaev, Skazhenik and Tveritinov, "Pseudogeometries with clusters and an example of a recursive [4,2,3]₄₂-code" (Fundam. Prikl. Mat. 14(4) (2008); J. Math. Sci. 163 (2009) 563–571). **It was seen by title only**, and its construction was not checked here;
- q = 26 is Klimov's refereed paper; its printed 26 × 26 table was checked again here by a program;
- q = 14 is a Zenodo note that **is not refereed**. Its example is a finite table, and it was rebuilt from the note's text and checked exhaustively by two separate programs here, so that case is secure whatever its status. The claim that the conjecture now holds for every q ∉ {2, 6} leans on it.

Nothing is claimed about higher recursive differentiability: the operation found here is not recursively 2-differentiable, so it says nothing about longer recursive MDS codes over 18 letters.

## The statement as printed

E. Couselo, S. González, V. T. Markov, A. A. Nechaev, "Recursive MDS-codes and recursive differentiable quasigroups", Discrete Math. Appl. 8(3) (1998) 217–245 (Russian original: Diskret. Mat. 10(2) (1998) 3–29). The original was not opened; the conjecture is quoted as P. I. Klimov states it, "On the Construction of Recursively Differentiable Quasigroups and an Example of a Recursive [4,2,3]₂₆-Code", [arXiv:2604.01105v2](https://arxiv.org/abs/2604.01105) (16 June 2026; journal version Diskret. Mat. 38(3) (2026)):

> **Conjecture (Couselo-González-Markov-Nechaev).** For every q ∉ {2, 6} there exists a full recursive [4, 2, 3]_q-code.

The case settled here is q = 18.

## What is proved

[`Statement.lean`](Statement.lean) defines, for an operation `f : Fin q → Fin q → Fin q`:

- `IsLatin f`: every row `b ↦ f a b` and every column `a ↦ f a b` is a bijection, that is, f is a quasigroup operation;
- `recDeriv f a b = f b (f a b)`, the recursive derivative a ∗₁ b = b ∗ (a ∗ b);
- `codeWord f a b = (a, b, f a b, f b (f a b))`, the word of the full 2-recursive code of length 4 that starts with a, b;
- `hamming`, the number of places where two words of length 4 differ.

`Claim` says: there is `f : Fin 18 → Fin 18 → Fin 18` with `IsLatin f`, `IsLatin (recDeriv f)`, and `3 ≤ hamming (codeWord f a b) (codeWord f a' b')` whenever `(a, b) ≠ (a', b')`.

Choices made in reading the source:

- The alphabet is `Fin 18`. The conjecture asks only for some alphabet with q letters.
- The distance part of `Claim` is the code itself: the 18² words are distinct and any two differ in at least 3 places, so the code is a [4, 2, 3]₁₈ code (distance exactly 3 then follows from the Singleton bound, and is not part of `Claim`). The reader therefore does not need the 1998 equivalence between codes and quasigroups to accept the case.
- `Claim` also states that f and its derivative are quasigroups. That only makes it stronger.
- "Full recursive" means, as in Klimov's definitions and in the 1998 paper's zbMATH review, that the same rule f is used at every step.
- As a check that the statement has content: the same statement with `Fin 2` in place of `Fin 18` was proved false in Lean by `decide`.

## Idea of the proof

**From quasigroups to distance 3.** If f and its derivative are both Latin, two different words of the code agree in at most one place. Take two places out of four. Agreement in places 1 and 2 means the same start. Agreement in places 1 and 3 means a = a' and f(a, b) = f(a, b'), so b = b' because rows of f are bijections; places 2 and 3 use the columns of f in the same way; places 1 and 4 and places 2 and 4 use the rows and columns of the derivative, since the fourth letter is a ∗₁ b. If places 3 and 4 agree, write c for the common third letter; then f(b, c) = f(b', c) gives b = b' (a column of f), and then f(a, b) = f(a', b) gives a = a'. So any two different words differ in at least 3 places. This part is proved in Lean for every q.

**The table.** Take the alphabet Z₁₇ ∪ {∞} and look for an operation that commutes with x ↦ x + 1 (with ∞ fixed): for a, b in Z₁₇, a ∗ b = F(b − a) + a, together with a ∗ ∞ = u + a, ∞ ∗ b = v + b and ∞ ∗ ∞ = ∞. The q = 14 note used the same kind of operation on Z₁₃ ∪ {∞} and pointed out that a suitable one on Z₁₇ ∪ {∞} would settle order 18, without giving one. Asking for the operation and its derivative to be Latin is a small satisfiability problem, and a SAT solver found a solution in a few seconds:

F = [0, 2, 15, 7, 16, 14, 9, 12, 1, 3, 8, 13, ∞, 10, 5, 4, 6], u = 11, v = 16

(F is listed at 0, 1, …, 16, and ∞ + a = ∞). It is exactly an operation of the form in the q = 14 note's lemma, for the cyclic group of order 17. [`Proof.lean`](Proof.lean) holds the full 18 × 18 table (∞ written as 17), and Lean's kernel checks by `decide` that the table and its recursive derivative are Latin. The operation is not recursively 2-differentiable.

[`verify_table.py`](verify_table.py) checks the same table without Lean: it reads the table from `Proof.lean`, checks that it and its derivative are Latin, and compares all 52,326 pairs of words. Its output:

```
(a) f is Latin:                  True
(b) derivative is Latin:         True
(c) distinct words:              324 of 324
(c) minimum Hamming distance:    3
ALL CHECKS PASS
```

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh) printed:

```
ACCEPTED  slug=cgmn_recursive_mds_q18  result : Claim  (Claim as defined in conjectures/cgmn_recursive_mds_q18/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 8b2cfefa3cbfff71   proof sha256: fa0cf8ebe7a3ff32   files:Statement Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

This is the run of 10 December 2026. One comment line of `Statement.lean` was corrected that day (the name of the author of arXiv:2604.01105); nothing else in the file changed, so only the statement fingerprint is new (it was `fd1f89ea22245ff7`).

This says that Lean's kernel accepts `result : Claim`, that the proof rests on no axioms beyond the three standard ones (it uses kernel `decide` only, no `native_decide`), and which versions were used. It does not say that `Claim` is a faithful reading of the conjecture; that was compared by hand in a separate review, and the reading choices are listed above. See [how results are checked](../../docs/verification.md).

## Is it new?

**Fairly sure, with one small gap.** No earlier construction of order 18 was found, and the newest sources call the case open: Klimov's paper (v2, June 2026) ends by naming 14 and 18 as the two remaining cases; the q = 14 note (July 2026, one version) says that order 18 is the sole remaining case and that no suitable operation is given there; P. Syrbu, "On the order of recursive differentiability of finite binary quasigroups", Bul. Acad. Ştiinţe Repub. Mold. Mat. 2023 no. 3, 103–106, says such quasigroups exist of every order except 1, 2, 6 "and possibly 14, 18, 26"; and the "List of problems in loop theory and quasigroup theory" on Wikipedia still lists 14, 18, 26 and 42.

Searched on 4 and 5 December 2026, the last time on 5 December between 12:10 and 12:16 UTC: zbMATH Open (titles, summaries and authors, and the records citing the 1998 paper), OpenAlex (phrase searches since June 2026, and every work citing Klimov's paper, the q = 14 note, the 1998 paper in English and in Russian, and Izbash and Syrbu's 2004 paper), the arXiv API (phrases, and the authors Klimov, Syrbu, Izbash, Markov and Nechaev), Zenodo, Crossref, GitHub code, issue and repository search, registries of machine-found results, MathOverflow and Mathematics Stack Exchange. Nothing on order 18 was found. Klimov's paper is still at v2, the q = 14 note still has one version, and OpenAlex lists no work citing either. Recent work by the same school (E. Cuzneţov, Acta et Commentationes 20(2), 2025, on prolongations of quasigroups; Kumar, Singh, Gupta and Gupta, Appl. Algebra Engrg. Comm. Comput. 36, 2025, on MDS codes from quasigroups) says nothing about order 18.

**The gap.** Much of this subject is published in Russian. The Russian sites that hold it (mathnet.ru, eLibrary) do not open from the machines used here, so a Russian-language construction could have been missed. The 1998 paper and the q = 42 paper could not be opened either (above). And the search that found this table is the obvious next step after the q = 14 note, so someone else may have run it or may run it at any time.

What was searched, and what could not be, is in [the prior-art note](../../docs/prior-art.md). No search can show that nobody did this before; if you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Proof.lean`](Proof.lean): the proof, `theorem result : Claim`, with the table
- [`Statement.lean`](Statement.lean): the statement, as a Lean definition `Claim : Prop`
- [`verify_table.py`](verify_table.py): a check of the table without Lean (`python3 -I verify_table.py`; not part of the Lean proof)
- [`result.json`](result.json): the data behind this result's row on the front page
