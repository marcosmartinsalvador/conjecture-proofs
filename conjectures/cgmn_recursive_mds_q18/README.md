# A recursively differentiable quasigroup of order 18

**Checked in Lean. A known result:** someone else published it first, five and a half months before this page. There is a full recursive [4, 2, 3]₁₈ code, that is, a quasigroup of order 18 whose recursive derivative is again a quasigroup. It is one case, q = 18, of a conjecture of Couselo, González, Markov and Nechaev (1998). **On 19 June 2026 Alejandro Lizardi published explicit tables for q = 14 and q = 18, the last two open cases** ([the preprint, its tables and a checking program](https://github.com/alejlizardi/Periapsis_papers/tree/cd417e430281f86c603ad2ea478c1afc5a1ecea7/quasigroup-core-14-18); not refereed). The proof here is correct and was found independently, but it is not a first.

> **Corrected on 22 December 2026.** Until then this page called the case q = 18 new ("fairly sure, with one small gap") and the last open case. The search made before it was published, on 4 and 5 December, did not find Lizardi's preprint, or a second construction that was public by 22 August 2026. See [who had what first](#is-it-new).

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [who had what first](#is-it-new)

**How to cite.** Marcos Martín Salvador, "A recursively differentiable quasigroup of order 18", conjecture-proofs, 5 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/cgmn_recursive_mds_q18>. Somebody else had this result first, so please cite their work before this page (see below).

| | |
|---|---|
| Kind | Known result: the case q = 18 of the conjecture, published by Alejandro Lizardi on 19 June 2026 |
| Outcome | Case q = 18 proved |
| Source | [E. Couselo, S. González, V. T. Markov, A. A. Nechaev, "Recursive MDS-codes and recursive differentiable quasigroups", Discrete Math. Appl. 8(3) (1998) 217–245](https://doi.org/10.1515/dma.1998.8.3.217); conjecture as stated by [P. I. Klimov, arXiv:2604.01105v2 (16 June 2026)](https://arxiv.org/abs/2604.01105) |
| Earlier work (not from here) | **q = 18 and q = 14:** Alejandro Lizardi, [preprint of 19 June 2026](https://github.com/alejlizardi/Periapsis_papers/tree/cd417e430281f86c603ad2ea478c1afc5a1ecea7/quasigroup-core-14-18), not refereed. **q = 14 again:** Nithil R, [Zenodo note](https://doi.org/10.5281/zenodo.21499739) (23 July 2026), not refereed. **q = 26:** Klimov (2026). **q = 42:** Markov, Nechaev, Skazhenik, Tveritinov (2008/09). **Every other q except 2 and 6:** Couselo, González, Markov, Nechaev (1998) |
| Machine check | Lean 4.36.0 with Mathlib v4.36.0; accepted on 2026-12-05, and again on 2026-12-10 after a comment was corrected. The Lean statement is the case q = 18 only |
| How the table was found | A computer search (SAT solver, a few seconds) in a family of tables that the q = 14 note had set up and named as the natural next step for order 18 |
| New? | No. See [who had what first](#is-it-new) |

## Overview

A *full 2-recursive code* of length 4 over an alphabet Ω with q letters is built from one rule f : Ω × Ω → Ω. Its words are (a, b, c, d) where a and b are arbitrary, c = f(a, b) and d = f(b, c): each letter after the second is computed from the two before it, always with the same rule. There are q² words. Such a code is called a [4, 2, 3]_q code when any two of its words differ in at least 3 of the 4 places, which is the best possible for q² words of length 4 (an MDS code).

Couselo, González, Markov and Nechaev showed in 1998 that this happens exactly when f is a quasigroup operation (its table is a Latin square) and so is its *recursive derivative*, the operation a ∗₁ b = b ∗ (a ∗ b). Such an f is called a *recursively differentiable quasigroup*. No [4, 2, 3]_q code of any kind exists for q = 2 or q = 6, because there is no pair of orthogonal Latin squares of those orders. Their conjecture is that a recursive one exists for every other q. They proved it for every q except 14, 18, 26 and 42. The case 42 was settled in 2008/09 and 26 by Klimov in 2026. Alejandro Lizardi settled the last two, 14 and 18, in June 2026.

**What is proved.** An explicit operation f on an 18-element set such that f is a quasigroup, its recursive derivative is a quasigroup, and the full 2-recursive code of length 4 with rule f has minimum distance 3. So the case q = 18 holds. The whole statement is checked in Lean.

**What is not proved here.** The other cases of the conjecture. They are cited, not proved or formalised here:

- the general case (every q except 2, 6, 14, 18, 26, 42) is the 1998 paper's theorem. **That paper could not be opened from here**; it was seen only through its zbMATH review, which states the theorem. Its proof was not read;
- q = 42 is the paper of Markov, Nechaev, Skazhenik and Tveritinov, "Pseudogeometries with clusters and an example of a recursive [4,2,3]₄₂-code" (Fundam. Prikl. Mat. 14(4) (2008); J. Math. Sci. 163 (2009) 563–571). **It was seen by title only**, and its construction was not checked here;
- q = 26 is Klimov's refereed paper; its printed 26 × 26 table was checked again here by a program;
- q = 14 is Lizardi's, and again Nithil R's; **neither text is refereed**. The second example was rebuilt here from the note's text and checked exhaustively by two separate programs, so that case is secure whatever its status.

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

**No.** Three earlier constructions of order 18 are public:

| Date | Who | What |
|---|---|---|
| 19 June 2026 | Alejandro Lizardi | ["Recursively differentiable quasigroups of orders 14 and 18"](https://github.com/alejlizardi/Periapsis_papers/tree/cd417e430281f86c603ad2ea478c1afc5a1ecea7/quasigroup-core-14-18), a preprint on GitHub with both tables and a program that checks them, made with the help of Claude. Not refereed |
| 22 August 2026 | `taggarttufte/algebra-hunt` | [Tables of orders 14 and 18](https://github.com/taggarttufte/algebra-hunt/tree/af17deecbd54023ac5d4950cc6ece112d65fbd97/verify/W20-q14-q18) with the search that found them, dated 27 July 2026 there |
| 30 November 2026 | João Víctor de Mello | [Tables of orders 14 and 18, with a preprint](https://github.com/joaovictordemelo/math/commit/bad1f087b7c400b5963eb5c56b975d9600c31b25) |
| 5 December 2026 | this page | The table above, with a Lean proof |

On 22 December 2026 the three tables of order 18 were read by a program here. Each of them is a Latin square and so is its recursive derivative.

The searches of 4 and 5 December 2026 missed all three. They covered zbMATH Open, OpenAlex, arXiv, Zenodo, Crossref, GitHub, the registries of machine-found results and MathOverflow, and the newest papers still called the case open: Klimov's (v2, June 2026) names 14 and 18 as the two remaining cases, and the q = 14 note (July 2026) calls 18 the sole remaining one. What this page adds to the earlier work is the proof in Lean.

How searches are made here, and what they can miss, is in [the prior-art note](../../docs/prior-art.md).

## Files

- [`Proof.lean`](Proof.lean): the proof, `theorem result : Claim`, with the table
- [`Statement.lean`](Statement.lean): the statement, as a Lean definition `Claim : Prop`
- [`verify_table.py`](verify_table.py): a check of the table without Lean (`python3 -I verify_table.py`; not part of the Lean proof)
- [`result.json`](result.json): the data behind this result's entry in the catalogue
