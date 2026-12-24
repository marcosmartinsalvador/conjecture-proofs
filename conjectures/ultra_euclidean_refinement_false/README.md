# Ultra-Euclidean functions: the refinement conjecture is false

**Disproved.** A full resolution of the conjecture as stated in the source.

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**How to cite.** Marcos Martín Salvador, "The refinement conjecture for ultra-Euclidean functions", conjecture-proofs, 27 November 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/ultra_euclidean_refinement_false>.

| | |
|---|---|
| Kind | Full resolution |
| Outcome | Disproved |
| Source | [S. Sekhon, "A Necessary and Sufficient Condition for Uniqueness of Euclidean Division", arXiv:2604.24399v2 (April 2026), section "Further investigation"](https://arxiv.org/abs/2604.24399) |
| Machine check | Lean 4.36.0 with Mathlib v4.36.0; accepted on 2026-11-26 |
| New? | Fairly sure, with one small gap. See [is it new?](#is-it-new) |

## Overview

The paper calls a Euclidean function f "ultra-Euclidean" when f(a+b) ≤ max(f(a), f(b)), and conjectures that the "refinement" of such an f (the smallest value f takes on the multiples of a) is ultra-Euclidean too. It is not: an explicit function on the Laurent polynomials ℚ[T, T⁻¹] is a counterexample. The author writes that he could not prove or disprove the conjecture.

## The statement as printed

S. Sekhon, "A Necessary and Sufficient Condition for Uniqueness of Euclidean Division", arXiv:2604.24399v2 (April 2026), section "Further investigation".

> **Conjecture.** If $f$ is ultra-Euclidean on $R$, so is $\tilde f$.

## What is proved

**The statement is false.** `Statement.lean` here states the negation of the "Conjecture", and
`Proof.lean` proves it.

**How the Lean statement reads the source.**

- `Statement.lean` is the plain negation of the paper's sentence, quantified over all
  integral domains `R : Type` (`[CommRing R] [IsDomain R]`), with the paper's definitions
  copied literally.
- The paper's `f` is defined on `R ∖ {0}` with values in `ℤ≥0`. `Statement.lean` uses a
  total `f : R → ℕ`. The value `f 0` never matters: in the Euclidean condition it only
  appears as `f r` in a disjunction whose other side is `r = 0`, the ultra inequality is
  only asked for nonzero `a, b, a + b`, and (R being a domain) `f̃(a)` for `a ≠ 0` only
  looks at `f` on nonzero elements.
- The refinement is written as `sInf` of the set `{f (a b) | b ≠ 0}` of natural numbers.
  For `a ≠ 0` (indeed for any `a`) the set is nonempty, so `sInf` is its minimum, as in
  the paper.
- The counterexample is a specific ring in `Type`, so restricting `R` to `Type` (rather
  than any universe) loses nothing for a disproof.

## Idea of the proof

Take the Laurent polynomials `R = ℚ[T, T⁻¹]` (any field works in place of ℚ). For
`n = 0, 1, 2, ...` let `B_n` be the Laurent polynomials whose exponents all lie in the
window `[-⌊n/2⌋, ⌈n/2⌉]`, a run of `n + 1` consecutive integers:
`{0}`, `{0,1}`, `{-1,0,1}`, `{-1,0,1,2}`, ... The windows grow by one exponent at a time
and cover all of ℤ. Put `f(a) = ` the least `n` with `a ∈ B_n`.

In standard terms: the *support* of a Laurent polynomial `a` is the set of exponents whose
coefficient in `a` is nonzero, and its *order* is the least element of its support. So the
`n`-th window is the set of integers from `-⌊n/2⌋` to `⌈n/2⌉`, and `f(a)` is the least `n`
whose window contains the support of `a`.

- **Ultra inequality.** Each `B_n` is closed under addition and the `B_n` increase, so
  `f(a+b) ≤ max(f(a), f(b))`.
- **Euclidean.** Take `a` and `b ≠ 0`, with `f(b) = n`. Division with a smaller remainder
  works in three steps.
  1. *Strip the power of `T`.* Write `b = T^k · Q`, where `k` is the order of `b` and `Q`
     is an ordinary polynomial with nonzero constant term, of degree `d`. The exponents of `b` run from `k` to
     `k + d` and lie in the window of `B_n`, which has `n + 1` integers, so `d ≤ n`. Since
     `T^k` is a unit, `b` and `Q` divide the same elements: if `a = q·Q + r` then
     `a = (q·T^{-k})·b + r`, with the same remainder `r`. Only the quotient changes, and
     `f` is never applied to the quotient or to `Q`. If `d = 0` then `b` is a unit and
     the remainder is `0`; so let `d ≥ 1`.
  2. *Remove the negative powers.* This is where the nonzero constant term is used. Write
     `Q = c + T·h`, with `c ≠ 0` a constant and `h` an ordinary polynomial, and put
     `u = -h/c`. Then `T·u = 1 - Q/c`, so `T⁻¹ - u = T⁻¹·(1 - T·u) = (T⁻¹/c)·Q` is a
     multiple of `Q`. So modulo `Q`, `T⁻¹` is congruent to the ordinary polynomial `u`,
     and `T^{-j}` to `u^j`. Every Laurent polynomial is `T^{-N}·A` with `A` ordinary, so
     it is congruent modulo `Q` to the ordinary polynomial `u^N·A` and then, by the usual
     division of polynomials, to one of degree less than `d`. (In `Proof.lean` this is
     the lemma `exists_rem`.)
  3. *Slide the remainder into the smaller window.* Let `-m` be the smallest exponent in
     the window of `B_{n-1}`. Apply step 2 to the Laurent polynomial `T^m · a` (it need
     not be ordinary): `T^m · a = q·Q + r₀`, with `r₀`
     an ordinary polynomial of degree less than `d`. Multiplying by `T^{-m}` gives
     `a = (q·T^{-m-k})·b + T^{-m}·r₀`. The remainder `r = T^{-m}·r₀` has its exponents in
     `{-m, …, -m + d - 1}`: these are `d ≤ n` consecutive integers starting at the left
     end of a window of `n` integers, so they lie in it. Hence `r = 0` or
     `f(r) ≤ n - 1 < f(b)`.
- **The refinement is not ultra-Euclidean.** `f̃(1) = f(1) = 0` and
  `f̃(-T) ≤ f((-T)(-T⁻¹)) = f(1) = 0`. But `1 - T` is not a unit (it is killed by `T ↦ 1`),
  so no nonzero multiple of it is a constant, so `f̃(1 - T) ≥ 1 > max(f̃(1), f̃(-T))`.
- **`R` is not a field and not a polynomial ring over a field.** `1 - T` is a nonzero
  non-unit, so `R` is not a field. In `K[x]` the units together with `0` are closed under
  addition (they are the constants); in `R` the units `1` and `-T` add up to the nonzero
  non-unit `1 - T`. So no ring isomorphism `R ≅ K[x]` exists.

This matches the paper's own remark: here `f` is not strongly Euclidean
(`f(T) = 1 > 0 = f(T·T⁻¹)`), and `f̃` is strongly Euclidean but not ultra-Euclidean.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh) printed:

```
ACCEPTED  slug=ultra_euclidean_refinement_false  result : Claim  (Claim as defined in conjectures/ultra_euclidean_refinement_false/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 82dc275a0cbc53e6   proof sha256: 895c2e106a082941   files:Statement Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

This says that Lean's kernel accepts `result : Claim`, that the proof rests on no axioms beyond the three standard ones, and which versions were used. It does not say that `Claim` is a faithful reading of the source; that was compared by hand in a separate review, and the reading choices are listed above. See [how results are checked](../../docs/verification.md).

## Is it new?

**Fairly sure, with one small gap.** Nothing earlier was found. The gap was the older literature on unique Euclidean division, from the 1960s on, which could not be searched before release. On 2 December 2026 it was searched through a citation index: every work that cites the two classic papers on uniqueness of division (M. Jodeit, 1967, and T. S. Rhai, 1962) was listed and checked by title, and by abstract where one exists, and none treats this question. On 5 December 2026 the older literature was searched again in zbMATH Open, by subject class and through the works citing the classic papers: the papers found there on Euclidean functions with the inequality $f(a+b) \le \max(f(a), f(b))$ (G. Picavet, 1972, read in full; Zheng, 1981, as described in a review; Kalajdžić, 1995; Ostmann, 1950) all assume $f(a) \le f(ab)$, which the functions here do not satisfy, and A. Brudnyi's 1993 paper is on another question. Four older papers could still not be read in full (Rhai, 1962; Jodeit, 1967; W. Więsław, 1978; and Zheng's 1981 paper in a Wuhan university journal), so a similar example could still sit there. Another group, `the-omega-institute/trureturing`, published the same kind of counterexample on 2 December 2026 (pull request 38488), after this repository was public.

The conjecture also bears on an older open problem. Elliott and Epstein (arXiv:2501.11575, Problem 8.6, after a MathOverflow question of January 2025) ask whether a domain with such a function can be neither a field nor $k[x]$; the refinement always satisfies $f(a) \le f(ab)$, and in that case the answer is known to be no, so had this conjecture been true, their problem would have been answered no. The same example answers it yes: see [the companion result](../ultra_euclidean_ring_not_poly/).

What was searched, and what could not be, is in [the prior-art note](../../docs/prior-art.md). No search can show that nobody did this before; if you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Proof.lean`](Proof.lean): the proof, `theorem result : Claim`
- [`Statement.lean`](Statement.lean): the statement, as a Lean definition `Claim : Prop`
- [`result.json`](result.json): the data behind this result's row on the front page
