# Random equations on a cycle: the printed formula is wrong, the corrected one is proved

**Disproved as printed; corrected formula proved. A known result:** the corrected formula was proved by someone else first, about a month before the proof here. The proof here is a later, independent one, checked in Lean. See [is it new?](#is-it-new)

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 5 December 2026: [doi:10.5281/zenodo.24858441](https://doi.org/10.5281/zenodo.24858441). Its files are from before the correction of 13 December 2026 and still describe the result as new; since 23 December 2026 the description on Zenodo says that an earlier proof exists. This page is the current version.

**How to cite.** Marcos Martín Salvador, "Random equations on a cycle", conjecture-proofs, 27 November 2026, [doi:10.5281/zenodo.24858441](https://doi.org/10.5281/zenodo.24858441). Somebody else had this result first, so please cite their work before this page (see below).

| | |
|---|---|
| Kind | Known result |
| Outcome | Disproved as printed; corrected formula proved |
| Source | [P. Horak, I. Semaev, "Inconsistency Probability of Sparse Equations over F2", arXiv:2603.24890v1 (26 March 2026), the conjecture of the last subsection](https://arxiv.org/abs/2603.24890) |
| Machine check | Lean 4.36.0 with Mathlib v4.36.0; accepted on 2026-11-26 |
| New? | No: proved first by someone else, in October 2026. See [is it new?](#is-it-new) |
| Registry | Registered before the correction of 13 December 2026, as a new result: [PALOMAR-2026-11-28-000107](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000107&version=1) on the Palomar registry, registered on 2026-11-28. Palomar checked the proof again itself; its review is automated, not a mathematician's. The registered files are in [conjecture-proofs-palomar](https://github.com/marcosmartinsalvador/conjecture-proofs-palomar/tree/0790af31e119212df2f03ecaf0a7127960bdece7/cycle_consistency_probability) |

## Overview

Put one random equation in two variables on each edge of a cycle with n edges. The paper conjectures an exact formula for the chance that the system has a solution. The formula as printed is false for every n ≥ 3, and the correct formula is proved here: the last term must be 1/(2·8ⁿ), not 1/8ⁿ⁻¹.

It became known here in December 2026 that the printed formula was a misprint, and that the corrected formula had already been proved earlier, in October 2026, about a month before the proof here. So this is not a first: it is a later, independent proof, checked in Lean. See [is it new?](#is-it-new)

## The statement as printed

P. Horak, I. Semaev, "Inconsistency Probability of Sparse Equations over F2", arXiv:2603.24890v1 (26 March 2026), the conjecture of the last subsection.

> **Conjecture.** The consistency probability of the cycle $C_{n}$ is given by
> $$q(C_{n})=s^{n}+t^{n}-\frac{1}{4^{n}}-\frac{1}{8^{n-1}},$$
> where $s=\frac{17+\sqrt{97}}{32},t=\frac{17-\sqrt{97}}{32}.$

## What is proved

The formula as printed is **false**, and the true value is

$$q(C_{n})=s^{n}+t^{n}-\frac{1}{4^{n}}-\frac{1}{2\cdot 8^{n}}\qquad(n\ge 3).$$

The last term in the paper is 16 times too large. For example the triangle has
$q(C_3)=2397/4096$ (direct count over all $16^3$ systems), while the printed formula gives
$2337/4096$. So the paper's statement that the computed values for $n=3,\dots,7$ agree with
the printed formula cannot be right as printed. It was a misprint (see [is it new?](#is-it-new)).

`Claim` in `Statement.lean` says both things for every $n\ge3$: the exact value above, and
that the printed formula is not equal to $q(C_n)$.

**How the Lean statement reads the source.**

- Vertices of $C_n$ are `ZMod n`; edge `i` joins `i` and `i + 1`. For `n ≥ 3` this is the
  simple cycle with `n` vertices and `n` edges.
- The equation on edge `i` is `f i (x i) (x (i + 1)) = 0` with `f i : ZMod 2 → ZMod 2 → ZMod 2`
  arbitrary. Every function $\mathbb F_2^2\to\mathbb F_2$ is a polynomial function, and there
  are 16 of them, as in the paper. Which endpoint is the first argument does not matter,
  because all 16 functions are allowed.
- `qCycle n` is the number of consistent systems (as `Nat.card` of a subtype) divided by
  `16 ^ n` $=2^{4m}$ with $m=n$ edges.

## Idea of the proof

Record each equation as a 2x2 Boolean matrix (entry $(a,b)$ is 1 when $f(a,b)=0$). The
system on the cycle is consistent exactly when the Boolean product of the $n$ matrices has
a nonzero diagonal entry. The number of sequences of $n\ge1$ Boolean matrices with a given
product has a closed form in terms of $16^n, 4^n, 2^n$ and the sequence
$u_0=0,u_1=1,u_{n+2}=17u_{n+1}-48u_n$ (table `G` in `Proof.lean`); it is proved by induction,
the step being one finite identity. Adding up gives
$`\#\{\text{consistent}\} = 2u_{n+1}-17u_n-4^n-2^{n-1}`$, and
$2u_{n+1}-17u_n=\big(\tfrac{17+\sqrt{97}}2\big)^n+\big(\tfrac{17-\sqrt{97}}2\big)^n$.

**Independent numerical check.**

`python3 conjectures/cycle_consistency_probability/check.py` counts consistent systems
directly for $n=3,4$ (all $16^n$ systems, all $2^n$ assignments) and by multiplying Boolean
matrices for $n\le 15$, and compares with both formulas. The corrected formula matches every
value; the printed one matches none.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh) printed:

```
ACCEPTED  slug=cycle_consistency_probability  result : Claim  (Claim as defined in conjectures/cycle_consistency_probability/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: b264571a2bd44263   proof sha256: 5078ae5fe4304fd0   files:Statement Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

This says that Lean's kernel accepts `result : Claim`, that the proof rests on no axioms beyond the three standard ones, and which versions were used. It does not say that `Claim` is a faithful reading of the source; that was compared by hand in a separate review, and the reading choices are listed above. See [how results are checked](../../docs/verification.md).

## Is it new?

**No.** It became known here in December 2026 that the corrected formula had been proved earlier, in October 2026, and that the formula printed in the paper was a misprint. That is about a month before the proof here, which the checker accepted on 26 November 2026 and which was released the next day. No public note of that earlier proof was found on 13 December 2026 (searched: arXiv, where the paper still has only its first version, other preprint archives, citation indexes, GitHub and the web), so it has not been read here. It will be cited here once it is public.

The proof here was found independently, and it stays as a later, Lean-checked proof of the corrected formula. Until 13 December 2026 this page said "fairly sure": the searches before release, and those of 2, 4 and 5 December 2026, had found nothing on this conjecture.

What was searched, and what could not be, is in [the prior-art note](../../docs/prior-art.md). No search can show that nobody did this before; if you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Proof.lean`](Proof.lean): the proof, `theorem result : Claim`
- [`Statement.lean`](Statement.lean): the statement, as a Lean definition `Claim : Prop`
- [`check.py`](check.py): an independent numerical check in plain Python (not part of the Lean proof)
- [`result.json`](result.json): the data behind this result's entry in the catalogue
