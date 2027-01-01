# At least n/2 ordinary lines, for every n ≥ 5000

**Theorem.** Let S be a set of n ≥ 5000 points in the plane, not all on one line. Then at least n/2 lines pass through exactly two points of S.

**Checked in Lean, in full.** Such lines are called ordinary. The conjecture named after Dirac and Motzkin (1951) says that there are at least ⌊n/2⌋ of them for every n. Green and Tao (2013) proved n/2 for all n above a constant that they did not compute. New here is the number 5000. This is a partial result: the sizes 26 to 4999 stay open. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [is it new?](#is-it-new)

**How to cite.** Marcos Martín Salvador, "At least n/2 ordinary lines, for every n ≥ 5000", conjecture-proofs, 31 December 2026, <https://github.com/marcosmartinsalvador/conjecture-proofs/tree/main/conjectures/dirac_motzkin_explicit>.

| | |
|---|---|
| Kind | Partial result: every n ≥ 5000; the sizes 26 to 4999 stay open |
| Outcome | Proved for every n ≥ 5000; before, for large n without a number |
| Source | [B. Green and T. Tao, "On sets defining few ordinary lines", Discrete & Computational Geometry 50 (2013), arXiv:1208.4714](https://arxiv.org/abs/1208.4714), Theorem 1.2 |
| Machine check | **Yes.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above, with no assumption. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the paper by a separate session that did not write it (31 December 2026) |
| New? | Fairly sure, for the number. See [is it new?](#is-it-new) |

## Overview

Put some points on a sheet of paper, not all on one line, and draw every line that passes through at least two of them. Must some line pass through exactly two? Sylvester asked this in 1893, and the answer is yes. How many such lines must there be?

For even n there are sets with only n/2 of them: the corners of a regular polygon with n/2 corners, together with n/2 points "at infinity", one for each direction of its sides and diagonals (Böröczky). A projective map brings all of them into the ordinary plane. The conjecture says that nobody can do better than about half: there are always at least ⌊n/2⌋ ordinary lines.

Csima and Sawyer proved 6n/13 in 1993, which is a little less than half. Green and Tao proved the full n/2 in 2013, but only for sets that are large enough, and they left open how large. This page says how large is enough: 5000 points.

**What is not proved.** Nothing new is shown for fewer than 5000 points. For n ≤ 25 the bound ⌊n/2⌋ is known: it follows from 6n/13, and for n = 7 from Kelly and Moser (1958). From 26 to 4999 points it is open, and 6n/13 is the best bound we know of. For odd n, Green and Tao have a larger value, 3⌊n/4⌋, again for large n; no number is given for that here. Which sets reach n/2 is not treated either.

## The statement as printed

Green and Tao (2013), Theorem 1.2, which they call the Dirac-Motzkin conjecture:

> Suppose that P is a finite set of n points in the plane, not all on one line. Suppose that n ⩾ n₀ for a sufficiently large absolute constant n₀. Then P spans at least n/2 ordinary lines.

On the constant they write:

> Unfortunately our method does not give a good bound for n₀; we could in principle compute such a bound, but it would be of double exponential type and, we think, not worth the effort.

They also note that neither Dirac nor Motzkin seems to have stated the conjecture formally: Dirac calls it "likely". With n/2 there are two known exceptions, a set of 7 points with 3 ordinary lines (Kelly and Moser) and a set of 13 points with 6 (Crowe and McKee). With ⌊n/2⌋ no exception is known.

## What is proved

`Claim` ([`Statement.lean`](Statement.lean)) says: for every finite set S of points of the Euclidean plane that is not collinear and has at least 5000 points, the number of points of S is at most twice the number of its ordinary lines.

- **Ordinary line.** An affine subspace of dimension 1 that contains exactly two points of S.
- **n/2, not ⌊n/2⌋.** For odd n the theorem gives (n + 1)/2, as in the paper.
- **The plane** is Mathlib's `EuclideanSpace ℝ (Fin 2)`, and "not all on one line" is Mathlib's `Collinear`.

[`Checks.lean`](Checks.lean) proves that the ordinary lines in this sense are exactly the lines through two points of S that contain no third one.

## Idea of the proof

Suppose that there are fewer than n/2 ordinary lines.

1. **Almost everything is a triangle.** Swap points and lines: the n points become n lines, which cut the plane into faces, and an ordinary line becomes a place where only two lines cross. Melchior's count of the faces (1940) shows that nearly all faces are triangles and nearly all crossings have exactly three lines.
2. **Triangles give cubics.** Where all faces near a crossing are triangles, a classical theorem of Chasles puts the points that belong to it on one cubic curve, and neighbouring places have the same curve. This step is due to Green and Tao.
3. **One curve is enough.** This is where the proof differs from theirs. Go along one of the n lines and count how often the cubic changes. An exact count of all the places where a face is not a triangle, or a crossing has not three lines, shows that on average it changes only a few times. So from some point one curve is seen by nearly all the others, and it holds all but at most 275 of the points. It is either a cubic that contains no line, or a conic together with a line; Pascal's theorem ties the line to the conic.
4. **Tangents are ordinary lines.** A line that touches the curve at one point of S meets it in at most one more point. Chasles' theorem again shows that this other point is in S too, except in a few cases: a point of the curve that is missing from S would lie on too many ordinary lines. So the tangents at nearly all points of S are ordinary. For a cubic without a line this gives far more than n/2 of them. For a conic and a line, the tangents of the conic together with the count of step 1 on the line give at least n/2. Either way there is a contradiction.

The number 5000 comes from the average in step 3. A finer count would lower it somewhat, but this method cannot come near 26.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run in this repository on 31 December 2026
(`tools/check_lean.sh dirac_motzkin_explicit --trusted-ref origin/main`), printed:

```
ACCEPTED  slug=dirac_motzkin_explicit  result : Claim  (Claim as defined in conjectures/dirac_motzkin_explicit/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 84c3c535b1a601a3   proof sha256: 332c7b343aae0f8a   files:Statement Forms Curves Conic Cuts Hull Cyc Patch Bezout Cubic Types Five Star Same Count Near Defect Hexa Labels Slots Cover Pascal Arc Big Refl ConicA ConicB Polar CubicA CubicB Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 3dded3a8023e56e3 (same as origin/main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

`REVIEW.md` in the last line is a review file in the repository where the work was done. This output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. Whether `Claim` says what the theorem above says is a judgement made by reading [`Statement.lean`](Statement.lean).

## Is it new?

**Fairly sure, for the number.** That n/2 holds for large n is the theorem of Green and Tao. No page or paper was found that says from which n on.

**Another Lean proof.** On 23 December 2026 mrcoven94 gave a complete Lean proof of the theorem of Green and Tao for large n ([lefttosolve2/open-math-agents, pull request 344284](https://github.com/lefttosolve2/open-math-agents/pull/344284)). Its statement gives no number. By our reading of its last steps, that proof works from a number above 6 · 10⁵¹ on.

**What was searched**, on 30 and 31 December 2026, before the work, after it, and once more by the session that reviewed it: arXiv, zbMATH Open, OpenAlex, DataCite, Zenodo and GitHub, under the names of the problem (ordinary lines, Dirac-Motzkin conjecture, Sylvester-Gallai, Erdős Problem 210); the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md); and several web searches for an explicit constant. The nearest pages were opened.

**Earlier work, credited here.**

| Statement | Who | When |
|---|---|---|
| At least three ordinary lines, by counting faces | E. Melchior | 1940 |
| At least 3n/7 | L. M. Kelly, W. O. J. Moser | 1958 |
| At least 6n/13, except for n = 7 | J. Csima, E. T. Sawyer | 1993 |
| At least n/2 for large n, the best value for every large n, and the sets that reach it | B. Green, T. Tao, [arXiv:1208.4714](https://arxiv.org/abs/1208.4714) | 2013 |
| The theorem for large n in Lean, no number stated | mrcoven94, see above | December 2026 |
| Another theorem of the same paper, on lines with three points (the orchard problem), in Lean with explicit numbers | GitHub projects ky-reflection/orchard-problem and lixiang90/OrchardProblem (n ≥ 1799) | December 2026 |
| Proposed proofs for sets with nearly half of the points on one line, from 16 points on | GitHub project ae-hackathons/ordinary-lines-extension | December 2026 |

**Not searched, or not readable:** MathSciNet. Of the 5,702 lines of the other Lean proof only the statement and the steps that fix the number were read. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the files that it imports: the proof.
  - Step 1: `Cuts`, `Hull`, `Cyc`, `Count`, `Near`, `Defect`, `Hexa`. Step 2: `Forms`, `Curves`, `Conic`, `Bezout`, `Cubic`, `Types`, `Patch`, `Five`, `Star`, `Same`.
  - Step 3: `Labels`, `Slots`, `Cover`, `Pascal`, `Arc`, `Big`. Step 4: `Refl`, `ConicA`, `ConicB`, `Polar`, `CubicA`, `CubicB`.
- [`Checks.lean`](Checks.lean): facts about the definition, not used by the proof.
- [`result.json`](result.json): the data behind this result's entry in the catalogue.
