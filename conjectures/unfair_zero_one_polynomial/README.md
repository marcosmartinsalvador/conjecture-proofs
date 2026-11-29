# The unfair 0-1 polynomial conjecture: the case of at most four coefficients other than 0 and 1

**Partial result, and a small one. The conjecture is still open.**

| | |
|---|---|
| Kind | Partial result |
| Outcome | One small case proved; the conjecture is still open |
| Source | [L. Ghidelli, "Progress on the unfair 0-1-polynomials conjecture using linear recurrences and numerical analysis", arXiv:2209.09843 (20 September 2022), Conjecture 1.2](https://arxiv.org/abs/2209.09843). The same question is MathOverflow question 339137 and, in its probabilistic form, Problem 28 of Ben Green's "100 open problems" |
| Machine check | Lean 4.36.0 with Mathlib v4.36.0; accepted on 2026-11-27 |
| New? | Less sure. See [is it new?](#is-it-new) |

## In plain words

Take two polynomials whose leading coefficient is 1 and which have no negative coefficients, and multiply them. Suppose every coefficient of the product is 0 or 1. The conjecture says that every coefficient of the two polynomials must then be 0 or 1 as well. In the language of probability: if two independent random variables take finitely many whole-number values and their sum is spread evenly over its values, then each of the two is spread evenly over its values. According to Ghidelli's paper the question was asked in this generality by G. Letac around 1969, and a special case goes back to 1937.

**What is proved.** The conjecture holds when the two polynomials together have at most four coefficients that are neither 0 nor 1. Said the other way round: a counterexample, if there is one, has at least five such coefficients. There is no condition on the degrees or on the number of terms.

**What is not proved.** Everything else. **The conjecture is not solved**, and this result does not bring it closer. The proof is a page of elementary counting. The case of five such coefficients was not settled.

## The statement as printed

L. Ghidelli, "Progress on the unfair 0-1-polynomials conjecture using linear recurrences and numerical analysis", arXiv:2209.09843 (20 September 2022), Conjecture 1.2 ("main conjecture, algebraic version"):

> Let $P(t),Q(t)$ be monic polynomials with nonnegative real coefficients and suppose
> that $R(t)=P(t)Q(t)$ has all of its coefficients equal to either 0 or 1. Then all
> coefficients of $P$ and $Q$ are in $\{0,1\}$ as well.

The same statement is written in Lean, and marked open, in `google-deepmind/formal-conjectures` (`FormalConjectures/Mathoverflow/339137.lean`, theorem `mathoverflow_339137`; read at commit `f606af16`, and unchanged on 29 November 2026).

The MathOverflow question itself and Ben Green's list were not opened when this page was written: neither site could be reached from the machines used. The wording was compared with the two sources above instead.

## What is proved here

`Statement.lean` defines `Claim`: for all real polynomials `P`, `Q`, `R` with `P` and `Q` monic, every coefficient of `P` and of `Q` non-negative, `R = P * Q` and every coefficient of `R` equal to 0 or 1, **if `P` and `Q` together have at most four coefficients that are neither 0 nor 1**, then every coefficient of `P` and of `Q` is 0 or 1.

How it compares with the conjecture:

- `Claim` is **not** the conjecture. It is the conjecture with one extra hypothesis, the one in bold. Without that hypothesis it would be the conjecture.
- Everything else is written exactly as in `mathoverflow_339137`: the same six hypotheses and the same conclusion, with that file's `IsZeroOne P` written out as `P.coeffs ⊆ {1}`.
- `P.coeffs` is Mathlib's finite set of the *nonzero* coefficients of `P`. So `P.coeffs ⊆ {1}` says exactly that every coefficient is 0 or 1, and `∀ c ∈ P.coeffs, 0 ≤ c` says exactly that every coefficient is non-negative.
- The extra hypothesis is `(P.support.filter (fun i => P.coeff i ≠ 1)).card + (Q.support.filter (fun i => Q.coeff i ≠ 1)).card ≤ 4`. `P.support` is the set of positions with a nonzero coefficient, so the filtered set is the set of positions whose coefficient is neither 0 nor 1. The hypothesis counts positions, in `P` and in `Q` separately, and adds the two counts.
- When the count is 0 the conclusion is immediate. The content is for counts 1 to 4, where the theorem says that no such pair exists.
- The hypothesis that no coefficient is negative is needed even in this range. Without it the statement fails: x⁴ + 1 = (x² + √2·x + 1)(x² − √2·x + 1) has two coefficients other than 0 and 1.

`Proof.lean` (about 610 lines) follows the argument below: `fibre` is the counting lemma, `first` and `bottom` treat the first position, `reverse` and `top` the last one, `one_three` and `two_two` the cases, and `result` reduces the general statement to constant terms 1.

## Idea of the proof

Divide out powers of x, so that both constant terms are 1. Write p_i, q_j, r_n for the coefficients of P, Q and R = PQ, and call a coefficient *plain* if it is 0 or 1.

1. Every p_i and q_j is at most 1, and p_j + q_j ≤ r_j ≤ 1 for j ≥ 1, because these are parts of the sum that gives r_j. So where one factor has a coefficient strictly between 0 and 1 and the other has a plain one, the plain one is 0.
2. **Counting on one coefficient of the product.** r_n is a sum of products p_i q_j with i + j = n. If all but a few of these terms are products of plain coefficients, they add up to a whole number, and r_n is 0 or 1. So if one of the few remaining terms is positive, the remaining terms add up to exactly 1.
3. **The first position.** Let k be the first position where either factor has a coefficient that is not plain. Step 2 applied to r_k gives p_k + q_k = 1, so both factors have a non-plain coefficient at k. Write t = p_k, so q_k = 1 − t with 0 < t < 1.
4. **The last position.** Reading both polynomials backwards keeps every hypothesis. So if a and b are the last non-plain positions of P and Q, they sit at the same distance from the top and p_a + q_b = 1.

Suppose some coefficient is not plain. By step 3 each factor then has at least one such coefficient. With at most four in all, the split is (1,1), (1,2), (1,3) or (2,2), up to exchanging P and Q.

- **(1,1).** Step 2 on r_{2k} gives t(1 − t) = 1, impossible.
- **(1,2).** Q also has u = q_b. Step 2 on r_{k+b} gives tu = 1, impossible since both are below 1.
- **(1,3).** Q also has u = q_b and v = q_c. Step 2 on r_{k+b} and on r_{k+c} gives tu + v = 1 and tv + u = 1, hence u = v = 1/(1 + t). Step 2 on r_{2k} then makes t³ a whole number, impossible.
- **(2,2).** P also has s = p_a and Q has u = q_b. If a = b, step 2 on r_{k+a} gives tu + s(1 − t) = 1, but the left side is below t + (1 − t). If a ≠ b, step 2 on r_{k+b} gives tu + s = 1, and step 4 gives s + u = 1, so t = 1, impossible.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh) printed:

```
ACCEPTED  slug=unfair_zero_one_polynomial  result : Claim  (Claim as defined in conjectures/unfair_zero_one_polynomial/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: f06623fdea39c9d2   proof sha256: d9c40e2a857f4adb   files:Statement Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

This says that Lean's kernel accepts `result : Claim`, that the proof rests on no axioms beyond the three standard ones, and which versions were used. It does not say that `Claim` is a faithful reading of the source; that was compared by hand in a separate review, and the reading choices are listed above. See [how results are checked](../../docs/verification.md).

## Is it new?

**Less sure.** Searches on 27 and on 29 November 2026 found this case nowhere. There are two stated reasons for doubt.

1. **The place where it would most likely be could not be read.** MathOverflow question 339137 is the home of this problem, with many answers and comments. A short elementary case like this one is exactly what people write there. The site could not be reached from the machines used, and a web search did not return the page.
2. **The first steps are not new.** Step 1 and the main point of step 3 are in E. Hasanbegović, "Structural Results on the Unfair 0-1 Polynomial Conjecture", arXiv:2611.14596 (10 November 2026), which shows that an unfair factorisation needs a position where *both* factors have a coefficient strictly between 0 and 1. That gives "at least two" where this page gives "at least five". Steps 1 and 3 are also in the public Lean files of Left to Solve (`lefttosolve2/open-math-agents`), dated 28 November 2026. What is added here is the count, by a page of case analysis.

What was read and searched:

- The five arXiv papers on the conjecture, from their sources: Ghidelli (arXiv:2209.09843), K. G. Hare (arXiv:2307.07363), A. Dvorsky (arXiv:2608.19173), Tho Nguyen Xuan, Duc Hiep Pham and Huong Pham Lan (arXiv:2609.09215), and Hasanbegović. None has a statement about how many coefficients differ from 0 and 1.
- The Palomar registry, which has one entry on this conjecture, the three-term theorem below; and `isitsolved.com`, which lists the problem with no claimed solution.
- Public GitHub code, repositories and issues, and a web search.

Other partial results on the conjecture, for comparison. This page neither contains any of them nor follows from any of them:

- A. Baravelli (`esonde/unfair-polynomials-conjecture`, Lean, 20 November 2026): the conjecture holds when one factor has exactly three terms.
- D. Zhang (`dzhang314/ZeroOnePolynomials`): the conjecture checked by computer for products of degree at most 45. Below degree 46 this page therefore says nothing new.
- `thatnealpatel/proofs` (Lean, October 2026): one factor of degree at most 4.
- Left to Solve (`lefttosolve2/open-math-agents`, Lean, 28 and 29 November 2026, after the proof here was checked): the smaller factor of degree at most 6, factors that read the same backwards, and the 1937 case of a product 1 + x + … + x^N.

Those results limit the degree or the shape of a factor. This one limits only how many coefficients differ from 0 and 1. They are the weightier ones: this page is one more small case, found independently, on a problem that several groups are working on.

Not searched: the MathOverflow page, Ben Green's own list, MathSciNet, zbMATH and Google Scholar. The Lean files of the other projects named here were read, not run.

What was searched for every result, and what could not be, is in [the prior-art note](../../docs/prior-art.md). No search can show that nobody did this before; if you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Proof.lean`](Proof.lean): the proof, `theorem result : Claim`
- [`Statement.lean`](Statement.lean): the statement, as a Lean definition `Claim : Prop`
- [`result.json`](result.json): the data behind this result's row on the front page
