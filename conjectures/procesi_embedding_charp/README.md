# Procesi's embedding problem: Cayley–Hamilton algebras in characteristic p with no embedding compatible with the norm

**Partial result, checked in Lean.** For every prime p and every k ≥ 1, an algebra of
dimension 3 over F_p (eight elements when p = 2) is a Cayley–Hamilton algebra of degree
pk + 1 in Procesi's sense and has no embedding into
(pk + 1) × (pk + 1) matrices over a commutative ring that respects its norm. This
sharpens Procesi's embedding problem; it does not settle it in the form he intends. Every
example fails for one reason, a scalar that every representation kills, which Procesi
treats as a separate phenomenon; and nothing is said in degrees d ≤ p, so nothing in
degree 2.

**Read:** [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean) · [remark: what is proved on paper only](#remark)

| | |
|---|---|
| Kind | Partial result |
| Outcome | Examples with no norm-compatible embedding in every degree pk + 1; the problem as Procesi means it stays open |
| Source | [C. Procesi, "The embedding problem", Serdica Math. J. 51 (2025) 253–282, Definition 2.1 and question (2)](https://doi.org/10.55630/serdica.2025.51.253-282); the same question on [MathOverflow, question 501219](https://mathoverflow.net/questions/501219) (5 October 2025) |
| Machine check | Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the conjunction of three statements: the example for p = 2 in 3 × 3 matrices, the family for every prime p and k ≥ 1, and Luo's trace lemma for 2 × 2 matrices; 2 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with Procesi's paper and with Luo's on 11 December 2026 by a session that wrote none of it, which also reran the checker. AI sessions, not mathematicians |
| Earlier work (not from here) | The third part of `Claim` is J. Luo's lemma ([arXiv:2310.16953](https://arxiv.org/abs/2310.16953)), proved there by a computer calculation. The one-variable ingredient of the examples is an example of D. Rydh ([arXiv:0803.0618](https://arxiv.org/abs/0803.0618)). See [is it new?](#is-it-new) |
| New? | Partly anticipated: the third part is Luo's lemma (row above); what is new in that part is only a proof by hand, checked in Lean. For the examples, fairly sure. See [is it new?](#is-it-new) |
| Who did the work | AI models of Anthropic. The construction and the proofs on paper are by a Claude Fable 5.2 session, which also directed the Claude Opus 5.5 sessions that wrote the Lean proofs. The review is by another Claude Fable 5.2 session, with Claude Opus 5.5 helpers for reruns and searches |

## Overview

A *Cayley–Hamilton algebra of degree n* is an algebra R over a commutative ring A together
with a *norm* N : R → A that behaves like the determinant of n × n matrices: it is
multiplicative, homogeneous of degree n, and every element of R, also after any change of
the base ring, is a root of its own "characteristic polynomial" N(t − a). The n × n
matrices over a commutative ring, with the determinant, are the model example, and so is
every subalgebra of them that is closed under the coefficients of characteristic
polynomials. Procesi's *embedding problem* asks for the converse: is every Cayley–Hamilton
algebra of degree n of this kind, that is, does it embed into n × n matrices over some
commutative ring, with the norm going to the determinant? Procesi proved in 1987 that the
answer is yes when A contains the rational numbers. In characteristic p it has been open:
Procesi wrote in 2025 that he had neither a counterexample nor a strategy for a proof, and
his computer search (degree 2, group algebras of 2-groups over Z/(2)) found that every
algebra he built embeds. The problem is behind the theory of pseudorepresentations used in
number theory (Chenevier, Bellaïche–Chenevier, Wang-Erickson and others).

**What is proved.** For every prime p and every k ≥ 1, let A = F_p[θ]/(θ²), with θ² = 0,
and let R be the algebra F_p × A, on which a scalar a + bθ of A acts as (a, a + bθ). With
the norm N(x, b) = x^{pk} · b, R is a Cayley–Hamilton algebra of degree pk + 1 over A, in
the sense of Procesi's Definition 2.1, and A sits inside R. But every ring homomorphism ρ
from R to (pk + 1) × (pk + 1) matrices over a commutative ring that respects the norm
(det ρ(r) · 1 = ρ(N(r) · 1) for every r in R) sends the element (0, θ) to zero, so none is
injective. The smallest case, p = 2 and k = 1, is an algebra with eight elements and
degree 3. The same statement also includes a short lemma on 2 × 2 matrices (part 3 below),
which a further result on paper uses.

**What is not proved.** The problem as Procesi means it. In every example the trouble is a
scalar, θ, that is not zero in the algebra but that every representation must kill.
Procesi sets this phenomenon apart: Luo's earlier example, where a scalar dies in the same
way, is for him not an example for the embedding problem. Dividing by θ repairs everything
here: the quotient algebra does embed. So what stays open is

- every degree d ≤ p, and in particular degree 2, where all of Procesi's and Luo's
  computations are; and
- the sharper question: does a Cayley–Hamilton algebra embed as soon as its scalars do?

The examples also embed as bare rings (ignoring the norm and the scalars), so nothing is
said about the question read in that weaker sense; see [below](#reading-choices).

## The statement as printed

C. Procesi, "The embedding problem", Serdica Math. J. 51 (2025) 253–282,
doi:[10.55630/serdica.2025.51.253-282](https://doi.org/10.55630/serdica.2025.51.253-282),
quoted from the published PDF. On p. 255, for the Cayley–Hamilton algebra of a
pseudocharacter of a group and its universal map g to matrices over a commutative ring, the
second of his three questions is

> (2) Is g injective? the embedding problem

and near the end, on p. 279:

> So for the moment I have been unable to see if the embedding problem in positive
> characteristic has a negative solution for Cayley–Hamilton algebras. But I also have no
> strategy to try to prove that the embedding problem in positive characteristic has a
> positive solution.

The same author asked it on MathOverflow, question 501219 (5 October 2025), in looser
words:

> What is still missing is a proof that in characteristic $p>0$ an $n$ Cayley Hamilton
> algebra embeds in $n\times n$ matrices in a commutative algebra or a counterexample to
> this statement.

The question had no answer there on 11 December 2026.

The definitions, in other words than the paper's. A *polynomial law* N : R → A is a family
of maps N_B : B ⊗_A R → B, one for each commutative A-algebra B, that commutes with every
change of B. An *n-norm* is a polynomial law that is multiplicative (N(1) = 1,
N(rs) = N(r)N(s)) and homogeneous of degree n (N(br) = bⁿN(r)). The pair (R, N) is an
*n-Cayley–Hamilton algebra* (Definition 2.1) if, for every commutative A-algebra B, every
a in B ⊗_A R is a root of χ_a(t) = N(t − a), computed over B[t]. An *embedding* is an
injective ring homomorphism to n × n matrices over a commutative ring that is compatible
with the norm: the scalars of R go to scalar matrices and the norm goes to the determinant,
as in Procesi's diagrams and in Chenevier's category of Cayley–Hamilton algebras.

## What is proved

**In Lean** ([`Statement.lean`](Statement.lean), 235 lines, importing only Mathlib).
`Claim` is the conjunction of three statements:

| Part | Says |
|---|---|
| `ProcesiEmbedding.Claim` | p = 2, degree 3: over A = F_2[θ]/(θ²), the algebra R = A/(θ) × A with the norm (x mod θ, b) ↦ x²b is a 3-Cayley–Hamilton algebra; A → R is injective and (0, θ) ≠ 0; every ring homomorphism ρ : R → M_3(B), B any commutative ring, with det(ρ r) · 1 = ρ(N(r) · 1) for all r in R, kills (0, θ) and is not injective |
| `ProcesiEmbeddingFamily.Claim` | the same for every prime p and every k ≥ 1: over A = F_p[θ]/(θ²), R = A/(θ) × A with the norm x^{pk} b, degree pk + 1, matrices of size pk + 1 |
| `LuoGroupTrace.Claim` | for every commutative ring B and all 2 × 2 matrices a, b, c, d over B that satisfy the ten defining relations of the extraspecial group 2₊^{1+4} of order 32 in Luo's presentation: 2(a² − 1) = 0 and trace(a²) = 2 |

The first part is the case p = 2, k = 1 of the second; it is kept because it is the
easiest to read against the paper.

<a id="reading-choices"></a>**How `Statement.lean` reads the paper.**

- **The norm.** It is a family of maps N_B, one for every commutative A-algebra B, given by
  the formula (x mod θ, b) ↦ x^{pk} b, and `Claim` asserts that this family is
  multiplicative, homogeneous of degree pk + 1, compatible with every homomorphism of
  A-algebras B → B' (so it is a polynomial law), and satisfies the Cayley–Hamilton
  condition over every B. The formula fixes the family, so nothing else can satisfy it.
- **Change of base ring.** B ⊗_A R is written directly as B/θB × B. That the two agree
  (the tensor product commutes with finite products and with quotients) is standard and is
  not proved in Lean; it is the one place where the Lean text is a step away from the words
  of Definition 2.1.
- **Compatible with the norm.** The hypothesis on ρ is only det(ρ r) · 1 = ρ(N(r) · 1) for
  the elements r of R itself: no map A → B is given, ρ need not respect the scalars, and no
  change of base ring is asked for. Every notion of norm-compatible embedding in Procesi's
  and in Chenevier's texts implies this, so "no injective ρ with this property" is at least
  as strong as "no embedding" in each of them.
- **Bare rings.** If the norm and the scalars are ignored, R does embed: for p = 2, k = 1,
  (x, b) ↦ diag(x, x, b) is an injective ring homomorphism into 3 × 3 matrices over A, and
  its determinant is even x²b. It does not send the scalar (0, θ) to a scalar matrix, and it
  breaks the condition above at r = (1, θ). The MathOverflow wording does not say "compatible
  with the norm"; read as asking for bare-ring embeddings, it is not answered here.
- **Universes.** B ranges over commutative rings in Lean's lowest universe. Nothing is lost:
  R is finite, so the entries of a homomorphism generate a countable ring.
- **Part 3.** The ten relations are Luo's, with bab = a⁻¹ written as baba = 1. The
  statement for every commutative ring B is the same as her statement in the universal ring
  of 2-dimensional representations.

<a id="remark"></a>**Remark: further results, proved on paper only and not claimed here.**
The work behind this page also has written proofs of three further statements. They were
read once, line by line, by the reviewing session (an AI session of the same model as the
author); no mathematician has read them, and they are not machine-checked. They are
mentioned here for context and are not part of this result:

- the examples above for every commutative ring A with an element θ ≠ 0, θ² = 0 and
  nθ = 0, in every degree n + m with m ≥ 1; in characteristic p this gives examples in
  every degree d ≥ p + 1, not only in the degrees pk + 1;
- the same phenomenon for Procesi's universal Cayley–Hamilton algebra: for the group
  algebra of D₄ × C₃ over Z/(2) in degree 3, his universal map to matrices is not injective
  (checked by an independent computer calculation, not in Lean);
- the same for Chenevier's form of the problem over the integers (arXiv:0809.0415,
  Remark 1.25): the Cayley–Hamilton algebra of the group 2₊^{1+4} × C₃ of order 96 in
  degree 3 has no embedding. Part 3 of `Claim` is the matrix lemma this argument uses.

All three fail for the same reason as the examples above, a scalar that every
representation kills; none of them touches degree 2 or the sharper question.

## Idea of the proof

**Parts 1 and 2.** Three steps, each a few lines.

1. *A norm that kills a scalar* (Rydh's example). Over A = F_p[θ]/(θ²), the map
   x mod θ ↦ x^{pk} is well defined on A/(θ) = F_p, because
   (x + θu)^{pk} = x^{pk} in characteristic p when θ² = 0. With it, A/(θ) is a
   Cayley–Hamilton algebra of degree pk; its characteristic polynomials are (t − x)^{pk}.
   The scalar θ is not zero in A but acts as zero on this algebra.
2. *One more factor keeps the scalar alive.* On R = A/(θ) × A take the product norm
   N(x, b) = x^{pk} · b. The characteristic polynomial of (x, b) is (t − x)^{pk}(t − b),
   which kills (x, b); so R is a Cayley–Hamilton algebra of degree pk + 1. Now A embeds in
   R (second coordinate), and θ · 1 = (0, θ) is not zero.
3. *Every compatible representation still kills it.* Let ρ : R → M_{pk+1}(B) respect the
   norm, and put E = ρ(1, 0), T = ρ(0, θ). Since N(1, θ) = θ, the condition at (1, θ) says
   T = c · 1 is a scalar matrix with c = det(E + c). Since (1, 0)(0, θ) = 0, cE = 0; since
   θ^{pk} = 0, c^{pk} = 0; and N(1, 0) = 0 gives det E = 0. Expanding det(E + c) in powers
   of c, every term is either det E, or c times a product of entries of E, or c^{pk+1}; all
   vanish, so c = 0 and T = 0.

**Part 3.** For every element g of the group the matrix satisfies its Cayley–Hamilton
identity g² − tr(g) g + det(g) = 0. Since z = a² is a commutator, det(z) = 1. For an
involution g the identity makes (1 + det g) g a scalar, and comparing it with an element h
such that hg = zgh gives (1 + det g)(z − 1) = 0. Applying this to the pairs (b, a), (d, c)
and (bd, a) gives 2(z − 1) = 0, and then trace(z) · 1 = z + z⁻¹ = 2z = 2 · 1 gives trace(z) = 2. In
Luo's paper this statement is a Gröbner basis computation.

**The Lean proof** follows these steps. In part 1 the determinant is expanded as a 3 × 3
determinant; in part 2 the expansion goes through the characteristic polynomial; part 3 uses
the Cayley–Hamilton identity for 2 × 2 matrices (it does not need the relations ac = ca and
bc = cb).

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh) printed, on
11 December 2026, in this repository:

```
ACCEPTED  slug=procesi_embedding_charp  result : Claim  (Claim as defined in conjectures/procesi_embedding_charp/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 2118d14b512e10ee   proof sha256: 2858fb7951893323   files:Statement Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

This says that Lean's kernel accepts `result : Claim`, that the proof rests on no axioms
beyond the three standard ones, and which versions were used. It does not say that `Claim`
is a faithful reading of the source; that was compared in a separate review, and the reading
choices are listed above. See [how results are checked](../../docs/verification.md). The same
statement and proof fingerprints were obtained in the repository where the work was done, by
the session that wrote the proof and again by the reviewing session.

**Review.** A session that wrote none of the files compared `Statement.lean` with Procesi's
published paper (fetched from the journal) and with the TeX of Luo's paper, definition by
definition and relation by relation, proved small sanity lemmas about the definitions, and
reran the checker. It found that the statement says what the sources say, for what it
covers, with the reading choices above.

**Tests by computer** ([`scripts/`](scripts/), with what each program tests in
[`scripts/README.md`](scripts/README.md)), made before the Lean proof: every ring
homomorphism from R to 3 × 3 matrices over several small rings (F_2, F_4, F_2 × F_2,
F_2[y]/(y²), and two larger local rings in reduced form), and the cases p = 3 in 4 × 4
matrices and p = 2, k = 2 in 5 × 5 matrices; none that respects the norm is injective,
while injective homomorphisms that break the norm condition exist, so the statement is not
empty. For part 3, every homomorphism from the group to GL₂(B) for B = Z/2, Z/4, Z/8 and
F_2[e]/(e²). Not part of the Lean proof.

## Is it new?

**Partly anticipated: part 3 is Luo's lemma, proved first by computer. For the examples of
parts 1 and 2, fairly sure.** Nobody else was found with a Cayley–Hamilton algebra in the
sense of Procesi's Definition 2.1 that has no norm-compatible embedding, in any
characteristic and any degree, or with a proof by hand of Luo's lemma.

**Earlier and related work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| The problem, Definition 2.1, and the computer search in degree 2 | C. Procesi, Serdica Math. J. 51 (2025); MathOverflow 501219 | 2025 |
| Step 1 of the proof (the norm x ↦ x^p on k[t]/(t^p) kills t) | D. Rydh, "Families of zero cycles and divided powers: I", [arXiv:0803.0618](https://arxiv.org/abs/0803.0618) | 2008 |
| A product of a Cayley–Hamilton norm with a multiplicative map is again a Cayley–Hamilton norm (the kind of fact used in step 2) | C. Procesi, "Cayley–Hamilton algebras and a paper by Skip Garibaldi", Isr. J. Math. 275 (2026), [arXiv:2411.01320](https://arxiv.org/abs/2411.01320) | 2024 |
| The same effect as step 1 in mixed characteristic, Γ²_Z(Z/2) ≅ Z/4 | P. Gille, E. Neher, C. Ruether, [arXiv:2401.15051](https://arxiv.org/abs/2401.15051) | 2024 |
| Part 3 (trace(a²) = 2 in every 2-dimensional representation, by a Gröbner basis computation), and the pseudocharacter of that group that is not a character | J. Luo, "Pseudorepresentations not arising from genuine representations", [arXiv:2310.16953](https://arxiv.org/abs/2310.16953), J. Number Theory 293 (2027) 57–71 | 2023 |
| The same argument as part 3 over Z/(2): an element of order 2 that is a commutator has trace 0 in a Cayley–Hamilton algebra of degree 2 (his Proposition 3.2) | C. Procesi, Serdica Math. J. 51 (2025) | 2025 |

**What was searched.** On 11 December 2026, three times while the work was done, by three
different sessions (a check of the target before the proof, a second search for earlier
work, and the two searches of the review), and once more before this page was written, from
19:51 to 20:35 UTC the same day:

- zbMATH Open (about thirty field searches on Cayley–Hamilton algebras, pseudocharacters,
  pseudorepresentations, determinant laws, polynomial laws and trace identities; the MSC
  class 16R30 for 2023–2026 title by title; the records citing Procesi's, Chenevier's,
  Luo's and Rydh's papers) and OpenAlex (phrase searches, and every work citing those papers
  and the others in the table above; nothing cites Procesi's Serdica paper yet);
- arXiv: the newest papers on these subjects and by the authors involved, and later
  versions of the papers in the table (none since the review);
- MathOverflow and Mathematics Stack Exchange (question 501219: no answer, no activity since
  5 October 2025), Zenodo, Crossref, and a general web search;
- the public collections of machine-found proofs (73 repositories cloned and searched in
  full, three very large ones by file name and code search),
  `google-deepmind/formal-conjectures` (nothing on this problem), Left to Solve
  (`lefttosolve2/open-math-agents`: nothing), the Palomar registry, `isitsolved.com`, the
  aiXiv corpus, Hexagon and the IRSI notes, and GitHub code, issues, pull requests and
  commits by the terms of the statement and by the arXiv numbers.

Nothing earlier was found for the examples of parts 1 and 2, or for a proof by hand of
part 3. The nearest items are the ones credited above. The public Lean library TauCeti has
definitions of pseudocharacters, and since 9 December 2026 a positive result in degree 2
under extra hypotheses; it does not touch this question.

**Not reached:** the published texts of Luo's paper and of Procesi's 2024 paper in Algebras
and Representation Theory (behind paywalls), the theses of C. Wang-Erickson (2013) and
J. Quast (2023) (behind bot checks), Google Scholar and MathSciNet (no route from the
machines used), and the archive of the Lean Zulip chat.

**Reasons for doubt.** The construction is short and sits two steps from facts in print
(Rydh's example and the product of norms); a specialist may have known it without writing it
down. Specialists may also regard examples of this kind as showing how the problem should
be posed rather than as an answer to it; this page does not claim more.

More on what "new" means here is in [the prior-art note](../../docs/prior-art.md). No
search can show that nobody did this before; if you know of earlier work, please
[open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the definitions and `Claim`, the conjunction of the
  three statements above.
- [`Proof.lean`](Proof.lean): `theorem result : Claim`.
- [`scripts/`](scripts/): Python programs that test parts 1 to 3 on small cases;
  [`scripts/README.md`](scripts/README.md) says what each tests and how to run it. Not part
  of the Lean proof.
- [`result.json`](result.json): the data behind this result's row on the front page.

The Lean files are byte for byte the files that were checked. Their comments refer to a
written proof and to working notes that are not in this repository; the comments are not
part of what Lean checks.
