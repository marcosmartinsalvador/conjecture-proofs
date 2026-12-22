# Outerthickness of complete graphs: K_{4t−1} is the union of t outerplanar graphs, for every t except three kinds

**Theorem.** Let t ≥ 3, and suppose that t − 1 is not a prime ≥ 23, not twice a prime p with
p ≥ 11, and not a power of 2 ≥ 32. Then the complete graph K_{4t−1} is the union of t
outerplanar graphs and of no fewer: its outerthickness is t.

**Only part of this is checked in Lean:** that t graphs are enough, each drawn on a circle
without crossings, for every t covered except twelve small ones. The rest is proved on paper.
The formula is Guy and Nowakowski's (1990), and Guy posed this case as a problem in 2002. The
excluded t stay open: infinitely many, the first t = 23 (K_91). The case t = 4 is Poranen's
(2004). **Doubt about being first:** the 1990 papers could not be read in full; if they
prove this case, the result is known ([is it new?](#is-it-new)). The proof was found, and
its Lean part written, by Claude.

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

| | |
|---|---|
| Kind | Partial result: the question is settled for every t ≥ 3 except t with t − 1 a prime ≥ 23, twice a prime p with p ≥ 11, or a power of 2 ≥ 32 |
| Outcome | θ_o(K_{4t−1}) = t proved for all other t ≥ 3; the question stays open for those three kinds |
| Source | [Y. Okada, Y. Otachi, L. Volk, "On Edge-Disjoint Maximal Outerplanar Graphs", arXiv:2601.05885v1 (9 January 2026), Introduction](https://arxiv.org/abs/2601.05885); the formula is R. K. Guy and R. J. Nowakowski's (1990), and Guy posed this case as a problem in 2002 |
| Machine check | **Part only.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) says that K_{4t−1} is the union of t graphs drawn on a circle without crossings, for three families of t that together cover every t − 1 ≥ 22 that is not a prime, twice a prime or a power of 2 (32 files). Not in Lean: the lower bound, the step from such drawings to outerplanar graphs, and twelve small values of t. See [how it was checked](#how-it-was-checked) |
| Review | The written proof was read line by line by an AI session that did not write it, which also checked every certificate with a program of its own and compared the Lean statement with the source (6 December 2026; earlier parts of the proof had three passes of a first review on 5 December). No mathematician has read it |
| Earlier work (not from here) | The single case t = 4 (K_15 into 4 outerplanar graphs) was found by computer in T. Poranen's PhD thesis (University of Tampere, 2004). The graphs the constructions start from are Guy and Nowakowski's, as described in arXiv:2601.05885 |
| New? | Less sure: no earlier proof was found for any t ≥ 3 other than t = 4, but whether the case was really open could not be settled from the 1990 papers. See [is it new?](#is-it-new) |

## Overview

A graph is *outerplanar* if it can be drawn in the plane without crossings and with every
vertex on the outer face. The *outerthickness* θ_o(G) of a graph G is the least number of
outerplanar graphs whose union is G. An outerplanar graph on n ≥ 2 vertices has at most
2n − 3 edges, so counting edges gives a lower bound for every graph.

For the complete graphs, R. K. Guy and R. J. Nowakowski (1990) gave the formula
θ_o(K_n) = ⌈(n + 1)/4⌉, except θ_o(K_7) = 3. Okada, Otachi and Volk (January 2026) say that
the case n ≡ 3 (mod 4) was left open: Guy and Nowakowski stated so in their second paper of
1990. In 2002 Guy himself listed "show that the outerthickness of K_{4n-1} is n (provided
n ≠ 2)" as a problem. For n = 4t − 1 the count of edges gives θ_o(K_{4t−1}) ≥ t, and t + 1
graphs always suffice (because θ_o(K_{4t}) = t + 1). So the question is whether t graphs
suffice, for every t ≥ 3. (For t = 2 they do not: θ_o(K_7) = 3.)

**What is proved.** θ_o(K_{4t−1}) = t for every t ≥ 3 such that t − 1 is not a prime ≥ 23,
not twice a prime p with p ≥ 11, and not a power of 2 ≥ 32. It comes in three parts:

- every t from 3 to 22, by explicit decompositions;
- every t ≡ 1 (mod 3), by two families of constructions that grow without bound;
- every t with t − 1 = u·d, where d is odd, d ≥ 5, u ≥ 4 and u ≠ 6, by a lifting
  construction.

Together they give every t ≥ 3 except the three kinds above. Among the 399 values
t − 1 = 2, …, 400, this settles 283.

**What is not proved.** Every t with t − 1 a prime ≥ 23, twice a prime p with p ≥ 11
(22, 26, 34, 38, …) or a power of 2 ≥ 32. These are infinitely many; the smallest is
t = 23 (K_91), and among t − 1 ≤ 400 there are 116 of them (70 primes, 42 numbers 2p and
32, 64, 128, 256). The method used here does not reach them (see
[PROOF.md](PROOF.md), section 6).

**Credit.** The single case t = 4 is not new: a decomposition of K_15 into 4 outerplanar
graphs was found by computer in T. Poranen's thesis (Tampere, 2004). The graphs that the
constructions start from are Guy and Nowakowski's, as described in arXiv:2601.05885.

**The doubt about being first** is set out under [is it new?](#is-it-new). In short: that
the case is open rests on arXiv:2601.05885 and on Guy's problem of 2002; the 1990 papers
could not be read in full, and the first of them states the full formula as its Theorem 1.

## The statement as printed

Y. Okada, Y. Otachi, L. Volk, "On Edge-Disjoint Maximal Outerplanar Graphs",
[arXiv:2601.05885v1](https://arxiv.org/abs/2601.05885) (9 January 2026, the only version),
Introduction:

> Guy and Nowakowski [...] determined the outerthickness of K_n in most cases, but as they
> stated in the follow-up paper [...], the case of n ≡ 3 mod 4 actually remains open.

The two "[...]" stand for the citations of the two 1990 papers: R. K. Guy, R. J. Nowakowski,
"The outerthickness & outercoarseness of graphs I. The complete graph & the n-cube", in
*Topics in Combinatorics and Graph Theory*, Physica-Verlag, 1990, 297–310
([doi:10.1007/978-3-642-46908-4_34](https://doi.org/10.1007/978-3-642-46908-4_34)); and
"... II. The complete bipartite graph", in *Contemporary Methods in Graph Theory*,
BI-Wissenschaftsverlag, 1990, 313–322.

The formula attributed to the first paper, θ_o(K_n) = ⌈(n + 1)/4⌉ except θ_o(K_7) = 3,
predicts θ_o(K_{4t−1}) = t for every t ≥ 3. That is the question taken up here, and it is
the problem R. K. Guy posed as Problem 2 of "Three problems between graph theory and
topology", an abstract of a talk at the Third Combinatorics Day, University of Lethbridge,
28 November 2002 ([PDF](https://www.cs.uleth.ca/~holzmann/combday3/all.pdf), page 1).
"Show that" could in principle introduce an exercise and not an open problem; this is one
reason why the doubt below is smaller with it, but not gone.

## What is proved

The full proof is in [PROOF.md](PROOF.md). Its Theorem has four parts, and its Corollary
collects them:

- (1) θ_o(K_{4t−1}) = t for 3 ≤ t ≤ 22;
- (2) θ_o(K_{4t−1}) = t for every t ≥ 4 with t ≡ 1 (mod 3);
- (3) θ_o(K_{4t−1}) = t when t − 1 = d·u with d ≡ 1 (mod 4) and
  u ∈ {8, 10, 11, 13, 14, 16, 17, 19, 20} (contained in (1) and (4); kept because it gives
  other decompositions);
- (4) θ_o(K_{4t−1}) = t when t − 1 = u·d with d odd, d ≥ 5, u ≥ 4 and u ≠ 6;
- **Corollary:** θ_o(K_{4t−1}) = t for every t ≥ 3, unless t − 1 is a prime ≥ 23, twice a
  prime p with p ≥ 11, or a power of 2 ≥ 32.

Each part has a lower bound and an upper bound. The lower bound is the count of edges:
K_{4t−1} has (4t − 1)(2t − 1) edges, and t − 1 outerplanar graphs on 4t − 1 vertices hold at
most (t − 1)(8t − 5), which is fewer. The upper bound is a construction of t outerplanar
graphs whose union is K_{4t−1}.

Choices made in reading the source:

- "The union of t outerplanar graphs" and "a partition of the edges into t outerplanar
  graphs", which is how arXiv:2601.05885 defines outerthickness, give the same number,
  because a subgraph of an outerplanar graph is outerplanar. (The graphs built in the proof
  are edge-disjoint anyway.)
- Outerplanarity is used in one direction only: a graph whose vertices can be put on a
  circle so that no two edges, drawn as chords, cross is outerplanar (the drawing is a plane
  drawing with every vertex on the outer face).

### What the Lean claim says

[`Statement.lean`](Statement.lean) imports only Mathlib. It defines, for a graph on `Fin n`:

- `HasCircularDrawing G`: there is an injective `pos : Fin n → ℕ` (the order of the vertices
  around a circle) such that no two edges {x, y} and {u, v} of G have
  `pos x < pos u < pos y < pos v`. Two chords cross exactly when their four ends alternate
  around the circle, so this forbids every crossing and nothing else;
- `CoveredByCircular n t`: there are t graphs on `Fin n`, each with a circular drawing, such
  that every pair of distinct vertices is an edge of one of them.

`Claim` is the conjunction of three statements:

- **(A)** for every j ≥ 1, `CoveredByCircular (12 j + 3) (3 j + 1)`: with t = 3j + 1, this is
  the upper bound of part (2);
- **(B)** for all u ≥ 4 with u ≠ 6 and every odd d ≥ 5, `CoveredByCircular (4 u d + 3) (u d + 1)`:
  with t − 1 = u·d, the upper bound of part (4), with exactly its hypotheses;
- **(C)** for every m ≥ 22 such that m is not a prime (`¬ m.Prime`), not twice a prime
  (`∀ p, p.Prime → m ≠ 2 * p`) and not a power of 2 (`∀ k, m ≠ 2 ^ k`),
  `CoveredByCircular (4 m + 3) (m + 1)`: with m = t − 1, the upper bound of the Corollary
  for every t − 1 ≥ 22.

There is no subtraction or division of natural numbers in `Claim`. As a check that (C) has
content: m = 25 meets its hypotheses.

**What `Claim` does not say**, and the file says so too:

- the lower bound (the count of edges);
- that a graph with a circular drawing is outerplanar. Mathlib has no outerplanar graphs, so
  `Claim` is stated with circular drawings, and this one-line step is on paper;
- the twelve values t − 1 ∈ {2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19}, which are in
  neither (A) nor (B) (the multiples of 3 are in (A), and 20 = 4·5 is in (B)). They are part
  (1), done by explicit certificates in [`certs/`](certs/) that [`verify.py`](verify.py)
  checks in full.

## Idea of the proof

Write m = t − 1, so K_{4t−1} = K_{4m+3}.

1. **The base graphs** (section 1). On the vertices Z_{4m}, Guy and Nowakowski's
   construction gives m edge-disjoint outerplanar graphs G_0, …, G_{m−1}, each a cyclic shift
   of one graph made of four "fans" and "zigzags"; together they hold every edge of K_{4m}
   except m diameters {x, x + 2m}. This is proved in full in PROOF.md.
2. **Three more vertices and one more graph** (section 2). Add three new vertices A, B, C.
   Each of them is attached to every G_i through a small *item*: either an *ear* (the new
   vertex is put between two neighbours of the circular order) or a *tripod* (one zigzag
   edge is removed and the new vertex takes its place, joined to three vertices). If the
   items satisfy four finite conditions, called a *strict solution of size m*, then
   everything that is left over (the edges among A, B, C, the edges from each new vertex to
   its "zone", the removed zigzag edges and the remaining diameters) forms one more graph
   with a circular drawing. That gives m + 1 graphs: Theorem A.
3. **Making strict solutions for infinitely many m.** A strict solution of size m is a
   finite object, and solutions for small m were found by a SAT solver. Four constructions
   turn small solutions into larger ones:
   - *blowing up* (Theorem B): a solution of size q with an evenness property gives one of
     every size qw;
   - *growing families* (Theorem C): a solution with extra data gives solutions of all sizes
     q + ks; two such families, of sizes 21 + 9k and 24 + 9k, together with the solutions of
     sizes 3, 6, 9 (blown up), 12 and 15, give every m divisible by 3, which is part (2);
   - *lifting* (Theorems D and E): a solution of size u gives one of size d·u for suitable
     odd d, by repeating it around a circle d times longer. Theorem E lifts a weaker object,
     a *twisted solution*, which exists for small u where no strict solution of the right
     kind is known;
   - *stretching and growing twisted solutions* (Theorems F and G), which give twisted
     solutions of every size u ≥ 4 other than 6 (Proposition T); lifting them gives part (4).
4. **The Corollary** is arithmetic: if m ≥ 22 is not divisible by 3 and is not a prime,
   twice a prime or a power of 2, then m = u·d with d odd, d ≥ 5, u ≥ 4 and u ≠ 6. For
   m ≤ 21 the explicit solutions and decompositions of part (1) are used.

Why the method stops at primes, twice a prime and powers of 2: there is no twisted solution
of size 1 or 2, so those sizes cannot be lifted from smaller ones (PROOF.md, section 6; this
rests on a solver and is not used in the proof).

The Lean proof of (B) does not go through Theorems E, F and G one by one: it builds the
lifted member of a twisted family directly and applies the Lean form of Theorem A. So the
machine-checked statements do not depend on the written proofs of Theorems B, D, E, F and G.

## How it was checked

**The proof as a whole is not machine-checked.** Mathlib has no outerplanar graphs, so the
step from a circular drawing to an outerplanar graph is not in Lean. The lower bound (a count
of edges, with the fact that an outerplanar graph on n ≥ 2 vertices has at most 2n − 3
edges, F. Harary, *Graph Theory*, 1969, Corollary 11.9) is also on paper only, and so are
the twelve values of t − 1 named above.

### The part checked in Lean

**Machine-checked:** for every t ≥ 4 with t ≡ 1 (mod 3), for every t with t − 1 = u·d
(u ≥ 4, u ≠ 6, d ≥ 5 odd), and for every t with t − 1 ≥ 22 not a prime, twice a prime or a
power of 2: K_{4t−1} is the union of t graphs each drawn on a circle without crossings. This
is `Claim`; see [what the Lean claim says](#what-the-lean-claim-says).

**Not machine-checked:** the lower bound; the step from circular drawings to outerplanar
graphs; the values t − 1 ∈ {2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19}.

The 32 Lean files define their own versions of the strict solutions, growing families and
twisted families, and the solutions the proof uses are written into table files, whose
conditions Lean's kernel checks by `decide` (no `native_decide`).

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh), run on 10 December 2026 in
the repository where the work was done (the Lean files here are copies of the files
there, unchanged), printed:

```
ACCEPTED  slug=outerthickness_complete_graphs  result : Claim  (Claim as defined in conjectures/outerthickness_complete_graphs/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: e1332760efb63e42   proof sha256: 2b365d647eaa8c9e   files:Statement Core Pos Tab Assemble Nine GenNC GenA GenC TabS03 TabS06 TabS12 TabS15 TabF21 TabF24 GenT TabW04e1 TabW04e3 TabW05e1 TabW05e3 TabW07e3 TabG07e1 TabG08e1 TabG08e3 TabG09e1 TabG09e3 TabG10e1 TabG10e3 TabG11e3 PartB PartC Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

That day one comment line of `Statement.lean` was corrected (the name of an author of
arXiv:2601.05885); with comments removed the file is the same as before, and only the
statement fingerprint changed (it was `af2704eb204034c6`). The automatic check of this
repository accepted the corrected files the same day. The earlier files were checked on
6 December 2026, there and in this repository
(`tools/check_lean.sh outerthickness_complete_graphs --trusted-ref origin/main`): both runs
printed the same block with the old fingerprint, except that in this repository the note
on the checker reads "(same as origin/main)", the name of the reference it was compared
with.

This says that Lean's kernel accepts `result : Claim` with the three standard axioms only.
It does not say that `Claim` is a faithful reading of the question; the last line of the
output refers to the review record, which is not in this repository, and what it found is
summarised here. See [how results are checked](../../docs/verification.md).

**Who compared the statement.** `Statement.lean` was compared with the source and with
[PROOF.md](PROOF.md) by AI sessions that wrote none of the Lean files: (A) by one session on
5 December 2026; (B) and (C), when they were added, by the author of PROOF.md; and all three
again, on its own, by the independent review of 6 December 2026, which also ran the checker
again. None of them found a difference between `Claim` and the upper bounds it is meant to
state. The Lean proofs themselves were not read in review; the kernel checked them. No
mathematician has compared the statement with the source.

### Besides the Lean check

What stands in for a machine check for the rest is weaker, and is this:

1. **An independent review.** An AI session that wrote none of the proof, the certificates,
   the scripts or the Lean files read the whole of [PROOF.md](PROOF.md) line by line on
   6 December 2026, trying to break it, and found no gap; its findings were about wording
   and are applied. The earlier parts of the proof (sections 0 to 3b) had also been read in
   three passes of a first review on 5 December 2026.
2. **Certificates and a test script.** [`verify.py`](verify.py) (standard library only)
   builds the graphs from the formulas of PROOF.md and checks every certificate in
   [`certs/`](certs/): for each decomposition it checks that no graph has two crossing
   chords in its circular order, that the graphs are edge-disjoint, and that every edge of
   K_{4m+3} is present. It checks the four explicit decompositions of K_11, K_19, K_23 and
   K_31 (t = 3, 5, 6, 8), the strict solutions of part (1), and the constructions of
   sections 3 to 3d on many sizes: blow-ups and growing families up to more than 400
   vertices, part (4) for every u from 4 to 150 except 6, and the Corollary for each of the
   487 values of t − 1 from 22 to 1200 that are not a prime, twice a prime, a power of 2 or a
   multiple of 3. Run here, `python3 verify.py` took about 75 seconds and exited with code 0;
   its last lines were:

   ```
   part (4): for every u from 4 to 150 except 6 and both types, the twisted solution named in the proof has reach <= 5 (type 1), <= 7 (type 3); its lift by d = 5, resp. 7, is a strict solution
   Corollary: for the 487 values of t - 1 from 22 to 1200 that are not a prime, twice a prime, a power of 2 or a multiple of 3, the strict solution of the proof was built and checked ((S0)-(S4); the first 31 also with the full check of the t graphs)
   ```
3. **Two more checkers**, not part of this page. The review wrote its own checker from the
   text of PROOF.md before it read `verify.py`. It rebuilt every construction from the
   definitions, checked the strict solution built by the proofs for each of the 2322 values
   t − 1 ≤ 3000 that the machine-checked parts cover, and for those with t − 1 ≤ 170 built
   the t graphs and checked in full that they are drawn without crossings and that their union is
   K_{4t−1}. It also damaged solutions on purpose (600 strict solutions, 236 twisted
   solutions, 245 families), and all were rejected. The checker of the first review tested
   outerplanarity without the circular orders of the proof (a graph plus one vertex joined to
   all others is planar exactly when the graph is outerplanar) and accepted the certificates
   it was run on.

The twelve values of t − 1 that are not in Lean are finite cases: for each of them the
certificate in [`certs/`](certs/) is a complete decomposition, checked in full by
`verify.py` and by the review's checker. Computations are evidence for the constructions
in general, not a proof, and nobody outside this project has read the written part.

## Is it new?

**Less sure.** No earlier proof was found for any t ≥ 3 other than t = 4, but there is a
stated reason for doubt.

**The doubt.** That the case n ≡ 3 (mod 4) was open rests on two texts: arXiv:2601.05885
(above), and R. K. Guy's problem of 2002, posed by one of the two 1990 authors twelve years
after their papers. Neither 1990 paper could be read in full. The first two pages of the
first paper can be read in the publisher's preview, and its Theorem 1, on page 297, states
the full formula: "The outerthickness of K_n is ⌈(n+1)/4⌉, except that θ_o(K_7) = 3". The
pages with the argument for general n (299 and after) could not be read, so it is not known
here whether that argument covers n ≡ 3 (mod 4); arXiv:2601.05885 says that the second
paper states that this case remains open. At least five later texts, among them the annotated
bibliography of Mäkinen and Poranen on thickness and outerthickness and Poranen's thesis,
quote the full formula as proved, citing the first paper, and the review of that paper in
zbMATH Open (by J. Mitchem) lists the formula among the results proved in it. The first
paragraph of the first paper also says that some of its results were obtained independently
by L. S. Mel'nikov and presented at the 6th Hungarian Combinatorics Colloquium in Eger in
1981; no paper of his on outerthickness was found, and which results he had is unknown.
**If the 1990 papers or Mel'nikov's work contain a correct proof of this case, this is a
known result, not a new one.**

**Already in the literature:** the case t = 4 (K_15), found by a simulated-annealing
heuristic in T. Poranen, *Approximation Algorithms for Some Topological Invariants of
Graphs*, PhD thesis, University of Tampere, 2004
([trepo.tuni.fi/handle/10024/67422](https://trepo.tuni.fi/handle/10024/67422)), Tables 8.1
and 8.11. No other decomposition of a K_{4t−1} into t outerplanar graphs, t ≥ 3, was found,
apart from θ_o(K_7) = 3 for t = 2.

**What was searched.** The last search was made on 22 December 2026, with a program that asks
arXiv, OpenAlex, zbMATH Open, Zenodo, GitHub (code, issues, commits, repositories), the
Palomar registry and ten other collections of machine-found results. All of them answered,
and nothing was found beyond t = 4. The fullest search was made on 6 December 2026, 00:12 to
00:32 UTC, for any proof of θ_o(K_{4t−1}) = t for all t, for an infinite family of t, or for a single
t ≥ 3: arXiv (ten queries; arXiv:2601.05885 is still at version 1); OpenAlex, including the
works that cite the source (none), the works that cite the first 1990 paper (24) and every
work found for "outerthickness" (45); zbMATH Open (21 records, and the works citing both
1990 papers); GitHub code, issue, pull request and repository search (about 25 queries);
public registries and collections of machine-found proofs; MathOverflow and Mathematics Stack
Exchange; and Semantic Scholar (the passages of later papers that cite the first 1990
paper). Nothing was found beyond t = 4. Several earlier searches during 5 December 2026,
and one from 23:50 UTC on 5 December to 00:00 UTC on 6 December, each by a session that did
not write the proof, covered the same places and also Crossref, Zenodo, OEIS, Wikipedia, the
Internet Archive and the Open Problem Garden, with the same verdict.
What "new" means here: [docs/prior-art.md](../../docs/prior-art.md).

**Could not be read or searched:** the second 1990 paper; pages 299 to 310 of the first; the
MathSciNet reviews of both (MR 92k:05044a/b); Guy's announcement of 1974 beyond a snippet;
Google Scholar, Google Books, HathiTrust, DBLP and Project Euclid (access refused or limits
reached).

No search can show that nobody did this before; if you know of earlier work, in particular
a proof in the 1990 papers, please [open an issue](../../README.md#corrections).

## Files

- [PROOF.md](PROOF.md): the written proof (sections 0 to 6), with what is machine-checked and
  what is not in its header.
- [`Statement.lean`](Statement.lean): the definitions `HasCircularDrawing`,
  `CoveredByCircular` and `Claim` (see [what the Lean claim says](#what-the-lean-claim-says)).
- [`Proof.lean`](Proof.lean): `theorem result : Claim`, from part (A) proved there and the
  helper files:
  - [`Core.lean`](Core.lean), [`Pos.lean`](Pos.lean): non-crossing edge relations on
    positions, and the positions of the vertices in the circular orders of the base graphs;
  - [`Tab.lean`](Tab.lean), [`Assemble.lean`](Assemble.lean), [`Nine.lean`](Nine.lean): the
    blow-up of the solution of size 9 (Theorem B), K_{36w+3} by 9w + 1 graphs;
  - [`GenNC.lean`](GenNC.lean), [`GenA.lean`](GenA.lean): Theorem A, for any strict solution
    given as tables;
  - [`GenC.lean`](GenC.lean): Theorem C, growing families;
  - [`GenT.lean`](GenT.lean): twisted solutions and twisted families, grown and lifted (the
    composition of Theorems G, E and A);
  - [`PartB.lean`](PartB.lean): part (B) of `Claim`, the case split of Proposition T;
  - [`PartC.lean`](PartC.lean): part (C) of `Claim`, the arithmetic of the Corollary;
  - the tables, each generated from a certificate in [`certs/`](certs/) and checked by
    `decide`: [`TabS03.lean`](TabS03.lean), [`TabS06.lean`](TabS06.lean),
    [`TabS12.lean`](TabS12.lean), [`TabS15.lean`](TabS15.lean) (strict solutions),
    [`TabF21.lean`](TabF21.lean), [`TabF24.lean`](TabF24.lean) (growing families),
    [`TabW04e1.lean`](TabW04e1.lean), [`TabW04e3.lean`](TabW04e3.lean),
    [`TabW05e1.lean`](TabW05e1.lean), [`TabW05e3.lean`](TabW05e3.lean),
    [`TabW07e3.lean`](TabW07e3.lean) (twisted solutions),
    [`TabG07e1.lean`](TabG07e1.lean), [`TabG08e1.lean`](TabG08e1.lean),
    [`TabG08e3.lean`](TabG08e3.lean), [`TabG09e1.lean`](TabG09e1.lean),
    [`TabG09e3.lean`](TabG09e3.lean), [`TabG10e1.lean`](TabG10e1.lean),
    [`TabG10e3.lean`](TabG10e3.lean), [`TabG11e3.lean`](TabG11e3.lean) (twisted families).
- [`verify.py`](verify.py): the test script (`python3 -I verify.py`, about 75 seconds,
  standard library only; not part of the Lean proof).
- [`certs/`](certs/): the certificates, as JSON: explicit decompositions (`explicit_n*.json`),
  strict solutions (`strict_m*.json`), all-even patterns (`pattern_q*.json`), growing families
  (`family_q*.json`), twisted solutions (`twisted_u*.json`) and twisted families
  (`twfamily_q*.json`). PROOF.md, section 4, says which ones the proof uses.
- [`result.json`](result.json): the data behind this result's row on the front page.

The 32 Lean files and `verify.py` are byte for byte the files that were checked. Their
comments refer to PROOF.md and its numbering, and sometimes to working notes and generator
scripts that are not in this repository; the comments are not part of what Lean checks.
