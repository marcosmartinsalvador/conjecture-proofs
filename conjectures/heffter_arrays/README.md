# Integer Heffter array sets of widths three and five: Morini and Pellegrini's Problems 1 and 2

**Proved on paper, not machine-checked.** An integer Heffter array set IHS(m, k; c) is a
list of c full m × k arrays whose rows and columns all add up to zero and whose entries use
each of the numbers 1, 2, …, mkc exactly once, up to sign. In a preprint of 2025, F. Morini
and M. A. Pellegrini showed that two problems about such sets, one for k = 3 and one for
k = 5, were all that was left of the integer part of a conjecture of Archdeacon from 2015. This
page solves both problems: the sets exist **for every admissible size, for k = 3 and for
k = 5**. Some cases were found earlier by others (see [is it new?](#is-it-new)). The proof was
found by OpenAI's GPT-6.3 Astra, then reviewed with Claude. No proof assistant has checked
it: it is a written proof, read line by line by a session that did not write it, and tested
by the programs in [`scripts/`](scripts/).

**Read:** [written proof](PROOF.md) · [idea of the proof](#idea-of-the-proof) · [how it was checked](#how-it-was-checked) · [is it new?](#is-it-new)

| | |
|---|---|
| Kind | Full resolution of Problems 1 and 2 as printed |
| Outcome | Proved: for c ≥ 1 and odd m with mkc ≡ 0, 3 (mod 4), an IHS(m, k; c) exists for k = 3, m ≥ 5 and for k = 5, m ≥ 7 |
| Source | [F. Morini and M. A. Pellegrini, "An update on the existence of integer Heffter arrays", arXiv:2510.08302v1](https://arxiv.org/abs/2510.08302) (October 2025), Problems 1 and 2, page 3 |
| Machine check | **None yet.** Nothing in the construction is out of Lean's reach; see [how it was checked](#how-it-was-checked) |
| Review | The proof was found by GPT-6.3 Astra and reviewed with Claude, in a session that read it line by line on 2026-12-12 and found no hole; its finite checks and the sets it builds were tested by two programs written from the text alone |
| New? | Partly anticipated. See [is it new?](#is-it-new) |

## Overview

A *Heffter array* is a partly filled table of numbers in which every row and every column adds
up to zero (in Archdeacon's general definition, modulo a fixed odd number), and in which no
two entries agree up to sign. D. S. Archdeacon introduced them in
a paper of 2015 because they give pairs of cycle systems that are "orthogonal" to each
other, and, with extra conditions, embeddings of complete graphs on surfaces in which every face is a cycle of
a prescribed length. An *integer* Heffter array H(M, N; s, k) has M rows and N columns; each
row has s filled cells and each column k, and the entries, up to sign, are exactly
1, 2, …, Nk; the sums are taken in the integers. Archdeacon conjectured (Conjecture 6.3 of
his paper) that the obvious necessary conditions for these arrays are also sufficient. The
square case and the case with no empty cells were settled by 2017; the rectangular case with
empty cells has been the subject of a series of papers since.

Later papers reduced much of the question to arrays of a simpler kind. An *integer Heffter array set*
IHS(m, k; c) is a list of c full m × k arrays, every row and column adding up to zero, whose
entries use 1, 2, …, mkc exactly once up to sign. Placing such arrays along a diagonal gives
an integer Heffter array with empty cells. In a preprint of October 2025 Morini and Pellegrini showed that,
apart from two families, everything was done, and asked for those two families as Problems 1
and 2: the sets of width k = 3 and of width k = 5 with m odd.

**This page constructs both families**, and slightly more (the number of rows m need not be
coprime to k):

> For c ≥ 1 and odd m with mkc ≡ 0, 3 (mod 4), an IHS(m, 3; c) exists for every m ≥ 5, and an
> IHS(m, 5; c) exists for every m ≥ 7.

The condition mkc ≡ 0, 3 (mod 4) cannot be dropped: it is necessary for any IHS(m, k; c).

**A consequence, not part of the claim.** With the theorem, the integer clause of
Archdeacon's conjecture follows from published results together with one preprint that has
not been refereed (Morini and Pellegrini's own paper of 2025). See
[what is proved](#what-is-proved).

**Who did what.** The proof was found by OpenAI's GPT-6.3 Astra, then reviewed with Claude.
In more detail: GPT-6.3 Astra found the construction and its data on 11 December 2026,
working in the same project as the Claude sessions behind the other results in this
repository. A Claude session then treated it as it would any other candidate: it read the
proof line by line, had its finite checks and the sets it builds tested by programs written
from the text without sight of Astra's programs, read the cited papers in their sources,
checked the two results of the 2025 preprint that the consequence needs, and repeated the
search for earlier work. That search found an earlier manuscript covering two special cases,
and this page claims accordingly. [`PROOF.md`](PROOF.md), the programs in
[`scripts/`](scripts/) and this page were then written from scratch with Claude. So the
mathematics, including the sixteen base records and seven patterns of the appendices of
`PROOF.md`, is GPT-6.3 Astra's; the written proof as it stands here, the layout of the data,
the programs and this page were made with Claude.

## The statement as printed

F. Morini and M. A. Pellegrini, "An update on the existence of integer Heffter arrays",
[arXiv:2510.08302v1](https://arxiv.org/abs/2510.08302) (October 2025; one version, no journal
version found), page 3:

> A solution to the following two problems would allow to provide a complete proof of
> Archdeacon's conjecture on the existence of integer Heffter arrays.
>
> **Problem 1.** Construct an IHS(m, 3; c) for any c ≥ 1 and any m ≥ 3 such that m is odd,
> gcd(m, 3) = 1 and mc ≡ 0, 1 (mod 4).
>
> **Problem 2.** Construct an IHS(m, 5; c) for any c ≥ 1 and any m ≥ 5 such that m is odd,
> gcd(m, 5) = 1 and mc ≡ 0, 3 (mod 4).

The same two families are asked for in the conclusions of M. A. Pellegrini and T. Traetta,
"Toward a solution of Archdeacon's conjecture on integer Heffter arrays", J. Combin. Des. 33
(2025) 310–323 ([arXiv:2407.15183](https://arxiv.org/abs/2407.15183)).

The definition, in other words than the papers'. IHS(m, n; c) is a list of c arrays with m
rows and n columns, every cell filled, every row and every column adding up to 0 in the
integers, such that the absolute values of all mnc entries are 1, 2, …, mnc, each once.

## What is proved

**Theorem** ([`PROOF.md`](PROOF.md), Theorem 1). Let c ≥ 1 and let m be odd with
mkc ≡ 0 or 3 (mod 4). Then an IHS(m, k; c) exists for k = 3 and every m ≥ 5, and for k = 5
and every m ≥ 7.

Reading choices:

- **The support.** Both papers that define IHS (Pellegrini–Traetta, Definition 1.7;
  Morini–Pellegrini 2025, Definition 1.4) write that the set Ω of entries and −Ω form "a
  partition of {1, …, 2mnc}". That is the wording for arrays modulo 2mnc + 1, where −x stands
  for 2mnc + 1 − x. For integer entries the meaning, used in every construction of those
  papers and in their definition of an integer Heffter array, is that the absolute values of
  the entries are 1, …, mnc, each once. That is the definition used here.
- **The residue conditions.** For k = 3, Problem 1's mc ≡ 0, 1 (mod 4) is the same as
  3mc ≡ 0, 3; for k = 5, Problem 2's mc ≡ 0, 3 is the same as 5mc ≡ 0, 3. Coprimality removes
  m = 3 from Problem 1 and m = 5 from Problem 2. So the theorem contains every case of both
  problems; it does not need the coprimality conditions.
- **"Construct".** The proof is an explicit construction: `scripts/construct.py` prints the
  set for any admissible (m, k, c).

**A consequence, together with other results (not part of the claim).** An integer Heffter
array H(M, N; s, k) exists if and only if 3 ≤ s ≤ N, 3 ≤ k ≤ M, Ms = Nk and
Nk ≡ 0, 3 (mod 4): the integer clause of Archdeacon's Conjecture 6.3 (D. S. Archdeacon,
Electron. J. Combin. 22 (2015) #P1.74), in the form in which the later papers state it. This
follows from the theorem and from

- F. Morini, M. A. Pellegrini, Discrete Math. 345 (2022) 113073, Theorems 1.4 and 1.5
  (refereed);
- M. A. Pellegrini, T. Traetta, J. Combin. Des. 33 (2025), Theorem 1.8 (refereed);
- F. Morini, M. A. Pellegrini, arXiv:2510.08302v1, **Theorem A and Lemmas 4.1 and 4.2
  (a preprint, not refereed)**.

The short reduction is written out in [`PROOF.md`](PROOF.md), section 10, and labelled there
as conditional. The reviewers checked the two lemmas and the theorem taken from the preprint
(see [how it was checked](#how-it-was-checked)), but a check by the reviewers is not a refereed
publication, so this page does not claim the integer clause. Conjecture 6.3 has two further
clauses (Heffter arrays modulo 2nk + 1, and shiftable arrays); nothing is said about them here.

## Idea of the proof

The full argument is in [`PROOF.md`](PROOF.md). Here is its shape.

**Heights 4 and h.** Write m = h + 4p with h = 7 or 9. A block of height h with p blocks of
height 4 written under it is a block of height m, because rows keep their sums and column sums
add. So it is enough to make c zero-sum blocks of height h and pc of height 4, all of width k,
whose labels (absolute values) are 1, …, mkc. The case m = 5 is handled separately, with
blocks of height 5.

**A base, and room left in twelve intervals.** A finite number of blocks, the *base*, is
written with entries ±(i + jT), where i runs once through 1, …, D and the *weight* j grows
with i. If every line sums to zero both in the i's and in the j's, the base is a set of
zero-sum blocks for every value of T; as T grows, the labels of weight j move up by jT, and
the room they leave is twelve free intervals of length T. The base depends only on the
residues of m and c, so sixteen base records suffice; they are given in full in the appendix
of `PROOF.md`.

**Triples that fill the room.** The twelve intervals are used in two groups of six. In each
group, triples (x, y, x + y) are taken with x running through a low interval two at a time
and y running down through one interval while x + y runs up through another; a few linear
relations on the sizes of the weight classes of the base make the intervals line up exactly.
A run of n consecutive triples of both kinds is fed into a fixed *pattern*: a block whose
entries are ±(affine expressions) in the starting values, with all line sums identically zero.
Runs of two give a block of height 4, runs of h give two blocks of height h, and for width 5
each run also takes 4n consecutive numbers from the top. Six patterns cover k = 3, 5 and
h = 7, 9, and one more handles the case m = 5 with groups of ten steps. Cutting the steps into
the right numbers of runs of two and of h gives exactly the blocks needed.

Everything that is checked by computation is a finite check on integers (positions, weights
and coefficients), so it holds for all parameters at once.

## How it was checked

**There is no machine check yet.** Nothing in the construction is out of Lean's reach: it is
finite data together with interval arithmetic, and a Lean proof may follow. The proof is
published first in written form. A proof on paper can read well and still have a hole in it,
so here is what was done instead.

1. **A review of the original proof.** A Claude session that had not written the proof read
   GPT-6.3 Astra's text line by line, trying to break it, and re-derived every step by hand,
   including the bookkeeping of the free intervals and the case analysis that leads to the
   sixteen base records. It compared the theorem with the two problems, and the consequence
   with Archdeacon's conjecture, using the sources of the papers, which a helper agent of that session read in their
   TeX and quoted exactly. It found no hole. The proof was then written out afresh as
   [`PROOF.md`](PROOF.md), and the same session read that text line by line as well, redoing
   the computations of its sections 3 to 7 and 10 by hand; the tables of its appendices are
   checked by the program of item 4.
2. **Two checking programs written from the text.** The reviewing session and, separately,
   a helper wrote programs from the words of the original proof alone, without sight of
   Astra's programs. Both verified the two finite checks of the proof with line sums computed
   as exact affine forms, and both built array sets from scratch and tested each one against
   the definition. In the review (not public) the reviewer's program built all 1,710
   admissible sets with m ≤ 61, c ≤ 60; the helper's program tested the bookkeeping of the
   intervals for every base record and every T from 0 to 200, built and tested all 79,400
   admissible sets with m ≤ 401, c ≤ 400, 3,000 random ones with m ≤ 2001, c ≤ 2000 and 373
   edge cases, and caught each of nine deliberate corruptions of the data. No failure.
3. **The preprint results behind the consequence.** A helper read the source of
   arXiv:2510.08302 and checked its Lemmas 4.1 and 4.2 symbolically for every c (and
   numerically for c ≤ 2000). It read the proof of Theorem A line by line, wrote out one step
   that the preprint only sketches, and built and tested all 4,128 non-tight arrays of that
   theorem's class with M, N ≤ 150. No error was found.
4. **The programs on this page.** [`scripts/data.json`](scripts/data.json) holds the base
   records and patterns, with every entry written as an affine expression;
   [`scripts/check.py`](scripts/check.py) checks that the tables printed in `PROOF.md` are
   those of the data file, checks Lemmas 3 to 9 of `PROOF.md` (the base records and patterns
   symbolically, the bookkeeping of the labels numerically) and builds and tests sets with
   [`scripts/construct.py`](scripts/construct.py), using a test of the definition that shares
   no code with the construction. The saved run
   ([`scripts/output/check.txt`](scripts/output/check.txt)) built and tested 7,390 sets
   (3,723 of width 3 and 3,667 of width 5): all 7,350 admissible ones with m ≤ 151 and
   c ≤ 100, and 40 random larger ones; a longer run is in
   [`scripts/output/check_large.txt`](scripts/output/check_large.txt). Six deliberate
   corruptions of the data or of a set were all rejected.
   [`scripts/reduction.py`](scripts/reduction.py) checks the case analysis of the consequence
   for all 50,162 admissible (M, N, s, k) with M, N ≤ 150 and builds and tests the 674 arrays
   in that range that come from the theorem
   ([`scripts/output/reduction.txt`](scripts/output/reduction.txt)).

**What this does not give.** The programs test finitely many cases; the theorem for all sizes
rests on the written proof, whose finite part (the data) is checked symbolically. The proof
was found, reviewed and written out again by AI models; no mathematician has read it. The
consequence for Archdeacon's conjecture rests in addition on two results of a preprint that
has not been refereed (Morini and Pellegrini, arXiv:2510.08302), checked only by the reviewers
of this page.

To run the programs (Python 3, no packages needed):

```bash
cd conjectures/heffter_arrays/scripts
python3 check.py                  # about a minute and a half
python3 construct.py 7 5 5        # one set, here IHS(7,5;5), printed and verified
python3 reduction.py              # the case analysis of PROOF.md section 10, M, N <= 150
```

## Is it new?

**Partly anticipated.** The theorem as a whole was found nowhere, but two special cases of
width three were posted first by others, and one more case is classical.

The search (12 December 2026) covered arXiv (about forty queries, with the sources of six
papers read in full); zbMATH Open, with the works citing the main papers and every 2025–26
title in the relevant subject classes; OpenAlex, Semantic Scholar and Crossref, with the works
citing the four main papers; GitHub code, issues and repositories; the public collections of
machine-found proofs and the registries listed in [docs/prior-art.md](../../docs/prior-art.md);
MathOverflow and Mathematics Stack Exchange; and a general web search.

**Found first by others.**

- *Width three with three or four arrays.* Yong Zhang and Guangzhou Chen, "Existence of
  integer Heffter array sets IHS(m,3;3) and IHS(m,3;4)", a manuscript in the public GitHub
  repository `matheorist/heffter-width3-c34` (October 2026; not found on arXiv or in the
  citation indexes). It proves that for odd m ≥ 3 with gcd(m, 3) = 1, an IHS(m, 3; 3) exists
  exactly when m ≡ 3 (mod 4), and that an IHS(m, 3; 4) exists for every odd m ≥ 5 with
  gcd(m, 3) = 1. These are the cases c = 3 and c = 4 of Problem 1, so the corresponding cases
  of the theorem here are not new. Their method (Kotzig arrays with periodic corrections and
  finite certificates) is different. Their repository's README says that it leaves out
  unfinished experiments for c = 5, c = 7 and width five. We did not check their proofs.
- *One array.* An IHS(m, k; 1) is a tight integer Heffter array; these exist exactly when
  mk ≡ 0, 3 (mod 4) (D. S. Archdeacon, T. Boothby and J. H. Dinitz, J. Combin. Des. 25, 2017).
- *A building block.* The two-row block inside one of the patterns is Lemma 4.3 of Morini and
  Pellegrini (2025), up to the order of the columns; `PROOF.md` says so.

**New, as far as searched.** Width three for every c other than 1, 3 and 4 (and for c = 3, 4
when 3 divides m); and all of width five. No earlier construction of these was found, and no
earlier proof of the integer clause of Archdeacon's conjecture as a whole. Every source we read
up to 12 December 2026 still lists the two problems as open.

**What could not be read.** The journal version of Pellegrini and Traetta's paper (the arXiv
version was read) and zbMATH's reviews of it; Google Scholar. The manuscript of Zhang and Chen
may have been submitted to a journal, or may have a newer version, in places these searches do
not reach.

## Files

| File | What it is |
|---|---|
| [`PROOF.md`](PROOF.md) | The written proof, complete, with the data in its appendices and the literature used in its section 9 |
| [`scripts/data.json`](scripts/data.json) | The sixteen base records and seven patterns, found by GPT-6.3 Astra, with every entry written as an affine expression |
| [`scripts/check.py`](scripts/check.py) | Checks the printed tables against the data, the lemmas of `PROOF.md`, and the sets built over a range of sizes |
| [`scripts/construct.py`](scripts/construct.py) | Builds and verifies an IHS(m, k; c) as `PROOF.md` describes it |
| [`scripts/reduction.py`](scripts/reduction.py) | Checks the case analysis of `PROOF.md`, section 10, and builds the integer Heffter arrays it obtains from the theorem |
| [`scripts/output/`](scripts/output/) | The saved output of the runs quoted above |
| [`scripts/README.md`](scripts/README.md) | What each program does and how to run it |
| `result.json` | The data behind this result's row on the front page |

There is no `Statement.lean` and no `Proof.lean`: nothing here is checked in Lean yet.
