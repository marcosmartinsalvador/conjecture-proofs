# Pósa's conjecture on the square of a Hamiltonian cycle (1962), for every n

**Theorem.** Let G be a graph on n ≥ 3 vertices in which every vertex has at least 2n/3 neighbours. Then G contains the square of a Hamiltonian cycle: all vertices can be put in a round order in which any two vertices one or two places apart are joined.

**The whole proof is checked in Lean**, a finite check for small n included. Pósa asked this in 1962. It is Dirac's theorem one step up. Komlós, Sárközy and Szemerédi proved it for all large n in 1996, and Châu, DeBiasio and Kierstead for n ≥ 2·10⁸ in 2011; for smaller n it was open. The proof here is elementary: one argument for n ≥ 33, and a finite check below that. It does not use theirs. Seymour's version for higher powers stays open for small n. The proof and the Lean version were made with Claude.

**Read:** [idea of the proof](#idea-of-the-proof) · [written proof](PROOF.md) · [Lean statement](Statement.lean) · [Lean proof](Proof.lean)

**Archived copy.** Zenodo, version 1 of 25 December 2026: [doi:10.5281/zenodo.25627983](https://doi.org/10.5281/zenodo.25627983). This page is the current version.

**How to cite.** Marcos Martín Salvador, "Pósa's conjecture on the square of a Hamiltonian cycle, for every n", conjecture-proofs, 25 December 2026, [doi:10.5281/zenodo.25627983](https://doi.org/10.5281/zenodo.25627983).

| | |
|---|---|
| Kind | Full resolution (a proof) |
| Outcome | Proved for every n ≥ 3 |
| Source | L. Pósa, 1962; printed in P. Erdős, "Problem 9", in *Theory of Graphs and its Applications* (Smolenice 1963), 1964, p. 159. Quoted here from [P. Châu, L. DeBiasio and H. A. Kierstead, "Pósa's conjecture for graphs of order at least 2 × 10⁸", arXiv:1104.4367](https://arxiv.org/abs/1104.4367), Conjecture 1 |
| Machine check | **The whole proof.** Lean 4.36.0 with Mathlib v4.36.0 accepts `result : Claim`, where `Claim` ([`Statement.lean`](Statement.lean)) is the theorem above; about 15,800 lines of proof and 141,000 lines (62 MB) of certificates, in 229 files. See [machine check](#machine-check) |
| Review | The Lean statement was compared with the source by a separate session that did not write it (25 December 2026). It says what the source says |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## Overview

When can the vertices of a graph be put in a round order in which neighbours in the order are joined? Dirac showed in 1952 that it is enough that every vertex is joined to at least half of all vertices. In 1962 Pósa asked for more: a round order in which each vertex is joined to the next one and also to the one after that. Such an order is called the square of a Hamiltonian cycle. It contains a triangle at every place, and a graph with no triangles can have half of all vertices as neighbours of each vertex, so one half is not enough. Pósa conjectured that two thirds is.

Two thirds cannot be lowered. For n = 3k take three groups of k − 1, k and k + 1 vertices, and join every vertex to the two other groups. Each vertex then has at least 2k − 1 neighbours, one less than two thirds of n. In the square of a Hamiltonian cycle any three vertices in a row are joined to each other, so they come from three different groups. Then the groups would have equal size, and they do not.

The conjecture was one of the first successes of the Blow-up Lemma: with it and Szemerédi's Regularity Lemma, Komlós, Sárközy and Szemerédi proved it in 1996 for all n from some extremely large number on. Levitt, Sárközy and Szemerédi (2010) and Châu, DeBiasio and Kierstead (2011) found proofs without the Regularity Lemma, the latter for n ≥ 200,000,000. Below that it stayed open.

**This page proves it for every n.**

## The statement as printed

Châu, DeBiasio and Kierstead (arXiv:1104.4367, page 1) state it like this, for a graph G:

> **Conjecture 1.** Every graph G with δ(G) ≥ ⅔|G| contains a hamiltonian square cycle.

Here δ(G) is the least degree and |G| the number of vertices. A square cycle is a cycle in G such that any two vertices at distance two on it are joined too.

## What is proved

`Claim` in [`Statement.lean`](Statement.lean), which imports only Mathlib, says: for every finite type V with at least 3 elements and every simple graph G on V, if 2·|V| ≤ 3·deg(v) for every v, then there is a bijection f from {0, …, |V| − 1} to V such that f(i) and f(j) are joined whenever i ≠ j and the cyclic distance of i and j is at most 2.

- The cyclic distance is the smaller of |i − j| and |V| − |i − j|.
- The case |V| ≤ 2, where there is no cycle, is left out, as usual.
- The definitions and the statement are those proposed for [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/pull/11329) on 22 December 2026 (Apache License 2.0), where it is marked as an open problem and has no proof.

[`Checks.lean`](Checks.lean) proves small facts that would fail if the definitions were wrong: some cyclic distances; on five vertices only the complete graph contains the square of a Hamiltonian cycle; every complete graph contains every power; and on six vertices, two groups of three with every vertex joined to the whole other group do not contain the square.

## Idea of the proof

Take a smallest counterexample G and a longest square cycle C in it, with c vertices. The basic tool: if a stretch of C can be exchanged for a square path that begins and ends with the same two vertices and has more vertices, C was not longest.

**A long square cycle is enough.** If c > 2n/3 then C can be made longer until it has all vertices. This is a theorem of Fan and Kierstead (1996). The proof here is a new one, because we could not read theirs and it had to go into Lean. With it, only n = 3k matters, and c ≤ 2k.

**What if c ≤ 2k?** Let H be the set of the at least k vertices outside C. The degree condition makes H dense, and by induction H is full of long square paths. If such a path can be entered from C at one place and left to C at another, C becomes longer. So the ways in and out must avoid each other for *all* long square paths in H at once. Three things follow.

1. *An exact bound.* For two edges xy and x'y' of H with no common vertex, if each of the pairs sees at least c + 2 places of C (counted together), then each sees exactly c + 2, and both edges are tied to one and the same place of C.
2. *Pairs.* Say that x has a pair at t if it is joined to the vertices at places t and t + 1 of C. By the degree condition each x has several pairs, more if it misses many vertices of H. Two different vertices of H with pairs far apart give a longer cycle, unless their partners all fall together in one vertex.
3. *So nearly nobody has pairs.* All pairs belong to at most three vertices, or are at two neighbouring places. But then nearly all of H sees C in the same pattern, every second place, and once more a long path through H can be exchanged for a short stretch of C.

The numbers work for n ≥ 33, and for n = 30 if c ≥ 17.

**Small n.** For n ≤ 27, and for n = 30 with c ≤ 16, there is a finite search. Take a counterexample with as many edges as possible. With one more edge it has the square of a Hamiltonian cycle. So the vertices are in a round order in which only one pair is missing, and it is enough to look at the pairs that touch five or six places next to it. Two kinds of conditions, on which pairs can be joined (no long square cycle) and on how many are missing (the degrees), contradict each other. The search is a tree of cases, with a linear combination of the conditions as the certificate at each of its 59,115 leaves. Lean checks each certificate.

The full argument is in [`PROOF.md`](PROOF.md), a guide to the Lean files section by section.

## Machine check

**The whole proof is checked in Lean, with no hypotheses.** The checker ([`tools/check_lean.sh`](../../tools/check_lean.sh)) was run on 25 December 2026, in the repository where the work was done, on the Lean files that are copied here unchanged, and printed (the list of files is shortened here):

```
ACCEPTED  slug=posa_square_cycle  result : Claim  (Claim as defined in conjectures/posa_square_cycle/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: ef442ca4dafe311b   proof sha256: 50e1fc0baecf06e7   files:Statement ... Proof (228 files)
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: 9885a208779c78e5 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

The run took 1 hour 35 minutes on a computer with 4 processors and 16 GB of memory, four files at a time. It used a newer version of the checker than the one in this repository; the new one makes the same tests, but on several files at once. With the one here, which takes one file after the other, expect several hours. (`REVIEW.md` in the last line is the review file of the repository where the work was done.) This is longer than the time limit of the automatic check on GitHub, so there the proof is only compiled, and the [second checker](../../docs/verification.md#a-second-checker-not-leans-own) has not been run on it.

The output says that Lean's kernel accepts `result : Claim` with the three standard axioms only. The certificates are checked by the kernel too; `native_decide`, which would trust compiled code, is not used and the checker refuses it. Whether `Claim` says what Pósa's conjecture says is a judgement, made by reading [`Statement.lean`](Statement.lean) next to the source.

| Files | What they prove | `PROOF.md` |
|---|---|---|
| [`Long.lean`](Long.lean), with `Chord`, `Fk`, `Bound`, `Link`, `Levels`, `Interval`, `Exact`, `Full`, `Tri`, `Heavy`, `Weave` and others | a square cycle on more than 2n/3 vertices is enough | section 2 |
| [`Bridge.lean`](Bridge.lean), [`Bridge2.lean`](Bridge2.lean), [`Gap.lean`](Gap.lean) | the setting for c ≤ 2k, and the facts (NB) and (HJ) | section 3 |
| [`Ring.lean`](Ring.lean), [`Thru.lean`](Thru.lean), [`F1.lean`](F1.lean) with `F1a` to `F1x`, [`Lk.lean`](Lk.lean) with `LkA` to `LkU` | long paths in H, and the facts (F1) and (LK) | section 3 |
| [`Three.lean`](Three.lean), [`Top3.lean`](Top3.lean), [`Hub.lean`](Hub.lean), [`Ex.lean`](Ex.lean), [`Far.lean`](Far.lean), [`Window.lean`](Window.lean), [`Tops.lean`](Tops.lean) | who can have pairs, and where | sections 4 to 7 |
| [`One.lean`](One.lean), [`Case2.lean`](Case2.lean), [`Case3.lean`](Case3.lean), [`Four.lean`](Four.lean), [`Quiet.lean`](Quiet.lean) | the cases of c = 2k, 2k − 1, 2k − 2 and less | sections 5 and 8 to 11 |
| [`Reduce.lean`](Reduce.lean), [`Check.lean`](Check.lean), [`Walk.lean`](Walk.lean), [`Case.lean`](Case.lean), [`Sizes.lean`](Sizes.lean), [`Thresh.lean`](Thresh.lean), [`Thirty.lean`](Thirty.lean) | the finite check and why it is sound | section 12 |
| `S06a.lean` to `S30b_top.lean` | the certificates for n = 6, 9, …, 30 | section 12 |
| [`Whole.lean`](Whole.lean), [`Proof.lean`](Proof.lean) | `theorem result : Claim` | section 1 |
| [`Checks.lean`](Checks.lean) | small tests of the definitions; not used in the proof | |

## Is it new?

**Fairly sure.** Nobody was found with a proof for every n, or with a bound below 2·10⁸.

**What was searched**, on 24 December 2026 and again on 25 December 2026, just before this page was published:

- arXiv, zbMATH Open, OpenAlex, Crossref, DataCite and Zenodo, by topic and by author, and the works that cite the papers of Komlós, Sárközy and Szemerédi;
- GitHub (code, commits, issues, pull requests and repositories), and the public collections and registries of machine-found proofs listed in [the prior-art note](../../docs/prior-art.md);
- general web searches.

**Who calls it open.** A. Bandyopadhyay, A. Lo and R. Mycroft ([arXiv:2603.28202](https://arxiv.org/abs/2603.28202), March 2026, page 1): "For small values of n the conjecture remains open to this day."

**Earlier work of others, credited here.**

| Statement | Who | When |
|---|---|---|
| Enough that each vertex has (2/3 + ε)n + m neighbours, m depending on ε | Fan and Kierstead, J. Combin. Theory Ser. B 63, 55–64 | 1995 |
| The square of a Hamiltonian *path*, every n, already from least degree (2n − 1)/3 | Fan and Kierstead, J. Combin. Theory Ser. B 67, 167–182 | 1996 |
| Every n: a square cycle on more than 2n/3 vertices is enough | Fan and Kierstead, J. Graph Theory 23, 241–256 | 1996 |
| All large n | Komlós, Sárközy and Szemerédi, Random Structures Algorithms 9, 193–211 | 1996 |
| A case for every n, on graphs with maximal 4-cliques | Kierstead and Quintana, [Discrete Math. 178, 81–92](https://doi.org/10.1016/s0012-365x(97)81819-5) | 1998 |
| All large n, without the Regularity Lemma | Levitt, Sárközy and Szemerédi, Discrete Math. 310, 630–641 | 2010 |
| n ≥ 2·10⁸; and every n, if some set of nearly n/3 vertices has nearly no edges inside | Châu, DeBiasio and Kierstead, [arXiv:1104.4367](https://arxiv.org/abs/1104.4367) | 2011 |

The proof here uses none of these as a given. The step "more than 2n/3 vertices is enough" is Fan and Kierstead's theorem, with a proof of our own.

**Not searched, or not readable:** the three papers of Fan and Kierstead and the one of Kierstead and Quintana, known here through later papers; Erdős's text of 1964; MathSciNet. The paper of Z. Wang, S. Wei and J. Yan on squares in digraphs ([Discrete Applied Mathematics, 2027](https://doi.org/10.1016/j.dam.2026.10.037)) was seen only in its abstract, which asks for a larger degree and large n. If you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Statement.lean`](Statement.lean): the statement. [`Proof.lean`](Proof.lean) and the other `.lean` files: the proof.
- [`PROOF.md`](PROOF.md): the proof for a reader.
- [`programs/test_statement.py`](programs/test_statement.py): tests the theorem without the proof, on all graphs with up to 11 vertices and on random ones with up to 24 ([output](programs/test_statement_output.txt)).
- [`programs/README.md`](programs/README.md): the programs that found the certificates.
- [`result.json`](result.json): the data for the front page.
