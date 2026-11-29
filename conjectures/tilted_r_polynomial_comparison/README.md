# Tilted R-polynomials in type A: the two definitions agree, and the path formula holds

**Proved, on paper.** A full resolution of two conjectures as stated in their sources.
**No proof assistant has checked this proof.** It is a written proof that was reviewed
twice, independently, and tested by computer on small cases, and it rests on theorems
of the two source preprints, which are not refereed.

| | |
|---|---|
| Kind | Full resolution (two conjectures) |
| Outcome | Proved, given theorems that the two source preprints state with proofs |
| Sources | [J. Gao, S. Gao, Y. Gao, "Tilted Richardson Varieties", arXiv:2602.05326v2 (February 2026), Conjecture 6.23](https://arxiv.org/abs/2602.05326); [X. He, Q. Yu, "Affine realization of tilted Richardson varieties", arXiv:2610.14991v1 (10 October 2026), Conjecture 4.15](https://arxiv.org/abs/2610.14991) |
| Machine check | **None.** This is the one result in this repository without a Lean proof. See [how it was checked](#how-it-was-checked) |
| Review | Read line by line on 2026-11-29 by two sessions that did not write the proof, working separately; neither found a hole |
| New? | Fairly sure. See [is it new?](#is-it-new) |

## In plain words

For two permutations u ≤ v, the classical Kazhdan–Lusztig R-polynomial counts the points
of an open Richardson variety over a finite field. Dyer showed that it can also be computed
by counting paths in a graph: the paths from u to v whose labels increase.

Gao, Gao and Gao study *tilted* Richardson varieties, which exist for every pair of
permutations u, v, not only for u ≤ v. Counting their points gives a *tilted
R-polynomial*. They conjectured that Dyer's path formula still holds for it
(Conjecture 6.23).

He and Yu later defined a tilted R-polynomial in another way, through an affine Weyl
group, and conjectured that in type A it is the same polynomial as the one of Gao, Gao
and Gao (Conjecture 4.15).

Both conjectures are proved here. The proof is short once the theorems of the two
papers are granted: it shows that the path sum obeys the same four rules that pin
down the polynomial of Gao, Gao and Gao.

This is not a deep result. Both papers had done the heavy part, and the proof joins
them by adapting Dyer's classical argument.

## The statements as printed

J. Gao, S. Gao, Y. Gao, "Tilted Richardson Varieties", arXiv:2602.05326v2, Conjecture
6.23:

> **Conjecture.** For a tilted Bruhat interval $[u, v]$, define the *tilted Bruhat
> interval graph* as the directed graph with vertex set $[u, v]$ and an edge
> $w \xrightarrow{e_i - e_j} wt_{ij}$ whenever $w \prec wt_{ij}$ in the poset $[u, v]$.
> [...] For any reflection ordering $\gamma$ of the set of positive roots $\Phi^+$, we
> have
> $$R^{\mathrm{tilt}}_{u,v}(q)=q^{\frac{\ell(u,v)}{2}}\sum_{P:u\to v}\left(q^{\frac{1}{2}}-q^{-\frac{1}{2}}\right)^{\ell(P)},$$
> where the sum is over all directed paths $P$ from $u$ to $v$ in the tilted Bruhat
> interval graph whose sequence of edge labels is strictly increasing with respect to
> $\gamma$ and $\ell(P)$ denotes the number of edges in the path $P$.

X. He, Q. Yu, "Affine realization of tilted Richardson varieties", arXiv:2610.14991v1,
Conjecture 4.15:

> **Conjecture.** In type $A$, the tilted $R$-polynomial
> $R_{u,v}^{\mathrm{tilt}}(\mathbf q)$ coincides with the polynomial
> $R_{u,v}^{\mathrm{tilt,GGG}}(\mathbf q)$ of Gao--Gao--Gao [GGG26].

The "[...]" stands for one sentence that recalls an earlier corollary of the paper.
The numbers 6.23 and 4.15 were counted from the TeX sources of these versions. Both
papers were still at these versions on 2026-11-29.

## What is proved here

The full proof is in [PROOF.md](PROOF.md). It proves two theorems.

- **Theorem A** is Conjecture 6.23 of Gao, Gao and Gao, as printed, for all
  permutations u, v and every reflection ordering.
- **Theorem B** is Conjecture 4.15 of He and Yu, as printed, for all permutations u, v.

**What it rests on.** The proof adds no assumption of its own, but it uses statements
from the literature without proving them again. Seven of the ten come from the two
source preprints.

| | Statement used | Refereed? | Tested here by computer | Its proof read here? |
|---|---|---|---|---|
| C1 | Postnikov 2005, Lemma 1 | yes | n ≤ 5 | no; the last of its three clauses is elementary and is shown in the text |
| C2 to C6 | Gao, Gao and Gao: Theorems 3.3, 3.12, 3.13, 3.18, 3.23, Lemmas 3.9, 3.31, Corollaries 3.11, 3.14, 3.19 | **no** | n ≤ 5 | yes, in the second review; Theorem 3.3 only in outline |
| C7 | Gao, Gao and Gao: Propositions 6.18 and 6.19 | **no** | by counting points, n ≤ 5 | yes, in the second review, but not the classical facts it starts from |
| C8 | Björner 1984 | yes | n ≤ 4 | no |
| C9 | Brenti, Fomin and Postnikov 1999, Theorem 3.1 with Proposition 2.5 (Theorem 3.3 and Proposition 2.4 in the arXiv version) | yes | n ≤ 4 | no |
| C10 | He and Yu: Theorem 4.8, for the one reflection order of its proof (Theorem B only) | **no** | from their definition, n ≤ 6 | its steps, in the second review; not the proposition of theirs and the formula of Dyer that it uses |

A mistake in one of these statements would be a mistake in this result. The first
review did not read their proofs. The second review read the ones marked above and
raised no objection. That is two readings by AI sessions, not a referee's report.

C7 carries the most weight: it is the one statement that connects the variety to the
rules the proof works with, and its proof in the source is one line resting on an
earlier decomposition. The second review rebuilt the argument behind it from earlier
statements of the same paper, by counting the points in the fibres of the map that
forgets one space of a flag, and found it sound. It did not check the classical facts
that those earlier statements start from (Proposition 4.6 and Theorem 4.7 of the
paper).

**What is not proved.** The combinatorial invariance conjecture for tilted intervals
(Conjecture 6.22 of Gao, Gao and Gao), He and Yu's comparison of the varieties
themselves, the other conjectures of the two papers, and anything outside type A.

## Idea of the proof

1. Paths are taken in a graph on all permutations, where each edge has a weight. A path
   from u to v has at least a certain least weight, and the paths of least weight are
   exactly the paths of the conjecture (Lemma 2).
2. The sum over increasing paths of least weight does not depend on the reflection
   ordering (Lemma 3). This is derived from a published theorem of Brenti, Fomin and
   Postnikov. For paths of every weight it would be false.
3. Dyer's trick, with weights: compare an ordering that has a simple root last with a
   second ordering that has the same root first. This gives a recurrence for the path
   sum when u and v are both multiplied by a simple reflection (Proposition 8, three
   cases).
4. That recurrence is the one Gao, Gao and Gao prove for their polynomial. Their four
   rules have only one solution, so the path sum is their polynomial. This is
   Theorem A.
5. He and Yu prove a path formula for their own polynomial, for one reflection
   ordering. By step 2 it is the same sum. This is Theorem B.

## How it was checked

**There is no machine check.** Mathlib has no quantum Bruhat graph, no reflection
orderings, no Kazhdan–Lusztig R-polynomials, no affine Weyl groups and no flag
varieties over finite fields. Even the statement of Theorem A would need parts of a
90-page preprint formalised first.

What stands in for a machine check is weaker, and is this:

1. **Two reviews.** Two sessions that wrote none of the proof, working one after the
   other, each compared both theorems with the TeX of the two papers, read every lemma
   and every case trying to break it, and found no hole. The second wrote its report
   before it opened the first one's; it knew only that the first had found no hole.
   The first asked for four small clarifications, which are in the text. The second
   read the proofs in the source behind the statements taken from Gao, Gao and Gao,
   and found that two numbers under which the proof cited that paper were wrong
   (Definition 2.20 for 2.16, Lemma 2.16 for 2.12). Both are corrected. No statement
   and no step of the proof changed.
2. **Programs written three times.** One set was written with the proof
   ([scripts/](scripts/)). A second set was written during the first review, from the
   definitions in the papers, before the first set was opened
   ([scripts/independent/](scripts/independent/)). A third set was written during the
   second review and shares no code with the other two
   ([scripts/second_review/](scripts/second_review/)). None finds a failure.
3. **Two tests that start from the definitions**, so they do not depend on the cited
   theorems:
   - *Counting points.* Every flag over a finite field is listed and the points of the
     tilted Richardson variety are counted from its defining rank conditions, then
     compared with the path formula: n = 2, 3, 4 over fields with 2, 3, 5 and 7
     elements (2 and 3 for n = 2), every case; n = 5 over the field with 2 elements,
     with two choices of the auxiliary sequence for each pair. No difference. The
     third set of programs counts again in its own way: n = 3 and 4 over the same
     four fields and n = 5 over the field with 2 elements, for several reflection
     orderings. No difference.
   - *The affine side.* He and Yu's polynomial is computed from their definition, as a
     Kazhdan–Lusztig R-polynomial of an affine Weyl group, and compared with the path
     formula: every pair for n ≤ 4, 1,500 random pairs for n = 5, 150 for n = 6. No
     difference. The third set does the same with its own code: the one example He
     and Yu computed themselves, every pair for n = 3 and 4, and 400 random pairs for
     n = 5. No difference.
4. **The statement itself** (the path sum against the four rules): every pair of
   permutations for n ≤ 6 (518,400 pairs at n = 6) and 60,480 pairs at n = 7. No
   difference.
5. **Every step of the proof**, lemma by lemma and case by case, for n = 3 and 4 in
   full and for samples at n = 5. No failure.
6. **The tests can fail.** Four deliberate errors (a wrong kind of ordering, paths of
   every weight, inverse permutations on one side, two cases of a rule exchanged) are
   all caught.

Computations are evidence, not proof. A written proof can read well and still have a
hole in it, and nobody outside this project has read this one.

## Is it new?

**Fairly sure, not more.** No proof or disproof of either conjecture was found, in
whole or in part.

Searched on 2026-11-29, five times: three times by separate sessions (about 19:35 to
20:00, 20:03 to 20:09 and 20:35 to 20:47 UTC), and twice more with one fixed list of
queries before this page was published (21:17 to 21:22 and 22:14 to 22:20 UTC). The
second review did not search. Where: arXiv (the phrases "tilted Richardson", "tilted
Bruhat", "tilted R-polynomial", "tilted Kazhdan", "quantum Bruhat graph", "double
Bruhat graph", and the newest papers of the five authors); who cites the two papers
(only He and Yu cite Gao, Gao and Gao; nobody cites He and Yu); GitHub code, issues
and pull requests, with both arXiv numbers; public collections of
machine-found proofs (`lefttosolve2/open-math-agents`, `openai/math`,
`vincentkoc/solved-conjectures`, `s66lem/conjectures`); the registries and preprint
servers that groups working with AI use (aiXiv, Hexagon, Zenodo, `isitsolved.com`,
Palomar, the Luminary archive); MathOverflow; and the web. What "new" means here:
[docs/prior-art.md](../../docs/prior-art.md).

Reasons for doubt:

- The method is a standard one. The authors, or any specialist, could have a proof
  written and not yet posted.
- Several groups now work through the conjectures of recent papers with AI and post
  what they find within days. The newer of the two conjectures was seven weeks old.

Not searched: MathSciNet, zbMATH and Google Scholar.

## Files

- [PROOF.md](PROOF.md): the proof, with the list of what it uses from the literature.
- [scripts/](scripts/): the first set of programs; their outputs are in
  [scripts/README.md](scripts/README.md).
- [scripts/independent/](scripts/independent/): the second set, written separately;
  their outputs are in [logs/independent/](logs/independent/).
- [scripts/second_review/](scripts/second_review/): the third set, written during the
  second review; their outputs are in [logs/second_review/](logs/second_review/).
- `result.json`: the entry for the front page.

There is no `Statement.lean` and no `Proof.lean` in this folder.
