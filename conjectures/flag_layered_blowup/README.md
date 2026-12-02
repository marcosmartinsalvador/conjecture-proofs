# Flag layered families of triples can have almost 2m layers

**Partial result, and a follow-up to someone else's disproof.** The conjecture below is false. That was shown by another group, not here. This page proves how far it fails.

| | |
|---|---|
| Kind | Partial result |
| Outcome | Lower bound proved: more than (2 − 1/k)·m layers, for every k. The disproof of the conjecture and the upper bound are other people's |
| Source | [B. Benedetti, G. Menara, "Diameter bounds for complexes that are close to flag or close to normal", arXiv:2611.08071v1 (5 November 2026), Conjecture 7.1](https://arxiv.org/abs/2611.08071) |
| The disproof (not from here) | First in a note by IRSI (Institute for Recursive Self Improvement), ["A finite counterexample for flag layered families"](https://irsi.ai/notes/flag-layered-family/), dated 8 November 2026: one family of triples with 29 layers on 30 points, proof written, not machine-checked. Then with a Lean proof by GitHub user `rterzini`, [pull request 112799](https://github.com/lefttosolve2/open-math-agents/pull/112799) of `lefttosolve2/open-math-agents` (Left to Solve), 29 November 2026, 19:08 UTC: a family of the same size |
| The upper bound (not from here) | Salem Levinstein, [`s66lem/conjectures`](https://github.com/s66lem/conjectures/tree/HEAD/results/benedetti-menara-flag-layered), 25 November 2026, [Zenodo record 24536099](https://doi.org/10.5281/zenodo.24536099): at most 2m − 5 layers for triples |
| Machine check | Lean 4.36.0 with Mathlib v4.36.0; accepted on 2026-11-29. It covers the statement for triples below. The more general statements are proved on paper only ([`PROOF.md`](PROOF.md)) |
| New? | The lower bounds: fairly sure. The disproof and the upper bound are other people's. See [is it new?](#is-it-new) |

## In plain words

A layered family is a collection of r-element sets, sorted into layers numbered 0, 1, 2, …, in such a way that the layers in which any given group of points occurs together are consecutive. Families like this are a standard tool for bounding the diameter of simplicial complexes (the Hirsch problem), and the quantity that matters is how many layers a family on m points can have. "Flag" is an extra condition, satisfied by the facets of flag complexes. Benedetti and Menara conjectured that a flag layered family of r-sets on m points has at most m − r + 1 layers.

**What other people had already shown.**

- The conjecture is false. A note by IRSI, dated 8 November 2026, gave one flag family of triples with 29 layers on 30 points, where the conjecture allows 28. `rterzini` published a Lean proof of a counterexample of that size on 29 November.
- There is an upper bound of about 2m for triples: at most 2m − 5 layers (Levinstein).

**What is proved here, and checked in Lean.** For triples the truth is at the upper end. For every k there is a flag layered family of triples on m points with more than (2 − 1/k)·m layers. So the conjectured bound m − 2 fails by a factor that comes as close to 2 as one likes, and by the upper bound the factor 2 cannot be improved.

**What is proved here on paper only.** These statements are in [`PROOF.md`](PROOF.md). They were read line by line by a second AI session that did not write them, and tested by programs on many cases. No proof assistant and no mathematician has checked them.

1. A general construction: any layered family of q-sets, flag or not, turns into flag families of (q+1)-sets with about as many layers per point.
2. For triples, at least 2m − O(m^{3/4}) layers for every m. With the upper bound, the largest possible number of layers for triples is 2m up to lower-order terms.
3. The same lower bound for every fixed r ≥ 3. So the conjecture fails for every r ≥ 3.
4. No bound of the form "a constant times m" holds with a constant that does not depend on r. This last step rests on a theorem of 2010 (Eisenbrand, Hähnle, Razborov, Rothvoß) that was read only as a survey quotes it.

**What is not proved.** The exact maximum. For triples it lies between 2m − O(m^{3/4}) and 2m − 5; for larger r the known lower and upper bounds are far apart. And nothing is said under a stronger reading of the word "flag" ([below](#what-is-proved-here)).

## The statement as printed

B. Benedetti and G. Menara, "Diameter bounds for complexes that are close to flag or close to normal", arXiv:2611.08071v1 (5 November 2026), Section 7.

> **Conjecture 7.1.** Let $\mathcal F$ be a flag $1$-layered family of $r$-subsets of an
> $m$-set. Then $\mathcal F$ has at most $m-r+1$ layers.

The definitions, in other words than the paper's. A 1-layered family of r-sets is a set of r-element subsets of a finite set (its members), split into nonempty layers numbered consecutively, such that for every nonempty set S the layers that have a member containing S are consecutive. Two points are adjacent if some member contains both. The family is flag if no member can be enlarged by one point to a set of pairwise adjacent points.

## What is proved here

`Statement.lean` defines, for a family given as `L : Fin N → Set (Finset V)` (`L t` is the set of members of layer `t`):

- `IsOneLayered r L`: every layer is nonempty; every member has `r` elements; no set is a member of two layers; and for every nonempty `S` and layers `a ≤ b ≤ c`, if layers `a` and `c` each have a member containing `S`, then so does layer `b`.
- `Adjacent L u v`: `u ≠ v` and some member contains both.
- `IsFlag L`: no member `F` has a vertex `w ∉ F` that is adjacent to every vertex of `F`.

`Claim` says: for every `k ≥ 1` there are `m`, `N` and `L : Fin N → Set (Finset (Fin m))` with `IsOneLayered 3 L`, `IsFlag L` and `2 * k * m < k * N + m`.

How this compares with the paper:

- `Claim` is **not** the conjecture, and it is more than its negation. For triples the conjecture says N ≤ m − 2. Dividing the inequality of `Claim` by k gives N > (2 − 1/k)·m. Already k = 1 contradicts the conjecture, and larger k says that the ratio of layers to points comes arbitrarily close to 2.
- `N` in Lean is the number of layers. The paper numbers the layers from 0 to N, so its N is one less. The conjecture bounds the number of layers, which is what `Claim` uses.
- "The layers containing S are consecutive" is written as "no gaps": if two layers have a member containing S, so does every layer between them. S runs over all nonempty sets, as in the paper.
- A member is itself a set of pairwise adjacent points, so "F lies in a set of r + 1 pairwise adjacent points" is the same as "some w outside F is adjacent to all of F". This is how the paper words it, and it is the reading that the published disproof uses.
- The ground set is `Fin m`, a set of m points. Points that no member uses are allowed, as in the paper; they only make m larger, which makes the inequality harder.
- The empty family does not satisfy `Claim`: with N = 0 the inequality reads 2km < m, which is false. No subtraction of natural numbers occurs anywhere.

**A limit: the reading of "flag".** A stronger condition would be that there is no set of r + 1 pairwise adjacent points at all. The paper does not say that, and for these families it is a different condition: the published counterexample and the families built here contain four pairwise adjacent points with no member inside them. Levinstein's note words "flag" in this stronger way. Nothing on this page says whether the conjecture holds under the stronger condition.

`Proof.lean` (about 630 lines) builds the families explicitly. `blow_good` is the construction below for a graph whose layers are indexed by all integers, `graph` is the base graph, `pullback` cuts out finitely many layers and moves them to `Fin m`, and `family` gives, for B ≥ 2 and s ≥ 1, a family with s·2BK layers on (BK + 2B + K)(s + 2B − 1) points. `result` takes B = K = 10k and s = 100k².

## Idea of the proof

**The blow-up.** Start from a graph whose edges are sorted into layers so that the layers at each vertex are consecutive. It may have triangles, so it need not be flag. Replace every vertex v by s copies (v, 0), …, (v, s − 1), and add one new point x_e for every edge e. For every edge e = uv in layer λ and every pair of copies, take the triple {(u, i), (v, j), x_e} and put it in layer s·λ + i + j.

- It is flag. The point x_e is adjacent only to copies of the two ends of e, and two copies of the same vertex are never adjacent. A point outside a triple that is adjacent to all three of its points would have to be another copy of u or of v, and then it is not adjacent to the copy that is in the triple.
- It is layered. The triples through a given copy (v, j) that come from an edge in layer λ fill the layers s·λ + j, …, s·λ + j + s − 1. As λ runs through the consecutive layers at v, these runs follow one another without a gap. (`PROOF.md` treats every set S, not only single points.)
- If the graph has n vertices, f edges and t layers, the new family has ns + f points and s(t + 1) − 1 layers.

The published counterexample is exactly this construction applied to the complete graph on four vertices with four layers and s = 6: 4·6 + 6 = 30 points and 6·5 − 1 = 29 layers.

**The base graph.** There are graphs with about twice as many layers as vertices and not too many edges: for integers B ≥ 2 and T ≥ 1, a graph with T layers, n ≤ T/2 + T/(2B) + 2B vertices and at most (2B − 1)·n edges. Bounds of this kind are attributed to the polymath 3 project in F. Santos's survey (arXiv:1307.5900, Section 3); an explicit graph is given in `PROOF.md` and in `Proof.lean`.

**Together.** The blow-up of that graph has s(T + 1) − 1 layers on at most (T/2 + T/(2B) + 2B)(s + 2B − 1) points. When B is large and both T and s are much larger than B, the ratio is close to 2.

The statements for every m, for every r ≥ 3 and for growing r are in [`PROOF.md`](PROOF.md), on paper only.

## Machine check

The checker in [`tools/check_lean.sh`](../../tools/check_lean.sh) printed:

```
ACCEPTED  slug=flag_layered_blowup  result : Claim  (Claim as defined in conjectures/flag_layered_blowup/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: e0ddbe6975232ec0   proof sha256: 4ade2d1290cb6822   files:Statement Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe   checker: b28f6f42387a1525 (same as main)
          not checked here: that Claim says what the paper says. That is REVIEW.md.
```

This says that Lean's kernel accepts `result : Claim`, that the proof rests on no axioms beyond the three standard ones, and which versions were used. It does not say that `Claim` is a faithful reading of the source; that was compared by hand in a separate review, and the reading choices are listed above. It says nothing about the statements that are proved on paper only. See [how results are checked](../../docs/verification.md).

## Is it new?

**The lower bounds: fairly sure. The disproof and the upper bound are not from here.**

| Statement | Who | When |
|---|---|---|
| The case r = 2 of the conjecture is true (the paper calls it open) | Hudák, Kardoš, Madaras, Vrbjarová, "On improper interval edge colourings", Czechoslovak Math. J. 66 (2016), 1119–1128, Theorem 2.5, for connected graphs. Proved again, with a Lean file, by Levinstein | 2016; 25 November 2026 |
| Upper bound for every r: at most 2^{r−2}(m − r) + 1 layers, so 2m − 5 for triples | Levinstein, `s66lem/conjectures`, `results/benedetti-menara-flag-layered/PROOF.md`, Section 4; Zenodo record 24536099 | 25 November 2026 |
| The conjecture is false: one family with r = 3, m = 30 and 29 layers, proof written | IRSI, note "A finite counterexample for flag layered families", irsi.ai | dated 8 November 2026 |
| The same, with a Lean proof | `rterzini`, pull request 112799 of `lefttosolve2/open-math-agents` | 29 November 2026, 19:08 UTC |
| Lower bounds: more than (2 − 1/k)·m layers for triples (Lean); 2m − O(m^{3/4}) for every m, every r ≥ 3, and no linear bound uniform in r (paper) | here | 29 November 2026 |

The work here began by reading the counterexample of `rterzini`, and the construction is a generalisation of it. The earlier IRSI note was not known here until the search of 2 December 2026, which found it; the credit for the disproof was corrected then. The Lean files of the other two sources were read, not run.

Levinstein's bound is stated there for the stronger wording of "flag". His argument also covers the paper's wording; `PROOF.md` writes it out for triples from the paper's definition, with the slightly weaker constant 2m − 4, as a check.

**What was searched.** On 29 November 2026, between 20:00 and 20:22 UTC and again between 20:48 and 20:53 UTC: arXiv (the paper is still version 1, and no paper found follows up on the conjecture); all public GitHub issues, pull requests, code and commits, by arXiv number, by the authors' names and by the terms of the statement; the Left to Solve repository, where pull request 112799 was unchanged and no later pull request on this problem was found; Levinstein's repository and all his Zenodo records; the other public projects that hold work on this paper (`andyst-dev/conjecture-hunting`: a computer search that found no counterexample for m ≤ 8; `the-omega-institute/trureturing` and `rainwangphy/aftd-platform`: other parts of the paper); Zenodo, MathOverflow and Mathematics Stack Exchange, `isitsolved.com`, the Palomar registry, `aixiv.online`, `hexagonmath.org`, `research.luminaryoddities.org`; and a general web search. Nobody was found with more than the single 30-point example: no other size, no general r, and nothing about 2m.

**Searched again on 2 December 2026**, with the sources added that day (a citation index, Zenodo, the aiXiv corpus, the IRSI notes, and every pull request on this paper at Left to Solve): nobody was found with a family of more than about m layers, or anything about 2m. The other Left to Solve pull requests on this paper hold a Lean statement of the conjecture (28 November) and a Lean proof of the 30-point counterexample (2 December), nothing more.

**Reasons for doubt.** The conjecture was three weeks old when this was done, so others may have the same extension unpublished; the construction is short. The first write-up here also claimed the upper bound as new; the review found Levinstein's earlier note and the claim was removed.

**Not searched:** MathSciNet, zbMATH and citation indexes; the 2010 paper of Eisenbrand, Hähnle, Razborov and Rothvoß itself; the Left to Solve website (its GitHub repository was read instead).

More on what "new" means here is in [the prior-art note](../../docs/prior-art.md). No search can show that nobody did this before; if you know of earlier work, please [open an issue](../../README.md#corrections).

## Files

- [`Proof.lean`](Proof.lean): the proof, `theorem result : Claim`
- [`Statement.lean`](Statement.lean): the statement, as a Lean definition `Claim : Prop`
- [`PROOF.md`](PROOF.md): the proof on paper of the general statements (not machine-checked)
- [`scripts/`](scripts/): Python programs that build the families and test the definitions and the counts on many cases (not part of the Lean proof); `independent_check.py` was written separately for the review
- [`logs/`](logs/): the output of those programs
- [`result.json`](result.json): the data behind this result's row on the front page
