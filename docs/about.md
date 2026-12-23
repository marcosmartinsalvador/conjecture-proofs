# How this was made

[Home](../README.md) · [Catalogue](../CONTENTS.md)

## Who did what

- **The proofs were found by AI models**, and the last column of each table in the
  [catalogue](../CONTENTS.md) says which.
  "Claude" is Anthropic's Claude, working in Claude Code: Claude Fable 5.2 for most proofs,
  with Claude Opus 5.5 for much of the Lean work and for the written proofs behind
  [the result on Schwartz's spheres](../conjectures/schwartz_eisenstein_isoperimetric/).
  "Astra" is OpenAI's GPT-6.3 Astra; every result found by Astra was then reviewed with
  Claude. "Lean" names the model that wrote the Lean proof, where that is a different one.
- **What I did.** The checker, the rules and the pages in this repository, the harness as
  a whole, were closely directed by me and written by Claude. I set up the project and
  the harness, decided what counts as a result, read the results, and decided what to
  publish.
- **What I have studied.** So far I have studied six of these proofs closely enough to
  explain them myself: [Ku's Conjecture 5.4](../conjectures/ku_kinarow_conj54/), the
  [cycle formula](../conjectures/cycle_consistency_probability/), the
  [partial result on Kourovka problem 20.52](../conjectures/kourovka_20_52_class_deficiency/),
  the [disproof of the Tree Product Conjecture for linear growth](../conjectures/tree_product_linear_growth/)
  and the two results on ultra-Euclidean functions
  ([the refinement](../conjectures/ultra_euclidean_refinement_false/) and
  [the rings](../conjectures/ultra_euclidean_ring_not_poly/)). More will follow.

Marcos Martín Salvador

## How each result is checked

1. **The statement** is written in Lean as a definition `Claim : Prop`, in a file of its
   own, `Statement.lean`, short enough to be read against the source.
2. **The proof** is a Lean theorem `result : Claim`, in `Proof.lean`.
3. **The checker**, [`tools/check_lean.sh`](../tools/check_lean.sh), compiles both with a
   pinned Lean and Mathlib, confirms that `result` proves exactly `Claim`, walks the
   proof to find every axiom it rests on, accepts only the three standard ones
   (`propext`, `Classical.choice`, `Quot.sound`), refuses `sorry` and `native_decide`,
   and replays the proof in Lean's kernel. The AI models cannot change it. Its output is
   quoted on each result's page.
4. **A review**, by a session that did not write the proof, compares `Statement.lean`
   with the source, hypotheses and all, and searches for an earlier solution
   ([how](prior-art.md)).
5. **A second checker**, nanoda, written in Rust by other people and sharing no code with
   Lean, goes over the same proof again on GitHub
   ([results](verification.md#a-second-checker-not-leans-own)). One proof is too long
   for that, [the one with four tables](../conjectures/oberwolfach_many/).

A result that is not checked in Lean as a whole never has a row among the others. There is
one: [the first bound on queue-number against treewidth](../conjectures/queue_treewidth/), which
later results here, checked as a whole, overtook. The [catalogue](../CONTENTS.md) links to it as proved on
paper, and its page says exactly which part is checked.

Details, limits, and what the checker's output means: [docs/verification.md](verification.md).

## Credit, citation and licence

Each conjecture belongs to the authors of its source, cited on the result's page. Where
somebody else solved a problem first, the page says who.

**Author.** Marcos Martín Salvador, ORCID
[0009-0004-0341-8151](https://orcid.org/0009-0004-0341-8151).

**Archived copies.** Five results have a fixed copy on Zenodo (version 1 of 5 December
2026); the pages here are the current versions.

| Result | Archived copy |
|---|---|
| [Tree Product Conjecture, linear growth](../conjectures/tree_product_linear_growth/) | [doi:10.5281/zenodo.24858301](https://doi.org/10.5281/zenodo.24858301) |
| [Kourovka problem 20.52, the odd half](../conjectures/kourovka_20_52_class_deficiency/) | [doi:10.5281/zenodo.24858377](https://doi.org/10.5281/zenodo.24858377) |
| [Schwartz's triangulated spheres](../conjectures/schwartz_eisenstein_isoperimetric/) | [doi:10.5281/zenodo.24858417](https://doi.org/10.5281/zenodo.24858417) |
| [Cycle formula](../conjectures/cycle_consistency_probability/) | [doi:10.5281/zenodo.24858441](https://doi.org/10.5281/zenodo.24858441) |
| [Tilted R-polynomials](../conjectures/tilted_r_polynomial_comparison/) | [doi:10.5281/zenodo.24858461](https://doi.org/10.5281/zenodo.24858461) |

To cite this repository, see [CITATION.cff](../CITATION.cff); please cite the original
source of the conjecture as well. The code and text are under the
[Apache License 2.0](../LICENSE). The proofs depend on
[Mathlib](https://github.com/leanprover-community/mathlib4).

How a new result is added: [docs/adding-a-result.md](adding-a-result.md).
