# How this was made

[Home](../README.md) · [Catalogue](../CONTENTS.md)

## Who did what

- **The proofs were found by AI models**, and the last column of each table in the
  [catalogue](../CONTENTS.md) says which.
  "Claude" is Anthropic's Claude, working in Claude Code. Claude Opus 5.6 found the proofs of
  22 December 2026: [polyhedra](../conjectures/steinitz_polynomial_grid/),
  [on-line chains](../conjectures/online_chains/), [trees](../conjectures/tree_drawing_area/),
  [the round table](../conjectures/dudeney_round_table/),
  [search trees](../conjectures/path_balanced_bst/) and
  [symmetric chains](../conjectures/stanley_lmn_scd/). Claude Fable 5.2 found most of the earlier
  ones, with Claude Opus 5.5 for much of the Lean work and for the written proofs behind
  [the result on Schwartz's spheres](../conjectures/schwartz_eisenstein_isoperimetric/).
  "Astra" is OpenAI's GPT-6.3 Astra; every result found by Astra was then reviewed with
  Claude. "Lean" names the model that wrote the Lean proof, where that is a different one.
- **What I did.** The checker, the rules and the pages in this repository, the harness as
  a whole, were closely directed by me and written by Claude. I set up the project and
  the harness, decided what counts as a result, read the results, and decided what to
  publish.

### What I have studied

I am working through the proofs one by one, to be able to explain them myself. So far:

- [Pak and Wilson's polyhedra](../conjectures/steinitz_polynomial_grid/),
  [Kierstead's question](../conjectures/online_chains/) and
  [drawing trees in linear area](../conjectures/tree_drawing_area/): the whole argument, without every estimate;
- [Dudeney's round table problem](../conjectures/dudeney_round_table/): how the seatings are built and repaired, without the
  lists of orders and small cases that a computer checks;
- the [Oberwolfach problem for any number of large tables](../conjectures/oberwolfach_full/): how the construction works,
  without the data that a computer checks;
- [queue-number and treewidth](../conjectures/queue_quadratic/);
- the [disproof of the Tree Product Conjecture for linear growth](../conjectures/tree_product_linear_growth/);
- the two results on ultra-Euclidean functions
  ([the refinement](../conjectures/ultra_euclidean_refinement_false/) and
  [the rings](../conjectures/ultra_euclidean_ring_not_poly/));
- the [partial result on Kourovka problem 20.52](../conjectures/kourovka_20_52_class_deficiency/);
- [Ku's Conjecture 5.4](../conjectures/ku_kinarow_conj54/) and the
  [cycle formula](../conjectures/cycle_consistency_probability/);
- in part: [stacks and queues](../conjectures/queue_by_stack/) (the graph theory, not the analysis) and
  the [5-cycle conjecture](../conjectures/tripartite_c5/) (the idea of the proof).

More will follow.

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
   ([results](verification.md#a-second-checker-not-leans-own)). Six proofs are too long
   for that, [the one with four tables](../conjectures/oberwolfach_many/), [the one on Meir and Moser's squares](../conjectures/meir_moser_squares/), [the one on two cycles](../conjectures/winter_cycles_six/), [the one of Pósa's conjecture](../conjectures/posa_square_cycle/), [the one on Heawood's empire problem](../conjectures/heawood_empire/) and [the one on endless chess](../conjectures/infinite_chess_undecidable/).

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

**Archived copies.** Eighteen results have a fixed copy on Zenodo (version 1); the pages here are the current versions.

| Result | Archived copy |
|---|---|
| [Planar posets and Boolean dimension](../conjectures/boolean_dimension_planar/) | [doi:10.5281/zenodo.25907612](https://doi.org/10.5281/zenodo.25907612) |
| [Triangles in space, any two sharing at most a corner](../conjectures/almost_disjoint_triangles/) | [doi:10.5281/zenodo.25907939](https://doi.org/10.5281/zenodo.25907939) |
| [The shuffle-exchange conjecture](../conjectures/shuffle_exchange/) | [doi:10.5281/zenodo.25907949](https://doi.org/10.5281/zenodo.25907949) |
| [Dudeney's round table problem](../conjectures/dudeney_round_table/) | [doi:10.5281/zenodo.25907943](https://doi.org/10.5281/zenodo.25907943) |
| [The Oberwolfach problem, any number of large tables](../conjectures/oberwolfach_full/) | [doi:10.5281/zenodo.25907945](https://doi.org/10.5281/zenodo.25907945) |
| [Chess on an endless board](../conjectures/infinite_chess_undecidable/) | [doi:10.5281/zenodo.25661266](https://doi.org/10.5281/zenodo.25661266) |
| [Pósa's conjecture for every n](../conjectures/posa_square_cycle/) | [doi:10.5281/zenodo.25627983](https://doi.org/10.5281/zenodo.25627983) |
| [Heawood's empire problem](../conjectures/heawood_empire/) | [doi:10.5281/zenodo.25628071](https://doi.org/10.5281/zenodo.25628071) |
| [Simple symmetric Venn diagrams](../conjectures/simple_symmetric_venn/) | [doi:10.5281/zenodo.25608250](https://doi.org/10.5281/zenodo.25608250) |
| [Polyhedral surfaces of high genus](../conjectures/polyhedral_surface_genus/) | [doi:10.5281/zenodo.25605824](https://doi.org/10.5281/zenodo.25605824) |
| [Triangulated polyhedra on a polynomial grid](../conjectures/steinitz_polynomial_grid/) | [doi:10.5281/zenodo.25568161](https://doi.org/10.5281/zenodo.25568161) |
| [On-line chain partitioning](../conjectures/online_chains/) | [doi:10.5281/zenodo.25568236](https://doi.org/10.5281/zenodo.25568236) |
| [Every tree in linear area](../conjectures/tree_drawing_area/) | [doi:10.5281/zenodo.25572189](https://doi.org/10.5281/zenodo.25572189) |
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
