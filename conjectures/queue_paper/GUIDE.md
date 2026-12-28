# Paper to Lean, number by number

Numbers are those of the version of 28 December 2026. How to check the proof and what it covers:
[README.md](README.md).

| Paper | Lean name | File |
|---|---|---|
| Theorem 1.1 | `theorem_1_1` (choice of D: `choose_D`; the subdivision is bipartite: `Subdivision.isBipartite`) | `Theorem11` |
| The equivalence before Corollary 1.2 (Katheder, Kaufmann, Pupyrev and Ueckerdt, Theorem 4) | `mixed_equivalence` | `Mixed` |
| Corollary 1.2 | `corollary_1_2` | `Theorem11` |
| Theorem 1.3 | `theorem_1_3` | `Theorem13` |
| Inequality (1); no polynomial bound | `inequality_1`; `not_polynomial` | `Theorem13` |
| Lemma 1.4 | `lemma_1_4` | `Lemma14` |
| Theorem 1.5 | `theorem_1_5` | `Theorem15` (trees: `Tree`) |
| Theorem 1.6 | `theorem_1_6` | `Theorem16` (subdivisions: `HalfSub`) |
| Lemma 2.1 | `lemma_2_1` | `Section2` |
| Lemma 2.2 (a), (b) | `lemma_2_2a`, `lemma_2_2b` | `Section2` |
| Theorem 2.3 | `theorem_2_3`, `treewidth_GD_le` | `Theorem13` (main step `colours_ge` in `Theorem23`) |
| The tree T and the graph G_D | `Node`, `Node.InTree`, `P`, `Edge`, `GD` | `Statement` |
| Lemma 2.4 | `lemma_2_4` | `Construction` |
| Interval I(p, c); recording a triple; good node | `interval`; `Records`; `Good` | `Section3` |
| Lemma 3.1 | `lemma_3_1` | `Section3` |
| Lemma 3.2 | `lemma_3_2` | `Section3` |
| Lemma 3.3 (a), (b) | `lemma_3_3a`, `lemma_3_3b` | `Section3` |
| Predecessor; history | `pred`; `chain`, `history` | `Section3` |
| Inequality (2) | `chain_intervals` | `Section3` |
| Lemma 3.4 | `lemma_3_4` | `Section3` |
| The family H_t and its size | `historyFamily`, `card_historyFamily` | `Section3` |
| Lemma 3.5 | `lemma_3_5` | `Section3` |
| Lemma 3.6 | `lemma_3_6` | `Section3` |
| Samples; density; the list of samples; merging | `Sample`; `density`; `State`; `State.push` | `Lemma38`, `Theorem23` |
| The choice of the path | `path_exists` | `Theorem23` |
| Lemma 3.7 | `lemma_3_7` (size), `path_exists` (the samples lie in the active set) | `Theorem23` |
| Lemma 3.8 | `lemma_3_8` (Hoeffding's inequality from Mathlib: `merge_tail`) | `Theorem23`, `Lemma38` |
| Inequality (3) | `inequality_3` | `Theorem23` |
| Proposition 4.1 | `proposition_4_1` | `Section4` |
| Proposition 4.2, and the Θ statement | `proposition_4_2`, `treewidth_GD_isTheta` | `Section4` |
| Treewidth of complete bipartite graphs, used for Proposition 4.2 | `le_treewidth_of_complete_bipartite` | `Section4` |
| Bounds on Q(k) at the start of Section 4, lower bound | `Q_ge_two_pow` | `Section4` |

## Where the Lean is written differently

- A kept set is written as a set of depths instead of a set of left vertices. An active set never
  has two members of the same depth, so this is the same thing; `Node.kept_sets` proves it.
- The predecessor of a pair is defined for every node and colour. It is used only for colours that
  occur at the node, as in the paper.
- Lemma 3.6 is proved by going along the history from its first pair, instead of by contradiction.
- "Fix a depth-first traversal" is the lexicographic order of the lists of steps from the root.
- The paper cites Lemma 1.4, Theorems 1.5 and 1.6 and the equivalence before Corollary 1.2 without proof. They have full
  proofs here, written for this project, not copied from the sources step by step.

## Not in the Lean

Background that no proof uses: the upper bound on Q(k) by Wiechert (it appears in the introduction
and at the start of Section 4), the older lower bound k + 1, the four equivalent statements of Dujmović and Wood, the
remark that three stacks are needed, and the open question in Section 4.
