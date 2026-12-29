# Lean proof of the paper on queue-number, stack-number and treewidth

**This proof now has its own repository: [marcosmartinsalvador/queue_paper](https://github.com/marcosmartinsalvador/queue_paper).**
That is the copy the paper links to and the one that is kept up to date.

This Lean proof follows the paper by Marcos Martín Salvador and David R. Wood step by step. It was
produced with Claude Opus 5.6.

The paper has two main theorems. Theorem 1.1: queue-number is not bounded by stack-number.
Theorem 1.3: queue-number is not bounded by any polynomial in treewidth.

**Everything that has a number in Sections 1, 2 and 4 is proved, and so are the known results that
the proofs use** (Lemma 1.4, Theorems 1.5 and 1.6, and the equivalence before
Corollary 1.2, which is Theorem 4 of Katheder, Kaufmann, Pupyrev and Ueckerdt). The lemmas of Section 3 are
steps of the proof. [What is left out](GUIDE.md#not-in-the-lean) is background that no proof uses. Nothing is assumed: only Lean's three standard axioms are used. 4,400 lines, 17 files.

**Read:** [every statement and definition](Statement.lean) · [paper to Lean, number by number](GUIDE.md) · [the last step](Proof.lean)

A reader has to trust only `Statement.lean`; the computer checks the rest. `Claim`, at its end, puts all the
statements together, and `result` in `Proof.lean` proves it.

## Machine check

The project's checker printed, on 27 December 2026:

```
ACCEPTED  slug=queue_paper  result : Claim  (Claim as defined in conjectures/queue_paper/Statement.lean)
          axioms: Classical.choice Quot.sound propext   kernel replay: slug files   sandbox: on
          statement sha256: 33ef8842a0b928d7   proof sha256: 3eef3c5bcabe5b79   files:Statement Layout Section2 Construction Section3 Lemma38 Theorem23 Tree Theorem15 Theorem13 HalfSub Theorem16 Lemma14 Mixed Theorem11 Section4 Proof
          lean: v4.36.0 (611c117bfaf7)   mathlib: fc4f59e577fe
```

A separate Claude session, which did not write the Lean, compared `Statement.lean` with the paper,
statement by statement, and found that they say the same (27 December 2026). The statements in the version of
28 December 2026 are the same.

The checker of this repository, [`tools/check_lean.sh`](../../tools/check_lean.sh), runs again on GitHub whenever
these files change. To run it yourself, in a copy of this repository:

```
./setup.sh                        # Lean 4.36.0 and Mathlib (about 10 GB)
tools/check_lean.sh queue_paper   # should print ACCEPTED
```

## Other pages here

The two questions also have pages of their own, with earlier proofs:
[queue-number and stack-number](../queue_by_stack/) and [queue-number and treewidth](../queue_quadratic/).
This folder is the Lean proof of the paper and is not counted as a separate result.
