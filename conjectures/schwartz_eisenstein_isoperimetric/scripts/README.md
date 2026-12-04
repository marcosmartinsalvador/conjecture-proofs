# Programs for schwartz_eisenstein_isoperimetric

These programs test the statements of [`../PROOF.md`](../PROOF.md) on small cases. **They
are evidence, not proof**, and they are not part of the Lean check, which covers every
statement of `Claim` for all β. They were written before the Lean proof existed. Python 3,
no packages beyond the standard library (`tri.py` run on its own is a solver that needs
OR-tools; that mode is not used here).

There are two sets, written separately:

| Files | Written | What it tests |
|---|---|---|
| `tri.py`, `qgraph.py`, `check_topo.py`, `check_45.py` | with the proof | the distances and the ring geometry of Lemmas 5 and B for many β; the lemmas and theorems on stored colourings (see below) |
| [`exhaustive/`](exhaustive/) | during the first review, by a session that was given the statements and saw neither the proof's programs nor `tri.py` | every good colouring of every 𝒯(β) with 0 ≤ a ≤ b and N ≤ 36 |

The outputs of the runs are stored next to the programs. No run reports a failure.

## `check_topo.py`: Theorem 1 and Lemma 5

```
python3 check_topo.py 400 > check_topo_400.log     # about 7 seconds
```

Part 1: for all 137 values β = a + bα with 0 ≤ a ≤ b and N ≤ 400, the three cone points of
𝒯(β) are pairwise at graph distance a + b (Lemma 5). It builds 𝒯(β) with `qgraph.py`, which
asserts 2N faces, 3N edges, N + 2 vertices and three cone points (Lemma 0); `tri.py`, a
construction written independently of it, asserts the same counts and is used for the
stored colourings of part 2.

Part 2 tests, on every stored colouring in a folder `colourings/` next to the program (JSON
files holding `beta` and `col`): the colouring is good, the fold graph has even degrees,
passes through the cone points with both their edges, is connected, every vertex shows one
of the 11 allowed patterns of Lemma 1, and f ≥ 3h(β). In the repository where the work was
done it ran on 199 stored colourings (outputs of an integer-programming solver, close to
the minimum) with no failure. **Those colourings are not included here**, so the run
stored here reports 0 for part 2 and tests Lemma 5 only. The exhaustive program below
tests the same facts on every good colouring of the small cases.

## `check_45.py`: Theorem 2

```
python3 check_45.py 30 > check_45_30.log           # about 3 seconds
```

For β = 1 + nα and n = 1, …, 30: the distance-sum identity d_A + d_B + d_C = 2n + 1 off the
cone points (Lemma B(ii)), every edge in at most two of the 3n rings and the six cone edges
in exactly one (Lemma B(ii), (v)), the ray facts and the distinctness H1 (Lemma B(iii),
(iv)). It prints the resulting bound on f for n ≤ 20 (Theorem 2 with the parity of f). On
stored colourings of 𝒯(1 + nα) in `colourings/` it also tests Lemma A, the pair rule and
the final count; as above, the 103 stored colourings of the working repository are not
included, so the run stored here reports 0.

## `exhaustive/`: every good colouring of the small cases

```
cd exhaustive
python3 s4check.py --nmax 31 > run_nmax31.log      # the 14 values of β with N ≤ 31, about 3 minutes
python3 s4check.py 0 6                             # β = 6 alone, 20 to 35 minutes
python3 nonvacuity.py > nonvacuity.log             # about 1 minute
```

`s4check.py` builds 𝒯(β) from the definition (orbits of faces, edges and vertices under
G_β) and asserts 2N faces, 3N edges, N + 2 vertices and the degrees. It lists every good
colouring by backtracking, with one face fixed black, so the counts are up to swapping the
two colours. On each colouring it tests: black faces = N; f ≡ N (mod 2); every vertex has an
even number of folds and both edges at each cone point are folds (Lemma 1); the fold graph
is connected (Lemma 4); every region has Euler characteristic 1 (Lemma 3); f ≥ 3h(β)
(Theorem 1); every ring about a cone point has an even number of folds, at least 2, and
exactly 2 only on the two ray edges (Lemma A). Once per β it tests that the cone points are
pairwise at distance a + b (Lemma 5) and, for β = 1 + nα, the distance-sum identity
(Lemma B(ii)) and the bound of Theorem 2.

- `run_nmax64.log`: the run of 3 December 2026, started with `--nmax 64` and stopped after
  β = 6. It covers all 15 values of β with 0 ≤ a ≤ b and N ≤ 36, 7,681,325 colourings up to
  swapping the colours, from 1 for β = 1 to 6,345,984 for β = 6, with no failure. One line
  per β: the count, the least number of folds, 3(a + b), and the histogram of f. The next
  values (β = 3 + 4α, N = 37, and 2 + 5α, N = 39) were not finished and are not covered.
- `run_nmax31.log`: a rerun on 4 December 2026, from this folder, of the 14 values with
  N ≤ 31; ends with "ALL DONE, no failure", and every count, minimum and histogram equals
  the run above.
- `nonvacuity.py`, `nonvacuity.log`: a second program that lists all 2^(F−1) colourings
  with no pruning for the six smallest β. It finds the same numbers of good colourings, and
  it shows that the case "exactly 2 folds" of the ring test occurs often (for example 1488
  of 4320 ring instances on 𝒯(1 + 3α)), so that test is not empty.

Least numbers of folds found (from `run_nmax64.log`):

| β = (a, b) | (0,1) | (1,1) | (0,2) | (1,2) | (0,3) | (2,2) | (1,3) | (0,4) | (2,3) | (1,4) | (0,5) | (3,3) | (2,4) | (1,5) | (0,6) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| least f | 3 | 7 | 6 | 13 | 9 | 14 | 21 | 12 | 23 | 29 | 15 | 21 | 26 | 35 | 18 |
| 3h(β) | 3 | 6 | 6 | 9 | 9 | 12 | 12 | 12 | 15 | 15 | 15 | 18 | 18 | 18 | 18 |

Theorem 1 is attained exactly on 𝒯(n) in this range. On 1 + nα (n ≤ 5) the least values
7, 13, 21, 29, 35 compare with 7, 11, 15, 21, 25 from Theorem 2 and the parity of f.

## Not included

The second review tested the proofs with programs of its own (every good colouring of the
18 smallest triangulations, about 135 million colourings, and an exact solver for
Theorem 2 up to n = 12), with no failure. Those programs, the solver runs behind the true
minima quoted in `PROOF.md` section 0.2, and the stored colourings are kept in the
repository where the work was done and are not copied here.

The programs here were copied from that repository with two changes, both to file
locations only: `check_topo.py` and `check_45.py` look for `tri.py` in their own folder and
for stored colourings in `colourings/`, and the small function `ray_edges` that
`check_45.py` imported from another file is now written into `check_45.py` itself. Some
docstrings were changed to point to `../PROOF.md`.
