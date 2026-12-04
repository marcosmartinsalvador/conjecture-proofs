# Programs for tree_product_linear_growth

These programs test the statement of [`../PROOF.md`](../PROOF.md) where a computer can
reach it: the graphs $G_{n,M}$ of section 1, their growth (Lemma 1), and the elementary
facts about tree-partitions of sections 3 and 4, on small cases. **They are evidence,
not proof.** The steps that decide the matter (the Claim of Step 3, Step 4, the
conclusion of Lemma L, Lemmas 2 and 3 and the Theorem) need $M\ge24kK$, which is far
beyond any computer, and none of these programs tests them. Of those steps, Steps 2 to
4 and the string part of Step 5 are covered by the Lean check (section 8 of
`PROOF.md`); the rest rests on the written proof and the two reviews.

There are three sets, written separately:

| Folder | Written | What it tests |
|---|---|---|
| [`dust/`](dust/) | with the proof | the growth of $G_{n,M}$ and of variants of it |
| [`dust_partition/`](dust_partition/) | with the proof | the facts of sections 2 to 4 on explicit tree-partitions of small graphs |
| [`recount_first_review/`](recount_first_review/) | during the first review, from the definitions alone, without reading the two folders above | the facts of sections 1 and 2, and the numeric inequalities of sections 4 and 6 |
| [`recount_second_review/`](recount_second_review/) | during the second review, from the text of `PROOF.md` alone, before the other programs were read | the same again on more graphs, the constants in exact arithmetic, and the facts of sections 3 and 4 on new tree-partitions |

The outputs of the runs are stored next to the programs. Every count of violations in
them is 0.

## What was tested, and how far

**Tested as stated, no violation:**

- the facts of section 1 (lengths, distinct ends, maximum degree 3, the cluster
  lengths), planarity and treewidth 2 on the smaller graphs;
- Lemma 1 on finite graphs: the largest $|B(v,r)|/r$ seen is 5.5469 exactly (at
  $G_{4,3}$) and 5.6019 in a sample (at $G_{3,5}$), against the proved bound 45; on
  variants of the graphs with longer gaps or longer atoms of generation 0, up to 7.90;
- (G1), (G2), (G3);
- (T1) to (T4), (P0) to (P3) on explicit tree-partitions;
- Step 1: by `dust_partition/` on every cluster (every level, position and
  $\lambda$), which is all the proof uses; by `recount_second_review/` on every
  interval of consecutive base vertices and every $\lambda$;
- Step 2 on every cluster;
- the numeric inequalities of sections 4 to 6, for many values of $g$ and $h$.

**Tested only in a weaker form:**

- Step 5: only the telescoping identity $|\pi|\le2s+W+\sum_i|p(b_i)-p(a_i)|$, not the
  bound $(*)$ of Step 4 that it uses;
- the two inequalities of section 6: only with the actual $\ell(B_i)$ of each
  partition (atoms with $\ell(A)=0$ skipped) and (T2) at the actual radius, not with
  the bound of Lemma 3;
- the first statement of Step 3 follows from Step 1 on the same cluster, and its
  hypothesis holds only in some of the runs; (P0) holds by construction in
  `dust_partition/`;
- (T3): the partitions tested never make it tight, and a deliberately broken version of
  the test (comparing with $g-1$) does not fire. So the test of (T3) is weak; (T3) rests
  on its two-line proof.

**Small cases only.** The graphs have at most about 6.3 million vertices ($n\le6$,
$M\le15$). Finite data cannot bound the growth for all $n$; Lemma 1 does. 13 of the 22
instances of `dust_partition/` are scaled variants ($s_0=2M$ or $4M$), not graphs
$G_{n,M}$.

## `dust/`: growth

`dust.cpp` builds a graph of the family with parameters $n$, $M$, a gap scale $D$ (gaps
of $2^{v(i)}s/D$ edges) and $s_0$, and runs breadth-first search from every vertex
(`exact`) or from chosen and random vertices (`sample`). With $D=s_0=M$ it is the graph
$G_{n,M}$ of `PROOF.md`. It prints the largest $|B(v,r)|/r$ and where it is reached.

```
g++ -O2 -fopenmp -o dust dust.cpp
./run_all.sh   > results.txt          # 66 runs; about 30 minutes on the machine used
./run_extra.sh > results_extra.txt    # 16 runs, longer gaps and larger n
./run_deep.sh  > results_deep.txt     # 6 sampled runs
python3 table.py results.txt          # a table of the results
python3 sizes.py                      # the sizes of the graphs of the family
```

In all, 84 graphs (16 of them graphs $G_{n,M}$): largest ratio 5.55 for the graphs
$G_{n,M}$ and 7.90 over all variants. The ratio rises with $n$, each step about 0.62 to
0.65 times the one before, which is the coverage factor of (G2) for those instances.
During the second review all 66 runs of `run_all.sh` were repeated and gave the same
numbers (in some runs another vertex reaching the same maximum is named).

## `dust_partition/`: tree-partitions

`dp.py n M c [seed]` builds $G_{n,M}$ with $s_0=cM$, builds many explicit
tree-partitions of it (folds, pinches, breadth-first layerings, coarsenings and
others), and tests (G1) to (G3), (T3), (P0) to (P3), Step 1 on clusters, Step 2, the
Step 5 identity and the two inequalities of section 6 in the forms above. Needs Python 3
with numpy and scipy.

```
./run_all.sh          # 40 runs (22 instances, two seeds for most), output in out/
python3 collect.py    # totals over out/
```

Totals: 22 instances, 1,582 tree-partitions (852 distinct when those that coincide on
the same instance are counted once), 0 violations. `out_tight/` holds runs of 9
instances made with the current `dp.py`, which also prints a line `TIGHT`: for each
tested inequality, the largest ratio of its left side to its right side. During the
second review `run_all.sh` was repeated and gave the same files, apart from that line.

During the first review 585 further partitions were tested with a modified copy of
`dp.py` that was not kept. Rebuilt with the `dp.py` here they pass, with fewer checks
each. They are not counted above, and their outputs are not in this repository.

## `recount_first_review/`

Written from the definitions alone during the first review, without reading the two
folders above.

```
g++ -O2 -fopenmp -o gcheck gcheck.cpp
./gcheck n M full                    # every vertex as centre, e.g. ./gcheck 4 3 full
./gcheck n M sample NRANDOM MINGEN   # e.g. ./gcheck 3 5 sample 2000 1
python3 c6_planar.py                 # needs networkx
python3 c8_constants.py
```

`gcheck` tests, on $G_{n,M}$: the lengths, distinct ends and degree (C1 in its output),
Lemma 1 (C2), (G1) (C3), (G2) (C4), (G3) (C5) and the cluster facts (C7).
`c6_planar.py` tests planarity, treewidth 2 (by series-parallel reduction) and that the
graphs are not outerplanar (C6). `c8_constants.py` checks the numeric inequalities of
sections 4 and 6 in exact arithmetic for 72 pairs $(g,h)$ (C8). Results: growth exact
on 18 graphs and sampled on 3 larger ones, largest ratio 5.547 exact and 5.59 sampled;
(G1) on about $10^{11}$ pairs; no failure anywhere. `out/` holds the outputs of 14 of
the exhaustive runs, the 3 sampled runs, C6 and C8; `out/times.txt` the running times
of the larger runs.

## `recount_second_review/`

Written from the text of `PROOF.md` alone during the second review; the other programs
were read only afterwards.

- **Part A**, the graphs and Lemma 1 (`gnm.h`, `facts.cpp`, `growth.cpp`;
  `./runA.sh`, outputs `out/facts.txt`, `out/growth.txt`, table `out/partA_table.txt`):
  29 graphs $G_{n,M}$, all those with up to about 3.6 million vertices. The facts of
  section 1, the cluster facts, (G2) and (G3) on all 29; (G1) on about
  $3\cdot10^{11}$ pairs; growth from every vertex on 23 graphs and from sampled vertices
  on the 6 largest. Largest $|B(v,r)|/r$: 5.5469 exact, 5.6019 sampled.
- **Part B**, the constants of sections 4 to 6 in exact arithmetic (`consts.py`,
  `star.py`, `merge_consts.py`; outputs `out/consts_*.txt`, `out/consts_merged.txt`,
  `out/star.txt`): 42 pairs $(g,h)$ with $g\le50$ and $h\le100$, $M$ from 640 to
  $3.5\cdot10^8$. `python3 consts.py G_LIST DUMP.json` runs the pairs for the listed
  values of $g$; `python3 merge_consts.py out/consts_*.json` merges the summaries. Every
  inequality the text uses holds; none that is stated strictly holds with equality. The
  tightest are $2^k\ge528K$ and $\tfrac1{32}+\tfrac1{128}\le\tfrac1{25}$ (about 3%
  margin). A first run of `consts.py` reported false failures, caused by its own crude
  bound for the tail of a sum (not by `PROOF.md`); `star.py` redoes that check with the
  exact tail, validated against the literal sum: 1,618 checks, 0 failures.
  `out/consts_aborted_run.txt` is a first run that was stopped to make the program
  faster.
- **Part D**, the facts of sections 3 and 4 on new tree-partitions (`partgen.py`,
  `tptest.cpp`; `./runD.sh`, outputs `out/partgen.txt`, `out/tptest_*.txt`, totals
  `out/partD_totals.txt`; `out/pass1/` is a first pass with the same results): 331
  distinct valid tree-partitions of five small graphs (folds, pinches, mixtures,
  breadth-first layerings, random ones and partitions derived from these; widths 3 to
  2,860), 11,025 pairs (atom, path). (T1) to (T4), (P0) to (P3), Step 1 on every
  interval and every $\lambda$, Step 2 on every cluster, the Step 5 identity: no
  violation in about $7\cdot10^{10}$ cases. `out/mutation.txt` is a run of `tptest`
  with deliberately broken tests (environment variable `MUT`, see the head of
  `tptest.cpp`): they fire, except the test of (T3).

`runA.sh` builds its programs in `build/` and `runD.sh` writes the generated partitions
to `scratch/` (both can be changed with the variables `BIN` and `S`).

## Changes made when these files were copied here

The programs and outputs are as they were run, except for these edits, none of which
touches code that runs:

- `dust_partition/dp.py` and `dust_partition/collect.py`: a phrase naming who wrote
  them was removed from the header comment.
- `recount_second_review/gnm.h`: the first comment line named a private folder; it now
  says "Recount for the second review".
- `recount_second_review/runA.sh` and `runD.sh`: the default build and scratch
  directories were paths on the machine used; they are now `build` and `scratch`
  inside the folder.
- `recount_second_review/out/tptest_*.txt`, `out/pass1/tptest_*.txt` and
  `out/mutation.txt`: the path of the scratch directory of the machine used, which
  appears in front of each partition's file name, is replaced by `<scratch>`.

Not copied: the reports of the two reviews and of their programs, and a few programs of
the second review that only reran the first review's programs.
