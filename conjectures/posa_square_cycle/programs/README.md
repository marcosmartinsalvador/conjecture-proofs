# Programs

None of this has to be trusted: Lean checks the certificates, and the statement was tested without them.

**Test of the theorem.** `python3 test_statement.py` looks at every graph with 3 to 11 vertices that satisfies the condition, and at random ones with 12 to 24, and finds the square of a Hamiltonian cycle in each. With the degree one lower many graphs fail. Output: [`test_statement_output.txt`](test_statement_output.txt).

**The finite check for n = 3k, k ≤ 10** ([`PROOF.md`](../PROOF.md), section 12). Take a counterexample with as many edges as possible. Its vertices are in a round order in which any two one or two places apart are joined, except one pair: type `b`, two places apart, or type `a`, one place apart.
Look only at the pairs that touch 5 (`b`) or 6 (`a`) places round the missing pair.

- *Clauses*: sets of pairs that cannot all be joined, because they close a square cycle on more than 2k vertices. For `a` there is one more kind, because `b` is settled first: a round of all vertices with one missing pair two places apart.
- *Rows*: at each of these places at most k − 1 pairs are not joined.
- *Certificate*: a tree of cases on single pairs; at each leaf a combination of clauses and rows with nonnegative whole weights that cannot hold.

| Program | What it does |
|---|---|
| `all64.cpp`, `allcl.py n type rows maxedges` | all short clauses |
| `ham2.cpp`, `allh2.py` | the extra kind for type `a` |
| `merge.py` | joins lists of clauses and drops those that contain a shorter one |
| `chk.py` | checks a list of clauses |
| `gen3.py n type rows clauses outdir` | finds the tree, in parallel; can be restarted (with `lpbb.py`) |
| `wr.py` | writes the Lean files `S06a.lean` to `S27b_top.lean` |
| `allclT.py`, `wrT.py` | the same for n = 30, where the clauses use cycles on more than 16 vertices |

In the programs type 2 is `b` (rows n−1, 0, 1, 2, 3) and type 1 is `a` (rows n−2, n−1, 0, 1, 2, 3). Example:
`python3 gen3.py 21 2 20,0,1,2,3 al_21_2.txt o21_2 4 48`, then `python3 wr.py 21 2 20,0,1,2,3 al_21_2.txt o21_2 .. S21b`. They need numpy, scipy and highspy.

| n | leaves, type b | leaves, type a |
|---|---|---|
| 6, 9, 12, 15 | 1, 1, 3, 17 | 1, 1, 4, 9 |
| 18 | 107 | 99 |
| 21 | 422 | 243 |
| 24 | 3166 | 1174 |
| 27 | 15511 | 6474 |
| 30, longest square cycle on at most 16 vertices | 3070 | 28812 |

**Two tables on windows of eight places.** `tri_cert.cpp` and `four_cert.cpp` find the tables for three and four joined vertices outside the cycle; `tri_lean.py` and `four_lean.py` write them as `Tri8.lean` and `Four8.lean`.
