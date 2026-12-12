# Programs for the genus of K_{l,m,n}, m and n odd

These programs accompany the written proof in [`../PROOF.md`](../PROOF.md) that, for
l ≥ m ≥ n ≥ 3 with m and n odd, the orientable genus of K_{l,m,n} is
W(l,m,n) = ⌈(l−2)(m+n−2)/4⌉. The proof is a construction. The programs carry out
that construction and check its output independently. They also recompute each finite
table and test each intermediate claim of the proof over a range of cases.

Plain Python 3 with the standard library only (tested with Python 3.13).

## Files

| file | what it is |
|---|---|
| `check.py` | Independent verifier (about 140 lines). Takes a rotation system and checks that the graph is exactly K_{l,m,n}: the classes of non-adjacent vertices have sizes l, m, n, and each list names every vertex of the other two parts exactly once. It checks that the graph is connected. It traces the faces with the rule "arriving at v from u, leave by the successor of u in the rotation at v", gets g from V − E + F = 2 − 2g, and compares g with W(l,m,n). It does **not** import or use the construction code. The face rule is the face permutation of PROOF.md section 0; the checks are (i) to (iii) of section 6, plus connectivity. |
| `construct.py` | The construction, written to be read side by side with the proof. See the list below. |
| `small_cases.json` | Six explicit rotation systems: K_{5,5,3}, K_{6,5,3}, K_{7,7,5}, K_{8,7,5}, K_{9,9,7} and K_{10,9,7}. They were **found by computer search by GPT-6.3 Astra**. They are data, checked by `check.py`, not derived. |
| `run_tests.py` | Runs all tests (T1 to T8 below), prints a report and ends with one summary line. It exits with a non-zero status if anything fails. |
| `output/run_tests.txt` | Saved output of the default run. |
| `output/run_tests_large.txt` | Saved output of a larger run (`--max-m 75`). |

Contents of `construct.py`, in order (section numbers are those of `../PROOF.md`):

- **Section 1: rows, pairings, links.** `rotation_from_pairing` builds "the rotation
  system of a system". Each row keeps its list, and each symbol's rotation is its link
  with the diagonals inserted. When one link has two cycles, the two are joined by
  interchanging two successors, as in the proof of Lemma B.
- **Section 2: m rows by translation, k = (m−n)/2 ≠ 1**, `translated_system`. It builds
  P_h, the bare positions 1..k and h+1..h+k, the marks, and pairing rules 1 and 2. For odd
  k ≥ 3 it makes the switch along (3,4), (5,6), …, (m−2,m−1), (0,1).
- **Section 3: the case k = 1, m ≥ 11**, `narrow_gap_system`. It uses h = (m−3)/2, the
  word T and the digit rule T_{3−u}[i].
- **Section 4: the two special rows**, `odd_k_locals`. These are the local names 0 to 7
  and the rows X = 0, Y = 1.
- **Section 5: one more row (odd k, k = 1 included)**, `add_row_odd`. It builds the new
  rows new X, new Y and W, the relocation table and the new pairs. `expand` gives the
  orderings A_I, A_J of "Expanding an interval".
- **Lemma 7.2: one more row for even k**, a diamond sum (F3) with a quadrangular K_{3,s}.
- **Lemma 7.1: two more rows**, `add_two_rows`, a diamond sum with the quadrangular K_{4,s}
  at a row vertex. `diamond_sum` deletes the two centres and identifies their neighbours
  in opposite cyclic order. At each identified vertex it concatenates the two lists, each
  cut at its deleted centre. The code identifies the i-th neighbour of v with the (−i)-th
  of v′. PROOF.md writes p_i ↔ p′_{d+1−i}, which is the same after the list at v′ is
  started one place earlier; T8 checks every starting point.
- **Quadrangular K_{4,s}** (s even), `quad_K4`. This is the explicit map of the Remark
  after Lemma B, with R0, R1, R2, R3 = D1, U1, D2, U2.
- **Quadrangular K_{3,s}** (s ≡ 2 mod 4), `quad_K3`. PROOF.md takes its existence from
  Ringel's theorem (F2) and gives no explicit map. The code builds one from the planar
  K_{2,s} by adding one row with the interval expansion of section 5 (`add_row_even`; this
  step is not part of PROOF.md). `check.py` confirms that every face has length 4.
- **Sections 6 and 8: `embedding(l, m, n)`.** It follows the case split of section 8 for
  l₀ = m or m+1, whichever has the parity of l, and then applies Lemma 7.1. For
  (m,n) = (5,3), (7,5), (9,7) the starting maps are the data of section 6, read from
  `small_cases.json`.

## How to run

```
python3 run_tests.py                 # default: max m = 51, about 70 seconds
python3 run_tests.py --max-m 75      # larger range, about 6 minutes
python3 construct.py 12 9 5 > k.json # an embedding of K_{12,9,5}, as JSON
python3 check.py k.json              # verify it; exit status 0 iff genus = W
```

Run the commands from this folder, or give the full path. The scripts find
`small_cases.json` next to themselves. The runs are deterministic: the random choices
use fixed seeds.

## What each test establishes (M = `--max-m`)

- **T1. The Theorem.** For every pair of odd n ≤ m ≤ M and every l from m to m+5,
  `embedding(l,m,n)` passes `check.py` with genus exactly W(l,m,n). The test also runs
  eight random larger cases, with m up to M+20 and l up to m+11.
- **T2. Section 2 (rules 1 and 2, Lemmas 2.1 to 2.4), the summaries of sections 2 and 3,
  section 4, and Lemmas 1, A and B at l = m.**
  - Every row is a permutation of the symbols.
  - The pairing is an involution of step occurrences onto reverse steps.
  - Every pair bc has exactly one square.
  - The link at each mark is a single cycle.
  - At each residue, the inverse link on positions is given by the explicit rule:
    marked i ↦ i+1, bare j ↦ h+j+1, bare h+j ↦ j+1, read cyclically. On the bare
    positions it is x ↦ x+k+1 (mod 2k).
  - The links at the residues have the stated cycle structure. Before the switch, even k
    gives one cycle. Odd k gives two cycles, told apart by the parity of the index of a
    bare position in the list 1..k, h+1..h+k. After the switch, and also for k = 1, the
    links are single cycles except at residue 2. There rows 0 and 1 lie in different
    cycles.
  - The rows X = 0 and Y = 1 have the pattern (7,0,1,2,3,[4],5,6) and (7,2,1,3,…), and
    the bracket has s−7 ≡ 1 (mod 4) symbols.
  - At l = m the face count is ms/2 + mn, minus 1 when k is odd, and the genus is W.
- **T3. Section 3: Lemma 3.1, the table of nine pairs, and the links at residues.**
  - For every odd m from 11 to max(M, 61), the windows of the word T give exactly the
    seven row strings 12304 13204 14302 31204 34201 41203 42103.
  - The consecutive pairs (x, y) of T are exactly the nine pairs of the table, and each
    has the cycle type printed there.
  - Before the swap, only u = 2 gives a single cycle.
  - For m ≤ M the test computes the true link of the built system at every residue u.
    Its first-return map to the five slots and the remaining run equals the table
    permutation i ↦ 1 + x⁻¹(y[i]), 5 ↦ 0, with the images of 3 and 5 interchanged.
- **T4. Section 5: the new rows, the Expansion Lemma, and Lemma D.**
  - The literal replacement table holds: old steps go to the new rows named, the new
    rows are 0172563[4] / 7123… / 70[4]52136, and the four new pairs are 04, 17, 25, 36.
  - The table of chains holds at the seven local symbols, and also at local 4 in the
    one-letter case.
  - Expansion Lemma: on intervals of every length ≡ 1 (mod 4) below 4M:
    each letter's path visits both new rows once and leaves by the old exit, in the
    pattern IJ, JI, IJ, JI, IJ (and JI at z) for one expansion.
  - On the real systems, for every odd n ≤ m ≤ M:
    - every old pair survives;
    - all links are single cycles;
    - every bc still has a square;
    - the map with m+1 rows has genus W.
  - For odd k this is the construction of section 5. For even k the test applies
    `add_row_even`, the one-row step used to build K_{3,s}, to the section 2 system;
    PROOF.md uses Lemma 7.2 there instead. When m ≤ 15 the test tries every split point z.
- **T5. Section 6.** The six small maps have the V, E, F and g of the table.
- **T6. (F2) values, (F3), Lemmas 7.1 and 7.2.**
  - The maps of K_{3,s} and K_{4,s} have only faces of length 4, for all admissible
    s < 4M.
  - A diamond sum at a row of the maps with l = m and l = m+1 raises the genus by exactly
    (s−2)/4 for K_{3,s} and (s−2)/2 for K_{4,s}, and gives the right complete tripartite
    graph.
- **T7. Negative controls for `check.py`.**
  - Corrupted embeddings are rejected: an edge dropped at both ends or at one end, a
    neighbour listed twice, or an edge added inside a part.
  - A correct map is rejected when the wrong l is given.
  - Swapping two neighbours in one rotation still gives K_{l,m,n}. For every such swap
    the reported genus must be at least W, and the verdict must match "genus = W". In
    the saved runs every swap raised the genus, and the checker reported each one.

- **T8. Objects as printed in PROOF.md.** These are typed in by hand from the text and
  compared with what `construct.py` builds:
  - the Remark after Lemma B: its pairing, its links, its quadrangular faces, and that it
    equals `quad_K4`;
  - section 2: P_h, the bare positions, rules 1 and 2, Lemma 2.1 (r ↦ r − d_p), Lemma 2.3
    (positions 1, 2 and h+1, h+2 in different cycles), and the switch (row b−1 with b+3,
    row b−2 with b+2, and no other pair changed);
  - section 3: the eleven boundary windows, the tail windows, and τ₂ = (0 2 3)(1 5 4);
  - section 4: rows 0 and 1, and the local names;
  - section 5: the orderings A_I, A_J, ζ(A), the old steps assigned J, I, J, I, the new
    pairs, the three new rows, the relocation table, the table of visits and the table of
    chains, on every odd-k system with m ≤ M;
  - section 6: the table, including the column W;
  - (F3): the identification p_i ↔ p′_{d+1−i}, and every other starting point at v′,
    raises the genus by (s−2)/2.

## What the tests do not establish

The theorem is about all l ≥ m ≥ n ≥ 3 with m and n odd. The tests cover finitely many
cases. In the default run these are m ≤ 51 and l ≤ m+5, together with the larger random
cases and the larger saved run. That the construction works for every size is the
content of the written proof. The tests confirm that the program follows the proof's
description and that each finite table and local claim holds as stated. They cannot
replace the general argument, for example the induction in the Expansion Lemma or
the fact that the word T gives the same seven strings and nine pairs for every m.

The lower bound γ(K_{l,m,n}) ≥ W(l,m,n) is classical. It follows from Ringel's genus of
K_{l,m+n} after the edges between the two smaller parts are deleted. The programs do not
test it, except as the consistency check in T7.

`check.py` trusts only its input. It checks the graph and the face count, so its verdict
on an embedding does not depend on the construction being correct.
