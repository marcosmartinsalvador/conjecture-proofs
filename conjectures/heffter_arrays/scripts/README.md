# Programs for integer Heffter array sets of widths three and five

These programs accompany the written proof in [`../PROOF.md`](../PROOF.md) that, for c ≥ 1
and odd m with mkc ≡ 0, 3 (mod 4), an IHS(m, k; c) exists for k = 3, m ≥ 5 and for k = 5,
m ≥ 7. The proof is a construction from finite data. The programs check that data
symbolically, check the bookkeeping of the labels, and build and test the sets.

Plain Python 3 with the standard library only (tested with Python 3.13).

## Files

| file | what it is |
|---|---|
| `data.json` | The data of the proof: the sixteen base records (Appendix B of `PROOF.md`) and the seven patterns (Appendix A). Every entry is a signed affine expression: `14+4T` or `-(14+4T)` in the base records, `x+y+1` or `-(v-1)` in the patterns. The data were **found by computer search by GPT-6.3 Astra**; this file writes them in a new layout. |
| `construct.py` | The construction of `PROOF.md`, sections 3 to 7, written to be read side by side with the proof (`shape` is section 3, `build` sections 4 to 7). Run as a program, it prints one set and verifies it. |
| `check.py` | Runs tests C0 to C5 below and ends with one summary line; exits with a non-zero status if anything fails. It reads `data.json` with its own parser; only C4 uses `construct.py`, to build the sets, and the test of each set shares no code with it. |
| `reduction.py` | The case analysis of `PROOF.md`, section 10 (the remark on Archdeacon's conjecture, not part of the claim). |
| `output/check.txt` | Saved output of `python3 check.py` (m ≤ 151, c ≤ 100). |
| `output/check_large.txt` | Saved output of `python3 check.py --max-m 201 --max-c 160`. |
| `output/reduction.txt` | Saved output of `python3 reduction.py` (M, N ≤ 150). |
| `output/construct_7_5_5.txt` | Saved output of `python3 construct.py 7 5 5`, the example of `PROOF.md`, section 8. |

## How to run

```
python3 check.py                             # m <= 151, c <= 100: about a minute and a half
python3 check.py --max-m 201 --max-c 160     # the larger saved run, about six minutes
python3 construct.py 7 5 5                   # print IHS(7,5;5) and verify it
python3 construct.py 13 3 8 --json           # the same as JSON
python3 reduction.py                         # M, N <= 150, a few seconds
```

Run them from this folder or give the full path; the programs find `data.json` and
`../PROOF.md` next to themselves. The runs are deterministic (the random cases of C4 use a
fixed seed).

## What each test establishes

- **C0. The printed tables are the data.** The code blocks of Appendices A and B of
  `PROOF.md` are read back and compared, row by row, with `data.json`, and the group sizes
  printed in the headings of Appendix B are compared with those stored in the file.
- **C1. Lemma 4 and Lemma 3.** For each base record: the heights and width; the positions
  (constants) are exactly 1, …, D; the weight (coefficient of T) lies in 0, …, 12 and does not
  decrease as the position grows; the group sizes g_0, …, g_12 equal the stored ones and satisfy
  the relations (R); and every row and column sum is the zero polynomial in T. Then: the shapes
  of the sixteen records are exactly the shapes listed in the table of Lemma 3, and exactly the
  shapes that the rule of section 3 produces for some odd m and some c below 400.
- **C2. Lemmas 8 and 9(b).** For each pattern: the heights and width; every row and column sum
  is the zero polynomial in x, y, u, v, z; and the absolute values of the entries, as affine
  expressions, are exactly the labels of a segment of n steps (section 5) or of a group of ten
  steps (section 6), each once. For S(3, 7) and S(3, 9) the second copy, with u and v in place
  of x and y, is included.
- **C3. Lemmas 5(b), 6, 7 and 9(a), numerically.** For every base record and every T up to 80
  (multiples of 10 for the height-5 records): the base labels and the twelve free intervals
  partition 1, …, D + 12T; the closed forms of X, Y, V in section 4 give the low part, the ends
  of P and Q and the starts of P* and Q* as Lemma 6 says; and for every way of cutting T into
  segments of 2 and of h steps (every even f with h dividing T − f), or into groups of ten, the
  segments of the two lines of work use each label of the twelve intervals exactly once, and,
  for width 5, the numbers z + j use each element of E exactly once.
- **C4. Theorem 1.** For every admissible (m, k, c) with m ≤ `--max-m` and c ≤ `--max-c`
  (k = 3 with m ≥ 5, k = 5 with m ≥ 7, m odd, mkc ≡ 0, 3 mod 4), and for 40 random larger
  ones, `construct.py` builds the set, and the set is tested from scratch against Definition 1
  of `PROOF.md`: c arrays of m rows and k columns, nonzero integer entries, every row and
  every column summing to 0, and the absolute values over all arrays exactly 1, …, mkc, each
  once.
- **C5. Negative controls.** Six corruptions must be rejected: a sign flipped in a base record,
  a weight changed in a base record, two entries of a pattern moved between rows, a label of a
  pattern replaced by one outside its segment, one entry of a built set negated, and two
  entries of a built set interchanged between arrays.

`reduction.py` makes two checks for the remark of section 10, for all (M, N, s, k) with
3 ≤ s ≤ N, 3 ≤ k ≤ M, Ms = Nk, Nk ≡ 0, 3 (mod 4) and M, N ≤ 150 (or the limit given):

- **R1.** The case analysis of section 10 sends every such tuple to one of the cited results
  and the hypotheses that section 10 needs hold (asserted in the code); none falls through.
  The output counts the tuples sent to each result. The cited results themselves are not
  tested here.
- **R2.** Every tuple that the case analysis sends to Theorem 1 (directly, or after halving s)
  is built, with the transpositions, diagonal placement and stacking of section 10, and the
  array is tested as an integer Heffter array H(M, N; s, k): s filled cells in each row, k in
  each column, all line sums 0, absolute values exactly 1, …, Nk.

## What the tests do not establish

The theorem is about all admissible (m, k, c). C1 and C2 are exact checks of the finite data,
valid for all values of the parameters; C3 and C4 test finitely many cases. That the
construction works for every size is the content of the written proof, which uses C1 and C2
as its two finite checks; C3 and C4 confirm that the program follows the proof and that the
bookkeeping of the labels is right where it was tested. `reduction.py` does not test the
results of other authors that section 10 cites; it only checks that the case analysis is
complete and that the part of it that uses the theorem gives correct arrays.
