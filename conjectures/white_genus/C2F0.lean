import conjectures.white_genus.BaseList

/-!
# The base list for `M = 8 q`, `q ≥ 5` (found by computer search, checked for `M ≤ 2000`)

`M = 8 q`, `h = M / 2 = 4 q`. Four runs; with `j₀` the start of the run, `t = j - j₀`,
`k = t / 2` (natural division), all values mod `M`:

| run | positions            | length    | `t` even    | `t` odd       |
|-----|----------------------|-----------|-------------|---------------|
| 0   | `0 … 2 q - 1`        | `2 q`     | `- k`       | `1 + k`       |
| 1   | `2 q … 4 q - 2`      | `2 q - 1` | `5 q + k`   | `3 q - k`     |
| 2   | `4 q - 1 … 6 q - 3`  | `2 q - 1` | `4 q + k`   | `4 q - 1 - k` |
| 3   | `6 q - 2 … 8 q - 1`  | `2 q + 2` | `q + 1 + k` | `7 q - k`     |

Inverse map (position of the residue `x`, `0 ≤ x < M`):

| `x`                   | position         |
|-----------------------|------------------|
| `0`                   | `0`              |
| `1 … q`               | `2 x - 1`        |
| `q + 1 … 2 q + 1`     | `2 x + 4 q - 4`  |
| `2 q + 2 … 3 q`       | `8 q + 1 - 2 x`  |
| `3 q + 1 … 4 q - 1`   | `12 q - 2 - 2 x` |
| `4 q … 5 q - 1`       | `2 x - 4 q - 1`  |
| `5 q … 6 q - 1`       | `2 x - 8 q`      |
| `6 q … 7 q`           | `20 q - 1 - 2 x` |
| `7 q + 1 … 8 q - 1`   | `16 q - 2 x`     |

The pairing `μ` (forced: the position with the opposite step; the two positions with step
`h` are paired with each other) and the orbit of `0` under `i ↦ μ i + 1` have closed forms
for `q ≥ 5`, as tables of zigzag segments: see `F0_MU` and `F0_ORB` in
`/tmp/c2search/check_all.py`
(row format `(a, b, e0, s0, e1, s1)`, all affine in `q`: on the positions `j` in `[a, b]`,
with `t = j - a`, the value is `e0 + s0 * k` for `t = 2 k` and `e1 + s1 * k` for
`t = 2 k + 1`, mod `M`; `L(c1, c0)` means `c1 * q + c0`, `C(c)` the constant `c`).
`python3 check_all.py 400` re-checks everything; `fam.py` (`fam0`) generates the list.

For `reach` there is a free choice of method: the explicit orbit table (the `j`-th position
visited from `0`, to be inverted), or a rank function on the positions that decreases along
`i ↦ μ i + 1` until `0` is reached (as `okRkA` in `OddKCert.lean`), or first the general fact
that it suffices to reach a small set of positions that reach each other. For `step` see the
remark in `C2F4.lean` (explicit positions, or a counting argument from injectivity).
-/

namespace WhiteGenus

/-! ## Proof plan

The maps are first defined on natural numbers `< 8 q` as piecewise formulas (generated from the
tables above): `f0Pn` (the list), `f0Posn` (its inverse), `f0Dn` (the step `P (j + 1) - P j`),
`f0Mun` (the pairing), `f0Orb` (the `n`-th position visited from `0` by `i ↦ μ i + 1`), `f0On`
(its inverse), `f0Wn` (a position with a given step). For each map there is one evaluation
lemma per piece (`_c<i>` / `_c<i>_<parity>`), proved by rewriting the `if`s. The facts in natural
numbers are proved by splitting the range of the argument into intervals (and parities) on which
every map involved is given by a single formula, then `omega`. They are lifted to `ZMod (8 q)`
through `ZMod.val` (`f0L`). `pos_P` follows from `P_pos` because a surjective map of a finite
type is injective; `reach` uses the orbit `f0Orb`; `step` uses `f0Wn`.
-/

set_option linter.unusedVariables false

def f0Pn (q j : ℕ) : ℕ :=
  if j < 1 then 0 else
  if j < 2 * q then if (j - 1) % 2 = 0 then 1 + ((j - 1) / 2) else (8 * q - (1 + ((j - 1) / 2))) else
  if j + 1 < 4 * q then if (j - 2 * q) % 2 = 0 then 5 * q + ((j - 2 * q) / 2) else (3 * q - ((j - 2 * q) / 2)) else
  if j + 2 < 6 * q then if (j + 1 - 4 * q) % 2 = 0 then 4 * q + ((j + 1 - 4 * q) / 2) else (4 * q - (1 + ((j + 1 - 4 * q) / 2))) else
  if (j + 2 - 6 * q) % 2 = 0 then q + 1 + ((j + 2 - 6 * q) / 2) else (7 * q - ((j + 2 - 6 * q) / 2))

def f0Posn (q j : ℕ) : ℕ :=
  if j < 1 then 0 else
  if j < 2 then 1 else
  if j < 3 then 3 else
  if j < 4 then 5 else
  if j < q + 1 then if (j - 4) % 2 = 0 then 7 + 4 * ((j - 4) / 2) else 9 + 4 * ((j - 4) / 2) else
  if j < 2 * q + 2 then if (j - (q + 1)) % 2 = 0 then (6 * q + 4 * ((j - (q + 1)) / 2) - 2) else 6 * q + 4 * ((j - (q + 1)) / 2) else
  if j < 3 * q + 1 then if (j - (2 * q + 2)) % 2 = 0 then (4 * q - (3 + 4 * ((j - (2 * q + 2)) / 2))) else (4 * q - (5 + 4 * ((j - (2 * q + 2)) / 2))) else
  if j < 4 * q then if (j - (3 * q + 1)) % 2 = 0 then (6 * q - (4 + 4 * ((j - (3 * q + 1)) / 2))) else (6 * q - (6 + 4 * ((j - (3 * q + 1)) / 2))) else
  if j < 5 * q then if (j - 4 * q) % 2 = 0 then (4 * q + 4 * ((j - 4 * q) / 2) - 1) else 4 * q + 1 + 4 * ((j - 4 * q) / 2) else
  if j < 6 * q then if (j - 5 * q) % 2 = 0 then 2 * q + 4 * ((j - 5 * q) / 2) else 2 * q + 2 + 4 * ((j - 5 * q) / 2) else
  if j < 7 * q + 1 then if (j - 6 * q) % 2 = 0 then (8 * q - (1 + 4 * ((j - 6 * q) / 2))) else (8 * q - (3 + 4 * ((j - 6 * q) / 2))) else
  if (j - (7 * q + 1)) % 2 = 0 then (2 * q - (2 + 4 * ((j - (7 * q + 1)) / 2))) else (2 * q - (4 + 4 * ((j - (7 * q + 1)) / 2)))

def f0Dn (q j : ℕ) : ℕ :=
  if j + 1 < 2 * q then if (j) % 2 = 0 then 1 + 2 * ((j) / 2) else (8 * q - (2 + 2 * ((j) / 2))) else
  if j < 2 * q then 4 * q else
  if j < 2 * q + 1 then 6 * q else
  if j < 2 * q + 2 then 2 * q + 1 else
  if j < 2 * q + 3 then (6 * q - 2) else
  if j + 2 < 4 * q then if (j - (2 * q + 3)) % 2 = 0 then 2 * q + 3 + 2 * ((j - (2 * q + 3)) / 2) else (6 * q - (4 + 2 * ((j - (2 * q + 3)) / 2))) else
  if j + 1 < 4 * q then 6 * q + 1 else
  if j < 4 * q then (8 * q - 1) else
  if j < 4 * q + 1 then 2 else
  if j < 4 * q + 2 then (8 * q - 3) else
  if j + 3 < 6 * q then if (j - (4 * q + 2)) % 2 = 0 then 4 + 2 * ((j - (4 * q + 2)) / 2) else (8 * q - (5 + 2 * ((j - (4 * q + 2)) / 2))) else
  if j + 2 < 6 * q then 4 * q + 2 else
  if j + 1 < 6 * q then (6 * q - 1) else
  if j < 6 * q then 2 * q + 2 else
  if j < 6 * q + 1 then (6 * q - 3) else
  if j + 1 < 8 * q then if (j - (6 * q + 1)) % 2 = 0 then 2 * q + 4 + 2 * ((j - (6 * q + 1)) / 2) else (6 * q - (5 + 2 * ((j - (6 * q + 1)) / 2))) else
  2 * q

def f0Mun (q j : ℕ) : ℕ :=
  if j + 2 < 2 * q then if (j) % 2 = 0 then (4 * q + 2 * ((j) / 2) - 1) else 4 * q + 2 * ((j) / 2) else
  if j + 1 < 2 * q then (4 * q - 2) else
  if j < 2 * q then (8 * q - 3) else
  if j < 2 * q + 1 then (8 * q - 1) else
  if j < 2 * q + 2 then (6 * q - 2) else
  if j + 2 < 4 * q then if (j - (2 * q + 2)) % 2 = 0 then (6 * q + 2 * ((j - (2 * q + 2)) / 2) - 1) else 6 * q + 2 * ((j - (2 * q + 2)) / 2) else
  if j + 1 < 4 * q then (2 * q - 2) else
  if j < 4 * q then 0 else
  if j < 4 * q + 1 then 1 else
  if j < 4 * q + 2 then 2 else
  if j + 3 < 6 * q then if (j - (4 * q + 2)) % 2 = 0 then 3 + 2 * ((j - (4 * q + 2)) / 2) else 4 + 2 * ((j - (4 * q + 2)) / 2) else
  if j + 2 < 6 * q then (8 * q - 5) else
  if j + 1 < 6 * q then 2 * q + 1 else
  if j < 6 * q then 2 * q + 2 else
  if j < 6 * q + 1 then 2 * q + 3 else
  if j + 5 < 8 * q then if (j - (6 * q + 1)) % 2 = 0 then 2 * q + 4 + 2 * ((j - (6 * q + 1)) / 2) else 2 * q + 5 + 2 * ((j - (6 * q + 1)) / 2) else
  if j + 4 < 8 * q then (6 * q - 3) else
  if j + 3 < 8 * q then (8 * q - 2) else
  if j + 2 < 8 * q then (2 * q - 1) else
  if j + 1 < 8 * q then (8 * q - 4) else
  2 * q

def f0Orb (q j : ℕ) : ℕ :=
  if j + 1 < 2 * q then if (j) % 2 = 0 then 2 * ((j) / 2) else 4 * q + 2 * ((j) / 2) else
  if j + 2 < 4 * q then if (j + 1 - 2 * q) % 2 = 0 then (4 * q + 2 * ((j + 1 - 2 * q) / 2) - 1) else 1 + 2 * ((j + 1 - 2 * q) / 2) else
  if j + 1 < 4 * q then (8 * q - 4) else
  if j < 4 * q then (8 * q - 1) else
  if j < 4 * q + 1 then 2 * q + 1 else
  if j < 4 * q + 2 then (6 * q - 1) else
  if j + 2 < 6 * q then if (j - (4 * q + 2)) % 2 = 0 then 2 * q + 3 + 2 * ((j - (4 * q + 2)) / 2) else 6 * q + 1 + 2 * ((j - (4 * q + 2)) / 2) else
  if j + 4 < 8 * q then if (j + 2 - 6 * q) % 2 = 0 then (6 * q + 2 * ((j + 2 - 6 * q) / 2) - 2) else 2 * q + 2 + 2 * ((j + 2 - 6 * q) / 2) else
  if j + 3 < 8 * q then (2 * q - 1) else
  if j + 2 < 8 * q then (8 * q - 2) else
  if j + 1 < 8 * q then (8 * q - 3) else
  2 * q

def f0On (q j : ℕ) : ℕ :=
  if j + 1 < 2 * q then if (j) % 2 = 0 then 2 * ((j) / 2) else 2 * q + 2 * ((j) / 2) else
  if j < 2 * q then (8 * q - 4) else
  if j < 2 * q + 1 then (8 * q - 1) else
  if j < 2 * q + 2 then 4 * q else
  if j < 2 * q + 3 then (6 * q - 1) else
  if j + 1 < 4 * q then if (j - (2 * q + 3)) % 2 = 0 then 4 * q + 2 + 2 * ((j - (2 * q + 3)) / 2) else 6 * q + 1 + 2 * ((j - (2 * q + 3)) / 2) else
  if j + 2 < 6 * q then if (j + 1 - 4 * q) % 2 = 0 then (2 * q + 2 * ((j + 1 - 4 * q) / 2) - 1) else 1 + 2 * ((j + 1 - 4 * q) / 2) else
  if j + 4 < 8 * q then if (j + 2 - 6 * q) % 2 = 0 then (6 * q + 2 * ((j + 2 - 6 * q) / 2) - 2) else 4 * q + 1 + 2 * ((j + 2 - 6 * q) / 2) else
  if j + 3 < 8 * q then (4 * q - 2) else
  if j + 2 < 8 * q then (8 * q - 2) else
  if j + 1 < 8 * q then (8 * q - 3) else
  (4 * q - 1)

def f0Wn (q j : ℕ) : ℕ :=
  if j < 1 then 0 else
  if j < 2 then 0 else
  if j < 3 then 4 * q else
  if j < 4 then 2 else
  if j < 2 * q then if (j - 4) % 2 = 0 then 4 * q + 2 + 2 * ((j - 4) / 2) else 4 + 2 * ((j - 4) / 2) else
  if j < 2 * q + 1 then (8 * q - 1) else
  if j < 2 * q + 2 then 2 * q + 1 else
  if j < 2 * q + 3 then (6 * q - 1) else
  if j < 2 * q + 4 then 2 * q + 3 else
  if j + 1 < 4 * q then if (j - (2 * q + 4)) % 2 = 0 then 6 * q + 1 + 2 * ((j - (2 * q + 4)) / 2) else 2 * q + 5 + 2 * ((j - (2 * q + 4)) / 2) else
  if j < 4 * q then (8 * q - 2) else
  if j < 4 * q + 1 then (2 * q - 1) else
  if j < 4 * q + 2 then (8 * q - 4) else
  if j < 4 * q + 3 then (6 * q - 3) else
  if j < 4 * q + 4 then (8 * q - 6) else
  if j < 6 * q + 1 then if (j - (4 * q + 4)) % 2 = 0 then (4 * q - (4 + 2 * ((j - (4 * q + 4)) / 2))) else (8 * q - (8 + 2 * ((j - (4 * q + 4)) / 2))) else
  if j < 6 * q + 2 then (4 * q - 2) else
  if j < 6 * q + 3 then (2 * q - 3) else
  if j < 6 * q + 4 then (6 * q - 5) else
  if j < 6 * q + 5 then (2 * q - 5) else
  if (j - (6 * q + 5)) % 2 = 0 then (6 * q - (7 + 2 * ((j - (6 * q + 5)) / 2))) else (2 * q - (7 + 2 * ((j - (6 * q + 5)) / 2)))

private lemma f0Pn_c0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 0 ≤ x) (h2 : x < 1) :
    f0Pn q x = 0 := by
  unfold f0Pn
  rw [ite_eq_left (show x < 1 by omega)]

private lemma f0Pn_c1_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 1 ≤ x) (h2 : x < 2 * q)
    (h3 : (x - 1) % 2 = 0) :
    f0Pn q x = 1 + ((x - 1) / 2) := by
  unfold f0Pn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_left (show x < 2 * q by omega), ite_eq_left h3]

private lemma f0Pn_c1_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 1 ≤ x) (h2 : x < 2 * q)
    (h3 : (x - 1) % 2 = 1) :
    f0Pn q x = (8 * q - (1 + ((x - 1) / 2))) := by
  unfold f0Pn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_left (show x < 2 * q by omega), ite_eq_right (show ¬ ((x - 1) % 2 = 0) by omega)]

private lemma f0Pn_c2_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x) (h2 : x + 1 < 4 * q)
    (h3 : (x - 2 * q) % 2 = 0) :
    f0Pn q x = 5 * q + ((x - 2 * q) / 2) := by
  unfold f0Pn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_left (show x + 1 < 4 * q by omega), ite_eq_left h3]

private lemma f0Pn_c2_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x) (h2 : x + 1 < 4 * q)
    (h3 : (x - 2 * q) % 2 = 1) :
    f0Pn q x = (3 * q - ((x - 2 * q) / 2)) := by
  unfold f0Pn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_left (show x + 1 < 4 * q by omega), ite_eq_right (show ¬ ((x - 2 * q) % 2 = 0) by omega)]

private lemma f0Pn_c3_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x + 1) (h2 : x + 2 < 6 * q)
    (h3 : (x + 1 - 4 * q) % 2 = 0) :
    f0Pn q x = 4 * q + ((x + 1 - 4 * q) / 2) := by
  unfold f0Pn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_left (show x + 2 < 6 * q by omega), ite_eq_left h3]

private lemma f0Pn_c3_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x + 1) (h2 : x + 2 < 6 * q)
    (h3 : (x + 1 - 4 * q) % 2 = 1) :
    f0Pn q x = (4 * q - (1 + ((x + 1 - 4 * q) / 2))) := by
  unfold f0Pn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_left (show x + 2 < 6 * q by omega), ite_eq_right (show ¬ ((x + 1 - 4 * q) % 2 = 0) by omega)]

private lemma f0Pn_c4_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 2) (h2 : x < 8 * q)
    (h3 : (x + 2 - 6 * q) % 2 = 0) :
    f0Pn q x = q + 1 + ((x + 2 - 6 * q) / 2) := by
  unfold f0Pn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_left h3]

private lemma f0Pn_c4_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 2) (h2 : x < 8 * q)
    (h3 : (x + 2 - 6 * q) % 2 = 1) :
    f0Pn q x = (7 * q - ((x + 2 - 6 * q) / 2)) := by
  unfold f0Pn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ ((x + 2 - 6 * q) % 2 = 0) by omega)]

private lemma f0Posn_c0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 0 ≤ x) (h2 : x < 1) :
    f0Posn q x = 0 := by
  unfold f0Posn
  rw [ite_eq_left (show x < 1 by omega)]

private lemma f0Posn_c1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 1 ≤ x) (h2 : x < 2) :
    f0Posn q x = 1 := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_left (show x < 2 by omega)]

private lemma f0Posn_c2 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 ≤ x) (h2 : x < 3) :
    f0Posn q x = 3 := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_left (show x < 3 by omega)]

private lemma f0Posn_c3 (q x : ℕ) (hq : 5 ≤ q) (h1 : 3 ≤ x) (h2 : x < 4) :
    f0Posn q x = 5 := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_left (show x < 4 by omega)]

private lemma f0Posn_c4_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 ≤ x) (h2 : x < q + 1)
    (h3 : (x - 4) % 2 = 0) :
    f0Posn q x = 7 + 4 * ((x - 4) / 2) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_left (show x < q + 1 by omega), ite_eq_left h3]

private lemma f0Posn_c4_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 ≤ x) (h2 : x < q + 1)
    (h3 : (x - 4) % 2 = 1) :
    f0Posn q x = 9 + 4 * ((x - 4) / 2) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_left (show x < q + 1 by omega), ite_eq_right (show ¬ ((x - 4) % 2 = 0) by omega)]

private lemma f0Posn_c5_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : q + 1 ≤ x) (h2 : x < 2 * q + 2)
    (h3 : (x - (q + 1)) % 2 = 0) :
    f0Posn q x = (6 * q + 4 * ((x - (q + 1)) / 2) - 2) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_left (show x < 2 * q + 2 by omega), ite_eq_left h3]

private lemma f0Posn_c5_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : q + 1 ≤ x) (h2 : x < 2 * q + 2)
    (h3 : (x - (q + 1)) % 2 = 1) :
    f0Posn q x = 6 * q + 4 * ((x - (q + 1)) / 2) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_left (show x < 2 * q + 2 by omega), ite_eq_right (show ¬ ((x - (q + 1)) % 2 = 0) by omega)]

private lemma f0Posn_c6_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 2 ≤ x) (h2 : x < 3 * q + 1)
    (h3 : (x - (2 * q + 2)) % 2 = 0) :
    f0Posn q x = (4 * q - (3 + 4 * ((x - (2 * q + 2)) / 2))) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_left (show x < 3 * q + 1 by omega), ite_eq_left h3]

private lemma f0Posn_c6_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 2 ≤ x) (h2 : x < 3 * q + 1)
    (h3 : (x - (2 * q + 2)) % 2 = 1) :
    f0Posn q x = (4 * q - (5 + 4 * ((x - (2 * q + 2)) / 2))) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_left (show x < 3 * q + 1 by omega), ite_eq_right (show ¬ ((x - (2 * q + 2)) % 2 = 0) by omega)]

private lemma f0Posn_c7_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 3 * q + 1 ≤ x) (h2 : x < 4 * q)
    (h3 : (x - (3 * q + 1)) % 2 = 0) :
    f0Posn q x = (6 * q - (4 + 4 * ((x - (3 * q + 1)) / 2))) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 3 * q + 1) by omega), ite_eq_left (show x < 4 * q by omega), ite_eq_left h3]

private lemma f0Posn_c7_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 3 * q + 1 ≤ x) (h2 : x < 4 * q)
    (h3 : (x - (3 * q + 1)) % 2 = 1) :
    f0Posn q x = (6 * q - (6 + 4 * ((x - (3 * q + 1)) / 2))) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 3 * q + 1) by omega), ite_eq_left (show x < 4 * q by omega), ite_eq_right (show ¬ ((x - (3 * q + 1)) % 2 = 0) by omega)]

private lemma f0Posn_c8_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x) (h2 : x < 5 * q)
    (h3 : (x - 4 * q) % 2 = 0) :
    f0Posn q x = (4 * q + 4 * ((x - 4 * q) / 2) - 1) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 3 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_left (show x < 5 * q by omega), ite_eq_left h3]

private lemma f0Posn_c8_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x) (h2 : x < 5 * q)
    (h3 : (x - 4 * q) % 2 = 1) :
    f0Posn q x = 4 * q + 1 + 4 * ((x - 4 * q) / 2) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 3 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_left (show x < 5 * q by omega), ite_eq_right (show ¬ ((x - 4 * q) % 2 = 0) by omega)]

private lemma f0Posn_c9_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 5 * q ≤ x) (h2 : x < 6 * q)
    (h3 : (x - 5 * q) % 2 = 0) :
    f0Posn q x = 2 * q + 4 * ((x - 5 * q) / 2) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 3 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 5 * q) by omega), ite_eq_left (show x < 6 * q by omega), ite_eq_left h3]

private lemma f0Posn_c9_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 5 * q ≤ x) (h2 : x < 6 * q)
    (h3 : (x - 5 * q) % 2 = 1) :
    f0Posn q x = 2 * q + 2 + 4 * ((x - 5 * q) / 2) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 3 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 5 * q) by omega), ite_eq_left (show x < 6 * q by omega), ite_eq_right (show ¬ ((x - 5 * q) % 2 = 0) by omega)]

private lemma f0Posn_c10_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x) (h2 : x < 7 * q + 1)
    (h3 : (x - 6 * q) % 2 = 0) :
    f0Posn q x = (8 * q - (1 + 4 * ((x - 6 * q) / 2))) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 3 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 5 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_left (show x < 7 * q + 1 by omega), ite_eq_left h3]

private lemma f0Posn_c10_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x) (h2 : x < 7 * q + 1)
    (h3 : (x - 6 * q) % 2 = 1) :
    f0Posn q x = (8 * q - (3 + 4 * ((x - 6 * q) / 2))) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 3 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 5 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_left (show x < 7 * q + 1 by omega), ite_eq_right (show ¬ ((x - 6 * q) % 2 = 0) by omega)]

private lemma f0Posn_c11_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 7 * q + 1 ≤ x) (h2 : x < 8 * q)
    (h3 : (x - (7 * q + 1)) % 2 = 0) :
    f0Posn q x = (2 * q - (2 + 4 * ((x - (7 * q + 1)) / 2))) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 3 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 5 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 7 * q + 1) by omega), ite_eq_left h3]

private lemma f0Posn_c11_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 7 * q + 1 ≤ x) (h2 : x < 8 * q)
    (h3 : (x - (7 * q + 1)) % 2 = 1) :
    f0Posn q x = (2 * q - (4 + 4 * ((x - (7 * q + 1)) / 2))) := by
  unfold f0Posn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 3 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 5 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 7 * q + 1) by omega), ite_eq_right (show ¬ ((x - (7 * q + 1)) % 2 = 0) by omega)]

private lemma f0Dn_c0_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 0 ≤ x) (h2 : x + 1 < 2 * q)
    (h3 : (x) % 2 = 0) :
    f0Dn q x = 1 + 2 * ((x) / 2) := by
  unfold f0Dn
  rw [ite_eq_left (show x + 1 < 2 * q by omega), ite_eq_left h3]

private lemma f0Dn_c0_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 0 ≤ x) (h2 : x + 1 < 2 * q)
    (h3 : (x) % 2 = 1) :
    f0Dn q x = (8 * q - (2 + 2 * ((x) / 2))) := by
  unfold f0Dn
  rw [ite_eq_left (show x + 1 < 2 * q by omega), ite_eq_right (show ¬ ((x) % 2 = 0) by omega)]

private lemma f0Dn_c1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x + 1) (h2 : x < 2 * q) :
    f0Dn q x = 4 * q := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_left (show x < 2 * q by omega)]

private lemma f0Dn_c2 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x) (h2 : x < 2 * q + 1) :
    f0Dn q x = 6 * q := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_left (show x < 2 * q + 1 by omega)]

private lemma f0Dn_c3 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 1 ≤ x) (h2 : x < 2 * q + 2) :
    f0Dn q x = 2 * q + 1 := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_left (show x < 2 * q + 2 by omega)]

private lemma f0Dn_c4 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 2 ≤ x) (h2 : x < 2 * q + 3) :
    f0Dn q x = (6 * q - 2) := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_left (show x < 2 * q + 3 by omega)]

private lemma f0Dn_c5_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 3 ≤ x) (h2 : x + 2 < 4 * q)
    (h3 : (x - (2 * q + 3)) % 2 = 0) :
    f0Dn q x = 2 * q + 3 + 2 * ((x - (2 * q + 3)) / 2) := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_left (show x + 2 < 4 * q by omega), ite_eq_left h3]

private lemma f0Dn_c5_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 3 ≤ x) (h2 : x + 2 < 4 * q)
    (h3 : (x - (2 * q + 3)) % 2 = 1) :
    f0Dn q x = (6 * q - (4 + 2 * ((x - (2 * q + 3)) / 2))) := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_left (show x + 2 < 4 * q by omega), ite_eq_right (show ¬ ((x - (2 * q + 3)) % 2 = 0) by omega)]

private lemma f0Dn_c6 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x + 2) (h2 : x + 1 < 4 * q) :
    f0Dn q x = 6 * q + 1 := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_left (show x + 1 < 4 * q by omega)]

private lemma f0Dn_c7 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x + 1) (h2 : x < 4 * q) :
    f0Dn q x = (8 * q - 1) := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_left (show x < 4 * q by omega)]

private lemma f0Dn_c8 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x) (h2 : x < 4 * q + 1) :
    f0Dn q x = 2 := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_left (show x < 4 * q + 1 by omega)]

private lemma f0Dn_c9 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 1 ≤ x) (h2 : x < 4 * q + 2) :
    f0Dn q x = (8 * q - 3) := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_left (show x < 4 * q + 2 by omega)]

private lemma f0Dn_c10_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 2 ≤ x) (h2 : x + 3 < 6 * q)
    (h3 : (x - (4 * q + 2)) % 2 = 0) :
    f0Dn q x = 4 + 2 * ((x - (4 * q + 2)) / 2) := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_left (show x + 3 < 6 * q by omega), ite_eq_left h3]

private lemma f0Dn_c10_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 2 ≤ x) (h2 : x + 3 < 6 * q)
    (h3 : (x - (4 * q + 2)) % 2 = 1) :
    f0Dn q x = (8 * q - (5 + 2 * ((x - (4 * q + 2)) / 2))) := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_left (show x + 3 < 6 * q by omega), ite_eq_right (show ¬ ((x - (4 * q + 2)) % 2 = 0) by omega)]

private lemma f0Dn_c11 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 3) (h2 : x + 2 < 6 * q) :
    f0Dn q x = 4 * q + 2 := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_left (show x + 2 < 6 * q by omega)]

private lemma f0Dn_c12 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 2) (h2 : x + 1 < 6 * q) :
    f0Dn q x = (6 * q - 1) := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_left (show x + 1 < 6 * q by omega)]

private lemma f0Dn_c13 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 1) (h2 : x < 6 * q) :
    f0Dn q x = 2 * q + 2 := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_left (show x < 6 * q by omega)]

private lemma f0Dn_c14 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x) (h2 : x < 6 * q + 1) :
    f0Dn q x = (6 * q - 3) := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_left (show x < 6 * q + 1 by omega)]

private lemma f0Dn_c15_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q + 1 ≤ x) (h2 : x + 1 < 8 * q)
    (h3 : (x - (6 * q + 1)) % 2 = 0) :
    f0Dn q x = 2 * q + 4 + 2 * ((x - (6 * q + 1)) / 2) := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_left (show x + 1 < 8 * q by omega), ite_eq_left h3]

private lemma f0Dn_c15_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q + 1 ≤ x) (h2 : x + 1 < 8 * q)
    (h3 : (x - (6 * q + 1)) % 2 = 1) :
    f0Dn q x = (6 * q - (5 + 2 * ((x - (6 * q + 1)) / 2))) := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_left (show x + 1 < 8 * q by omega), ite_eq_right (show ¬ ((x - (6 * q + 1)) % 2 = 0) by omega)]

private lemma f0Dn_c16 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 1) (h2 : x < 8 * q) :
    f0Dn q x = 2 * q := by
  unfold f0Dn
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_right (show ¬ (x + 1 < 8 * q) by omega)]

private lemma f0Mun_c0_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 0 ≤ x) (h2 : x + 2 < 2 * q)
    (h3 : (x) % 2 = 0) :
    f0Mun q x = (4 * q + 2 * ((x) / 2) - 1) := by
  unfold f0Mun
  rw [ite_eq_left (show x + 2 < 2 * q by omega), ite_eq_left h3]

private lemma f0Mun_c0_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 0 ≤ x) (h2 : x + 2 < 2 * q)
    (h3 : (x) % 2 = 1) :
    f0Mun q x = 4 * q + 2 * ((x) / 2) := by
  unfold f0Mun
  rw [ite_eq_left (show x + 2 < 2 * q by omega), ite_eq_right (show ¬ ((x) % 2 = 0) by omega)]

private lemma f0Mun_c1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x + 2) (h2 : x + 1 < 2 * q) :
    f0Mun q x = (4 * q - 2) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_left (show x + 1 < 2 * q by omega)]

private lemma f0Mun_c2 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x + 1) (h2 : x < 2 * q) :
    f0Mun q x = (8 * q - 3) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_left (show x < 2 * q by omega)]

private lemma f0Mun_c3 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x) (h2 : x < 2 * q + 1) :
    f0Mun q x = (8 * q - 1) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_left (show x < 2 * q + 1 by omega)]

private lemma f0Mun_c4 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 1 ≤ x) (h2 : x < 2 * q + 2) :
    f0Mun q x = (6 * q - 2) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_left (show x < 2 * q + 2 by omega)]

private lemma f0Mun_c5_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 2 ≤ x) (h2 : x + 2 < 4 * q)
    (h3 : (x - (2 * q + 2)) % 2 = 0) :
    f0Mun q x = (6 * q + 2 * ((x - (2 * q + 2)) / 2) - 1) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_left (show x + 2 < 4 * q by omega), ite_eq_left h3]

private lemma f0Mun_c5_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 2 ≤ x) (h2 : x + 2 < 4 * q)
    (h3 : (x - (2 * q + 2)) % 2 = 1) :
    f0Mun q x = 6 * q + 2 * ((x - (2 * q + 2)) / 2) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_left (show x + 2 < 4 * q by omega), ite_eq_right (show ¬ ((x - (2 * q + 2)) % 2 = 0) by omega)]

private lemma f0Mun_c6 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x + 2) (h2 : x + 1 < 4 * q) :
    f0Mun q x = (2 * q - 2) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_left (show x + 1 < 4 * q by omega)]

private lemma f0Mun_c7 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x + 1) (h2 : x < 4 * q) :
    f0Mun q x = 0 := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_left (show x < 4 * q by omega)]

private lemma f0Mun_c8 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x) (h2 : x < 4 * q + 1) :
    f0Mun q x = 1 := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_left (show x < 4 * q + 1 by omega)]

private lemma f0Mun_c9 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 1 ≤ x) (h2 : x < 4 * q + 2) :
    f0Mun q x = 2 := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_left (show x < 4 * q + 2 by omega)]

private lemma f0Mun_c10_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 2 ≤ x) (h2 : x + 3 < 6 * q)
    (h3 : (x - (4 * q + 2)) % 2 = 0) :
    f0Mun q x = 3 + 2 * ((x - (4 * q + 2)) / 2) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_left (show x + 3 < 6 * q by omega), ite_eq_left h3]

private lemma f0Mun_c10_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 2 ≤ x) (h2 : x + 3 < 6 * q)
    (h3 : (x - (4 * q + 2)) % 2 = 1) :
    f0Mun q x = 4 + 2 * ((x - (4 * q + 2)) / 2) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_left (show x + 3 < 6 * q by omega), ite_eq_right (show ¬ ((x - (4 * q + 2)) % 2 = 0) by omega)]

private lemma f0Mun_c11 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 3) (h2 : x + 2 < 6 * q) :
    f0Mun q x = (8 * q - 5) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_left (show x + 2 < 6 * q by omega)]

private lemma f0Mun_c12 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 2) (h2 : x + 1 < 6 * q) :
    f0Mun q x = 2 * q + 1 := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_left (show x + 1 < 6 * q by omega)]

private lemma f0Mun_c13 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 1) (h2 : x < 6 * q) :
    f0Mun q x = 2 * q + 2 := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_left (show x < 6 * q by omega)]

private lemma f0Mun_c14 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x) (h2 : x < 6 * q + 1) :
    f0Mun q x = 2 * q + 3 := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_left (show x < 6 * q + 1 by omega)]

private lemma f0Mun_c15_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q + 1 ≤ x) (h2 : x + 5 < 8 * q)
    (h3 : (x - (6 * q + 1)) % 2 = 0) :
    f0Mun q x = 2 * q + 4 + 2 * ((x - (6 * q + 1)) / 2) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_left (show x + 5 < 8 * q by omega), ite_eq_left h3]

private lemma f0Mun_c15_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q + 1 ≤ x) (h2 : x + 5 < 8 * q)
    (h3 : (x - (6 * q + 1)) % 2 = 1) :
    f0Mun q x = 2 * q + 5 + 2 * ((x - (6 * q + 1)) / 2) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_left (show x + 5 < 8 * q by omega), ite_eq_right (show ¬ ((x - (6 * q + 1)) % 2 = 0) by omega)]

private lemma f0Mun_c16 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 5) (h2 : x + 4 < 8 * q) :
    f0Mun q x = (6 * q - 3) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_right (show ¬ (x + 5 < 8 * q) by omega), ite_eq_left (show x + 4 < 8 * q by omega)]

private lemma f0Mun_c17 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 4) (h2 : x + 3 < 8 * q) :
    f0Mun q x = (8 * q - 2) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_right (show ¬ (x + 5 < 8 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_left (show x + 3 < 8 * q by omega)]

private lemma f0Mun_c18 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 3) (h2 : x + 2 < 8 * q) :
    f0Mun q x = (2 * q - 1) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_right (show ¬ (x + 5 < 8 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_right (show ¬ (x + 3 < 8 * q) by omega), ite_eq_left (show x + 2 < 8 * q by omega)]

private lemma f0Mun_c19 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 2) (h2 : x + 1 < 8 * q) :
    f0Mun q x = (8 * q - 4) := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_right (show ¬ (x + 5 < 8 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_right (show ¬ (x + 3 < 8 * q) by omega), ite_eq_right (show ¬ (x + 2 < 8 * q) by omega), ite_eq_left (show x + 1 < 8 * q by omega)]

private lemma f0Mun_c20 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 1) (h2 : x < 8 * q) :
    f0Mun q x = 2 * q := by
  unfold f0Mun
  rw [ite_eq_right (show ¬ (x + 2 < 2 * q) by omega), ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 3 < 6 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 1 < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_right (show ¬ (x + 5 < 8 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_right (show ¬ (x + 3 < 8 * q) by omega), ite_eq_right (show ¬ (x + 2 < 8 * q) by omega), ite_eq_right (show ¬ (x + 1 < 8 * q) by omega)]

private lemma f0Orb_c0_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 0 ≤ x) (h2 : x + 1 < 2 * q)
    (h3 : (x) % 2 = 0) :
    f0Orb q x = 2 * ((x) / 2) := by
  unfold f0Orb
  rw [ite_eq_left (show x + 1 < 2 * q by omega), ite_eq_left h3]

private lemma f0Orb_c0_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 0 ≤ x) (h2 : x + 1 < 2 * q)
    (h3 : (x) % 2 = 1) :
    f0Orb q x = 4 * q + 2 * ((x) / 2) := by
  unfold f0Orb
  rw [ite_eq_left (show x + 1 < 2 * q by omega), ite_eq_right (show ¬ ((x) % 2 = 0) by omega)]

private lemma f0Orb_c1_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x + 1) (h2 : x + 2 < 4 * q)
    (h3 : (x + 1 - 2 * q) % 2 = 0) :
    f0Orb q x = (4 * q + 2 * ((x + 1 - 2 * q) / 2) - 1) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_left (show x + 2 < 4 * q by omega), ite_eq_left h3]

private lemma f0Orb_c1_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x + 1) (h2 : x + 2 < 4 * q)
    (h3 : (x + 1 - 2 * q) % 2 = 1) :
    f0Orb q x = 1 + 2 * ((x + 1 - 2 * q) / 2) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_left (show x + 2 < 4 * q by omega), ite_eq_right (show ¬ ((x + 1 - 2 * q) % 2 = 0) by omega)]

private lemma f0Orb_c2 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x + 2) (h2 : x + 1 < 4 * q) :
    f0Orb q x = (8 * q - 4) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_left (show x + 1 < 4 * q by omega)]

private lemma f0Orb_c3 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x + 1) (h2 : x < 4 * q) :
    f0Orb q x = (8 * q - 1) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_left (show x < 4 * q by omega)]

private lemma f0Orb_c4 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x) (h2 : x < 4 * q + 1) :
    f0Orb q x = 2 * q + 1 := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_left (show x < 4 * q + 1 by omega)]

private lemma f0Orb_c5 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 1 ≤ x) (h2 : x < 4 * q + 2) :
    f0Orb q x = (6 * q - 1) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_left (show x < 4 * q + 2 by omega)]

private lemma f0Orb_c6_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 2 ≤ x) (h2 : x + 2 < 6 * q)
    (h3 : (x - (4 * q + 2)) % 2 = 0) :
    f0Orb q x = 2 * q + 3 + 2 * ((x - (4 * q + 2)) / 2) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_left (show x + 2 < 6 * q by omega), ite_eq_left h3]

private lemma f0Orb_c6_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 2 ≤ x) (h2 : x + 2 < 6 * q)
    (h3 : (x - (4 * q + 2)) % 2 = 1) :
    f0Orb q x = 6 * q + 1 + 2 * ((x - (4 * q + 2)) / 2) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_left (show x + 2 < 6 * q by omega), ite_eq_right (show ¬ ((x - (4 * q + 2)) % 2 = 0) by omega)]

private lemma f0Orb_c7_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 2) (h2 : x + 4 < 8 * q)
    (h3 : (x + 2 - 6 * q) % 2 = 0) :
    f0Orb q x = (6 * q + 2 * ((x + 2 - 6 * q) / 2) - 2) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_left (show x + 4 < 8 * q by omega), ite_eq_left h3]

private lemma f0Orb_c7_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 2) (h2 : x + 4 < 8 * q)
    (h3 : (x + 2 - 6 * q) % 2 = 1) :
    f0Orb q x = 2 * q + 2 + 2 * ((x + 2 - 6 * q) / 2) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_left (show x + 4 < 8 * q by omega), ite_eq_right (show ¬ ((x + 2 - 6 * q) % 2 = 0) by omega)]

private lemma f0Orb_c8 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 4) (h2 : x + 3 < 8 * q) :
    f0Orb q x = (2 * q - 1) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_left (show x + 3 < 8 * q by omega)]

private lemma f0Orb_c9 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 3) (h2 : x + 2 < 8 * q) :
    f0Orb q x = (8 * q - 2) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_right (show ¬ (x + 3 < 8 * q) by omega), ite_eq_left (show x + 2 < 8 * q by omega)]

private lemma f0Orb_c10 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 2) (h2 : x + 1 < 8 * q) :
    f0Orb q x = (8 * q - 3) := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_right (show ¬ (x + 3 < 8 * q) by omega), ite_eq_right (show ¬ (x + 2 < 8 * q) by omega), ite_eq_left (show x + 1 < 8 * q by omega)]

private lemma f0Orb_c11 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 1) (h2 : x < 8 * q) :
    f0Orb q x = 2 * q := by
  unfold f0Orb
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x + 2 < 4 * q) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_right (show ¬ (x + 3 < 8 * q) by omega), ite_eq_right (show ¬ (x + 2 < 8 * q) by omega), ite_eq_right (show ¬ (x + 1 < 8 * q) by omega)]

private lemma f0On_c0_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 0 ≤ x) (h2 : x + 1 < 2 * q)
    (h3 : (x) % 2 = 0) :
    f0On q x = 2 * ((x) / 2) := by
  unfold f0On
  rw [ite_eq_left (show x + 1 < 2 * q by omega), ite_eq_left h3]

private lemma f0On_c0_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 0 ≤ x) (h2 : x + 1 < 2 * q)
    (h3 : (x) % 2 = 1) :
    f0On q x = 2 * q + 2 * ((x) / 2) := by
  unfold f0On
  rw [ite_eq_left (show x + 1 < 2 * q by omega), ite_eq_right (show ¬ ((x) % 2 = 0) by omega)]

private lemma f0On_c1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x + 1) (h2 : x < 2 * q) :
    f0On q x = (8 * q - 4) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_left (show x < 2 * q by omega)]

private lemma f0On_c2 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x) (h2 : x < 2 * q + 1) :
    f0On q x = (8 * q - 1) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_left (show x < 2 * q + 1 by omega)]

private lemma f0On_c3 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 1 ≤ x) (h2 : x < 2 * q + 2) :
    f0On q x = 4 * q := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_left (show x < 2 * q + 2 by omega)]

private lemma f0On_c4 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 2 ≤ x) (h2 : x < 2 * q + 3) :
    f0On q x = (6 * q - 1) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_left (show x < 2 * q + 3 by omega)]

private lemma f0On_c5_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 3 ≤ x) (h2 : x + 1 < 4 * q)
    (h3 : (x - (2 * q + 3)) % 2 = 0) :
    f0On q x = 4 * q + 2 + 2 * ((x - (2 * q + 3)) / 2) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_left (show x + 1 < 4 * q by omega), ite_eq_left h3]

private lemma f0On_c5_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 3 ≤ x) (h2 : x + 1 < 4 * q)
    (h3 : (x - (2 * q + 3)) % 2 = 1) :
    f0On q x = 6 * q + 1 + 2 * ((x - (2 * q + 3)) / 2) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_left (show x + 1 < 4 * q by omega), ite_eq_right (show ¬ ((x - (2 * q + 3)) % 2 = 0) by omega)]

private lemma f0On_c6_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x + 1) (h2 : x + 2 < 6 * q)
    (h3 : (x + 1 - 4 * q) % 2 = 0) :
    f0On q x = (2 * q + 2 * ((x + 1 - 4 * q) / 2) - 1) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_left (show x + 2 < 6 * q by omega), ite_eq_left h3]

private lemma f0On_c6_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x + 1) (h2 : x + 2 < 6 * q)
    (h3 : (x + 1 - 4 * q) % 2 = 1) :
    f0On q x = 1 + 2 * ((x + 1 - 4 * q) / 2) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_left (show x + 2 < 6 * q by omega), ite_eq_right (show ¬ ((x + 1 - 4 * q) % 2 = 0) by omega)]

private lemma f0On_c7_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 2) (h2 : x + 4 < 8 * q)
    (h3 : (x + 2 - 6 * q) % 2 = 0) :
    f0On q x = (6 * q + 2 * ((x + 2 - 6 * q) / 2) - 2) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_left (show x + 4 < 8 * q by omega), ite_eq_left h3]

private lemma f0On_c7_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q ≤ x + 2) (h2 : x + 4 < 8 * q)
    (h3 : (x + 2 - 6 * q) % 2 = 1) :
    f0On q x = 4 * q + 1 + 2 * ((x + 2 - 6 * q) / 2) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_left (show x + 4 < 8 * q by omega), ite_eq_right (show ¬ ((x + 2 - 6 * q) % 2 = 0) by omega)]

private lemma f0On_c8 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 4) (h2 : x + 3 < 8 * q) :
    f0On q x = (4 * q - 2) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_left (show x + 3 < 8 * q by omega)]

private lemma f0On_c9 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 3) (h2 : x + 2 < 8 * q) :
    f0On q x = (8 * q - 2) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_right (show ¬ (x + 3 < 8 * q) by omega), ite_eq_left (show x + 2 < 8 * q by omega)]

private lemma f0On_c10 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 2) (h2 : x + 1 < 8 * q) :
    f0On q x = (8 * q - 3) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_right (show ¬ (x + 3 < 8 * q) by omega), ite_eq_right (show ¬ (x + 2 < 8 * q) by omega), ite_eq_left (show x + 1 < 8 * q by omega)]

private lemma f0On_c11 (q x : ℕ) (hq : 5 ≤ q) (h1 : 8 * q ≤ x + 1) (h2 : x < 8 * q) :
    f0On q x = (4 * q - 1) := by
  unfold f0On
  rw [ite_eq_right (show ¬ (x + 1 < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x + 2 < 6 * q) by omega), ite_eq_right (show ¬ (x + 4 < 8 * q) by omega), ite_eq_right (show ¬ (x + 3 < 8 * q) by omega), ite_eq_right (show ¬ (x + 2 < 8 * q) by omega), ite_eq_right (show ¬ (x + 1 < 8 * q) by omega)]

private lemma f0Wn_c0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 0 ≤ x) (h2 : x < 1) :
    f0Wn q x = 0 := by
  unfold f0Wn
  rw [ite_eq_left (show x < 1 by omega)]

private lemma f0Wn_c1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 1 ≤ x) (h2 : x < 2) :
    f0Wn q x = 0 := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_left (show x < 2 by omega)]

private lemma f0Wn_c2 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 ≤ x) (h2 : x < 3) :
    f0Wn q x = 4 * q := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_left (show x < 3 by omega)]

private lemma f0Wn_c3 (q x : ℕ) (hq : 5 ≤ q) (h1 : 3 ≤ x) (h2 : x < 4) :
    f0Wn q x = 2 := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_left (show x < 4 by omega)]

private lemma f0Wn_c4_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 ≤ x) (h2 : x < 2 * q)
    (h3 : (x - 4) % 2 = 0) :
    f0Wn q x = 4 * q + 2 + 2 * ((x - 4) / 2) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_left (show x < 2 * q by omega), ite_eq_left h3]

private lemma f0Wn_c4_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 ≤ x) (h2 : x < 2 * q)
    (h3 : (x - 4) % 2 = 1) :
    f0Wn q x = 4 + 2 * ((x - 4) / 2) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_left (show x < 2 * q by omega), ite_eq_right (show ¬ ((x - 4) % 2 = 0) by omega)]

private lemma f0Wn_c5 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q ≤ x) (h2 : x < 2 * q + 1) :
    f0Wn q x = (8 * q - 1) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_left (show x < 2 * q + 1 by omega)]

private lemma f0Wn_c6 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 1 ≤ x) (h2 : x < 2 * q + 2) :
    f0Wn q x = 2 * q + 1 := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_left (show x < 2 * q + 2 by omega)]

private lemma f0Wn_c7 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 2 ≤ x) (h2 : x < 2 * q + 3) :
    f0Wn q x = (6 * q - 1) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_left (show x < 2 * q + 3 by omega)]

private lemma f0Wn_c8 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 3 ≤ x) (h2 : x < 2 * q + 4) :
    f0Wn q x = 2 * q + 3 := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_left (show x < 2 * q + 4 by omega)]

private lemma f0Wn_c9_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 4 ≤ x) (h2 : x + 1 < 4 * q)
    (h3 : (x - (2 * q + 4)) % 2 = 0) :
    f0Wn q x = 6 * q + 1 + 2 * ((x - (2 * q + 4)) / 2) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_left (show x + 1 < 4 * q by omega), ite_eq_left h3]

private lemma f0Wn_c9_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 2 * q + 4 ≤ x) (h2 : x + 1 < 4 * q)
    (h3 : (x - (2 * q + 4)) % 2 = 1) :
    f0Wn q x = 2 * q + 5 + 2 * ((x - (2 * q + 4)) / 2) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_left (show x + 1 < 4 * q by omega), ite_eq_right (show ¬ ((x - (2 * q + 4)) % 2 = 0) by omega)]

private lemma f0Wn_c10 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x + 1) (h2 : x < 4 * q) :
    f0Wn q x = (8 * q - 2) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_left (show x < 4 * q by omega)]

private lemma f0Wn_c11 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q ≤ x) (h2 : x < 4 * q + 1) :
    f0Wn q x = (2 * q - 1) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_left (show x < 4 * q + 1 by omega)]

private lemma f0Wn_c12 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 1 ≤ x) (h2 : x < 4 * q + 2) :
    f0Wn q x = (8 * q - 4) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_left (show x < 4 * q + 2 by omega)]

private lemma f0Wn_c13 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 2 ≤ x) (h2 : x < 4 * q + 3) :
    f0Wn q x = (6 * q - 3) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_left (show x < 4 * q + 3 by omega)]

private lemma f0Wn_c14 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 3 ≤ x) (h2 : x < 4 * q + 4) :
    f0Wn q x = (8 * q - 6) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x < 4 * q + 3) by omega), ite_eq_left (show x < 4 * q + 4 by omega)]

private lemma f0Wn_c15_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 4 ≤ x) (h2 : x < 6 * q + 1)
    (h3 : (x - (4 * q + 4)) % 2 = 0) :
    f0Wn q x = (4 * q - (4 + 2 * ((x - (4 * q + 4)) / 2))) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x < 4 * q + 3) by omega), ite_eq_right (show ¬ (x < 4 * q + 4) by omega), ite_eq_left (show x < 6 * q + 1 by omega), ite_eq_left h3]

private lemma f0Wn_c15_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 4 * q + 4 ≤ x) (h2 : x < 6 * q + 1)
    (h3 : (x - (4 * q + 4)) % 2 = 1) :
    f0Wn q x = (8 * q - (8 + 2 * ((x - (4 * q + 4)) / 2))) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x < 4 * q + 3) by omega), ite_eq_right (show ¬ (x < 4 * q + 4) by omega), ite_eq_left (show x < 6 * q + 1 by omega), ite_eq_right (show ¬ ((x - (4 * q + 4)) % 2 = 0) by omega)]

private lemma f0Wn_c16 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q + 1 ≤ x) (h2 : x < 6 * q + 2) :
    f0Wn q x = (4 * q - 2) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x < 4 * q + 3) by omega), ite_eq_right (show ¬ (x < 4 * q + 4) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_left (show x < 6 * q + 2 by omega)]

private lemma f0Wn_c17 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q + 2 ≤ x) (h2 : x < 6 * q + 3) :
    f0Wn q x = (2 * q - 3) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x < 4 * q + 3) by omega), ite_eq_right (show ¬ (x < 4 * q + 4) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_right (show ¬ (x < 6 * q + 2) by omega), ite_eq_left (show x < 6 * q + 3 by omega)]

private lemma f0Wn_c18 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q + 3 ≤ x) (h2 : x < 6 * q + 4) :
    f0Wn q x = (6 * q - 5) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x < 4 * q + 3) by omega), ite_eq_right (show ¬ (x < 4 * q + 4) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_right (show ¬ (x < 6 * q + 2) by omega), ite_eq_right (show ¬ (x < 6 * q + 3) by omega), ite_eq_left (show x < 6 * q + 4 by omega)]

private lemma f0Wn_c19 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q + 4 ≤ x) (h2 : x < 6 * q + 5) :
    f0Wn q x = (2 * q - 5) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x < 4 * q + 3) by omega), ite_eq_right (show ¬ (x < 4 * q + 4) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_right (show ¬ (x < 6 * q + 2) by omega), ite_eq_right (show ¬ (x < 6 * q + 3) by omega), ite_eq_right (show ¬ (x < 6 * q + 4) by omega), ite_eq_left (show x < 6 * q + 5 by omega)]

private lemma f0Wn_c20_0 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q + 5 ≤ x) (h2 : x < 8 * q)
    (h3 : (x - (6 * q + 5)) % 2 = 0) :
    f0Wn q x = (6 * q - (7 + 2 * ((x - (6 * q + 5)) / 2))) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x < 4 * q + 3) by omega), ite_eq_right (show ¬ (x < 4 * q + 4) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_right (show ¬ (x < 6 * q + 2) by omega), ite_eq_right (show ¬ (x < 6 * q + 3) by omega), ite_eq_right (show ¬ (x < 6 * q + 4) by omega), ite_eq_right (show ¬ (x < 6 * q + 5) by omega), ite_eq_left h3]

private lemma f0Wn_c20_1 (q x : ℕ) (hq : 5 ≤ q) (h1 : 6 * q + 5 ≤ x) (h2 : x < 8 * q)
    (h3 : (x - (6 * q + 5)) % 2 = 1) :
    f0Wn q x = (2 * q - (7 + 2 * ((x - (6 * q + 5)) / 2))) := by
  unfold f0Wn
  rw [ite_eq_right (show ¬ (x < 1) by omega), ite_eq_right (show ¬ (x < 2) by omega), ite_eq_right (show ¬ (x < 3) by omega), ite_eq_right (show ¬ (x < 4) by omega), ite_eq_right (show ¬ (x < 2 * q) by omega), ite_eq_right (show ¬ (x < 2 * q + 1) by omega), ite_eq_right (show ¬ (x < 2 * q + 2) by omega), ite_eq_right (show ¬ (x < 2 * q + 3) by omega), ite_eq_right (show ¬ (x < 2 * q + 4) by omega), ite_eq_right (show ¬ (x + 1 < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q) by omega), ite_eq_right (show ¬ (x < 4 * q + 1) by omega), ite_eq_right (show ¬ (x < 4 * q + 2) by omega), ite_eq_right (show ¬ (x < 4 * q + 3) by omega), ite_eq_right (show ¬ (x < 4 * q + 4) by omega), ite_eq_right (show ¬ (x < 6 * q + 1) by omega), ite_eq_right (show ¬ (x < 6 * q + 2) by omega), ite_eq_right (show ¬ (x < 6 * q + 3) by omega), ite_eq_right (show ¬ (x < 6 * q + 4) by omega), ite_eq_right (show ¬ (x < 6 * q + 5) by omega), ite_eq_right (show ¬ ((x - (6 * q + 5)) % 2 = 0) by omega)]

private lemma f0Pn_lt (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) :
    f0Pn q n < 8 * q := by
  rcases Nat.lt_or_ge n (1) with c0 | c0
  · rw [f0Pn_c0 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q) with c1 | c1
  · rcases Nat.mod_two_eq_zero_or_one ((n - 1)) with p | p
    · rw [f0Pn_c1_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Pn_c1_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c2 | c2
  · rcases Nat.mod_two_eq_zero_or_one ((n - 2 * q)) with p | p
    · rw [f0Pn_c2_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Pn_c2_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 2)) with c3 | c3
  · rcases Nat.mod_two_eq_zero_or_one ((n + 1 - 4 * q)) with p | p
    · rw [f0Pn_c3_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Pn_c3_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.mod_two_eq_zero_or_one ((n + 2 - 6 * q)) with p | p
  · rw [f0Pn_c4_0 q n hq (by omega) (by omega) (by omega)] <;> omega
  · rw [f0Pn_c4_1 q n hq (by omega) (by omega) (by omega)] <;> omega

private lemma f0Posn_lt (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) :
    f0Posn q n < 8 * q := by
  rcases Nat.lt_or_ge n (1) with c0 | c0
  · rw [f0Posn_c0 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2) with c1 | c1
  · rw [f0Posn_c1 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (3) with c2 | c2
  · rw [f0Posn_c2 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4) with c3 | c3
  · rw [f0Posn_c3 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (q + 1) with c4 | c4
  · rcases Nat.mod_two_eq_zero_or_one ((n - 4)) with p | p
    · rw [f0Posn_c4_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c4_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 2) with c5 | c5
  · rcases Nat.mod_two_eq_zero_or_one ((n - (q + 1))) with p | p
    · rw [f0Posn_c5_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c5_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (3 * q + 1) with c6 | c6
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 2))) with p | p
    · rw [f0Posn_c6_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c6_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q) with c7 | c7
  · rcases Nat.mod_two_eq_zero_or_one ((n - (3 * q + 1))) with p | p
    · rw [f0Posn_c7_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c7_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (5 * q) with c8 | c8
  · rcases Nat.mod_two_eq_zero_or_one ((n - 4 * q)) with p | p
    · rw [f0Posn_c8_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c8_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q) with c9 | c9
  · rcases Nat.mod_two_eq_zero_or_one ((n - 5 * q)) with p | p
    · rw [f0Posn_c9_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c9_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (7 * q + 1) with c10 | c10
  · rcases Nat.mod_two_eq_zero_or_one ((n - 6 * q)) with p | p
    · rw [f0Posn_c10_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c10_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.mod_two_eq_zero_or_one ((n - (7 * q + 1))) with p | p
  · rw [f0Posn_c11_0 q n hq (by omega) (by omega) (by omega)] <;> omega
  · rw [f0Posn_c11_1 q n hq (by omega) (by omega) (by omega)] <;> omega

private lemma f0Dn_lt (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) :
    f0Dn q n < 8 * q := by
  rcases Nat.lt_or_ge n ((2 * q - 1)) with c0 | c0
  · rcases Nat.mod_two_eq_zero_or_one ((n)) with p | p
    · rw [f0Dn_c0_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Dn_c0_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q) with c1 | c1
  · rw [f0Dn_c1 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 1) with c2 | c2
  · rw [f0Dn_c2 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 2) with c3 | c3
  · rw [f0Dn_c3 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 3) with c4 | c4
  · rw [f0Dn_c4 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 2)) with c5 | c5
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 3))) with p | p
    · rw [f0Dn_c5_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Dn_c5_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c6 | c6
  · rw [f0Dn_c6 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q) with c7 | c7
  · rw [f0Dn_c7 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 1) with c8 | c8
  · rw [f0Dn_c8 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 2) with c9 | c9
  · rw [f0Dn_c9 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 3)) with c10 | c10
  · rcases Nat.mod_two_eq_zero_or_one ((n - (4 * q + 2))) with p | p
    · rw [f0Dn_c10_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Dn_c10_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 2)) with c11 | c11
  · rw [f0Dn_c11 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 1)) with c12 | c12
  · rw [f0Dn_c12 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q) with c13 | c13
  · rw [f0Dn_c13 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 1) with c14 | c14
  · rw [f0Dn_c14 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 1)) with c15 | c15
  · rcases Nat.mod_two_eq_zero_or_one ((n - (6 * q + 1))) with p | p
    · rw [f0Dn_c15_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Dn_c15_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rw [f0Dn_c16 q n hq (by omega) (by omega)] <;> omega

private lemma f0Mun_lt (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) :
    f0Mun q n < 8 * q := by
  rcases Nat.lt_or_ge n ((2 * q - 2)) with c0 | c0
  · rcases Nat.mod_two_eq_zero_or_one ((n)) with p | p
    · rw [f0Mun_c0_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c0_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((2 * q - 1)) with c1 | c1
  · rw [f0Mun_c1 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q) with c2 | c2
  · rw [f0Mun_c2 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 1) with c3 | c3
  · rw [f0Mun_c3 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 2) with c4 | c4
  · rw [f0Mun_c4 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 2)) with c5 | c5
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 2))) with p | p
    · rw [f0Mun_c5_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c5_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c6 | c6
  · rw [f0Mun_c6 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q) with c7 | c7
  · rw [f0Mun_c7 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 1) with c8 | c8
  · rw [f0Mun_c8 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 2) with c9 | c9
  · rw [f0Mun_c9 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 3)) with c10 | c10
  · rcases Nat.mod_two_eq_zero_or_one ((n - (4 * q + 2))) with p | p
    · rw [f0Mun_c10_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c10_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 2)) with c11 | c11
  · rw [f0Mun_c11 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 1)) with c12 | c12
  · rw [f0Mun_c12 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q) with c13 | c13
  · rw [f0Mun_c13 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 1) with c14 | c14
  · rw [f0Mun_c14 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 5)) with c15 | c15
  · rcases Nat.mod_two_eq_zero_or_one ((n - (6 * q + 1))) with p | p
    · rw [f0Mun_c15_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c15_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 4)) with c16 | c16
  · rw [f0Mun_c16 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 3)) with c17 | c17
  · rw [f0Mun_c17 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 2)) with c18 | c18
  · rw [f0Mun_c18 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 1)) with c19 | c19
  · rw [f0Mun_c19 q n hq (by omega) (by omega)] <;> omega
  rw [f0Mun_c20 q n hq (by omega) (by omega)] <;> omega

private lemma f0Orb_lt (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) :
    f0Orb q n < 8 * q := by
  rcases Nat.lt_or_ge n ((2 * q - 1)) with c0 | c0
  · rcases Nat.mod_two_eq_zero_or_one ((n)) with p | p
    · rw [f0Orb_c0_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Orb_c0_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 2)) with c1 | c1
  · rcases Nat.mod_two_eq_zero_or_one ((n + 1 - 2 * q)) with p | p
    · rw [f0Orb_c1_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Orb_c1_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c2 | c2
  · rw [f0Orb_c2 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q) with c3 | c3
  · rw [f0Orb_c3 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 1) with c4 | c4
  · rw [f0Orb_c4 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 2) with c5 | c5
  · rw [f0Orb_c5 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 2)) with c6 | c6
  · rcases Nat.mod_two_eq_zero_or_one ((n - (4 * q + 2))) with p | p
    · rw [f0Orb_c6_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Orb_c6_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 4)) with c7 | c7
  · rcases Nat.mod_two_eq_zero_or_one ((n + 2 - 6 * q)) with p | p
    · rw [f0Orb_c7_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Orb_c7_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 3)) with c8 | c8
  · rw [f0Orb_c8 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 2)) with c9 | c9
  · rw [f0Orb_c9 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 1)) with c10 | c10
  · rw [f0Orb_c10 q n hq (by omega) (by omega)] <;> omega
  rw [f0Orb_c11 q n hq (by omega) (by omega)] <;> omega

private lemma f0On_lt (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) :
    f0On q n < 8 * q := by
  rcases Nat.lt_or_ge n ((2 * q - 1)) with c0 | c0
  · rcases Nat.mod_two_eq_zero_or_one ((n)) with p | p
    · rw [f0On_c0_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0On_c0_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q) with c1 | c1
  · rw [f0On_c1 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 1) with c2 | c2
  · rw [f0On_c2 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 2) with c3 | c3
  · rw [f0On_c3 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 3) with c4 | c4
  · rw [f0On_c4 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c5 | c5
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 3))) with p | p
    · rw [f0On_c5_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0On_c5_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 2)) with c6 | c6
  · rcases Nat.mod_two_eq_zero_or_one ((n + 1 - 4 * q)) with p | p
    · rw [f0On_c6_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0On_c6_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 4)) with c7 | c7
  · rcases Nat.mod_two_eq_zero_or_one ((n + 2 - 6 * q)) with p | p
    · rw [f0On_c7_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0On_c7_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 3)) with c8 | c8
  · rw [f0On_c8 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 2)) with c9 | c9
  · rw [f0On_c9 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 1)) with c10 | c10
  · rw [f0On_c10 q n hq (by omega) (by omega)] <;> omega
  rw [f0On_c11 q n hq (by omega) (by omega)] <;> omega

private lemma f0Wn_lt (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) :
    f0Wn q n < 8 * q := by
  rcases Nat.lt_or_ge n (1) with c0 | c0
  · rw [f0Wn_c0 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2) with c1 | c1
  · rw [f0Wn_c1 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (3) with c2 | c2
  · rw [f0Wn_c2 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4) with c3 | c3
  · rw [f0Wn_c3 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q) with c4 | c4
  · rcases Nat.mod_two_eq_zero_or_one ((n - 4)) with p | p
    · rw [f0Wn_c4_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Wn_c4_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 1) with c5 | c5
  · rw [f0Wn_c5 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 2) with c6 | c6
  · rw [f0Wn_c6 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 3) with c7 | c7
  · rw [f0Wn_c7 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 4) with c8 | c8
  · rw [f0Wn_c8 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c9 | c9
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 4))) with p | p
    · rw [f0Wn_c9_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Wn_c9_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q) with c10 | c10
  · rw [f0Wn_c10 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 1) with c11 | c11
  · rw [f0Wn_c11 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 2) with c12 | c12
  · rw [f0Wn_c12 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 3) with c13 | c13
  · rw [f0Wn_c13 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 4) with c14 | c14
  · rw [f0Wn_c14 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 1) with c15 | c15
  · rcases Nat.mod_two_eq_zero_or_one ((n - (4 * q + 4))) with p | p
    · rw [f0Wn_c15_0 q n hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Wn_c15_1 q n hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 2) with c16 | c16
  · rw [f0Wn_c16 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 3) with c17 | c17
  · rw [f0Wn_c17 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 4) with c18 | c18
  · rw [f0Wn_c18 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 5) with c19 | c19
  · rw [f0Wn_c19 q n hq (by omega) (by omega)] <;> omega
  rcases Nat.mod_two_eq_zero_or_one ((n - (6 * q + 5))) with p | p
  · rw [f0Wn_c20_0 q n hq (by omega) (by omega) (by omega)] <;> omega
  · rw [f0Wn_c20_1 q n hq (by omega) (by omega) (by omega)] <;> omega

private lemma f0_P_Posn (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) :
    f0Pn q (f0Posn q n) = n := by
  rcases Nat.lt_or_ge n (1) with c0 | c0
  · rw [f0Posn_c0 q n hq (by omega) (by omega), f0Pn_c0 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2) with c1 | c1
  · rw [f0Posn_c1 q n hq (by omega) (by omega), f0Pn_c1_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (3) with c2 | c2
  · rw [f0Posn_c2 q n hq (by omega) (by omega), f0Pn_c1_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4) with c3 | c3
  · rw [f0Posn_c3 q n hq (by omega) (by omega), f0Pn_c1_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (q + 1) with c4 | c4
  · rcases Nat.mod_two_eq_zero_or_one ((n - 4)) with p | p
    · rw [f0Posn_c4_0 q n hq (by omega) (by omega) (by omega), f0Pn_c1_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c4_1 q n hq (by omega) (by omega) (by omega), f0Pn_c1_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 2) with c5 | c5
  · rcases Nat.mod_two_eq_zero_or_one ((n - (q + 1))) with p | p
    · rw [f0Posn_c5_0 q n hq (by omega) (by omega) (by omega), f0Pn_c4_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c5_1 q n hq (by omega) (by omega) (by omega), f0Pn_c4_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (3 * q + 1) with c6 | c6
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 2))) with p | p
    · rw [f0Posn_c6_0 q n hq (by omega) (by omega) (by omega), f0Pn_c2_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c6_1 q n hq (by omega) (by omega) (by omega), f0Pn_c2_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q) with c7 | c7
  · rcases Nat.mod_two_eq_zero_or_one ((n - (3 * q + 1))) with p | p
    · rw [f0Posn_c7_0 q n hq (by omega) (by omega) (by omega), f0Pn_c3_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c7_1 q n hq (by omega) (by omega) (by omega), f0Pn_c3_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (5 * q) with c8 | c8
  · rcases Nat.mod_two_eq_zero_or_one ((n - 4 * q)) with p | p
    · rw [f0Posn_c8_0 q n hq (by omega) (by omega) (by omega), f0Pn_c3_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c8_1 q n hq (by omega) (by omega) (by omega), f0Pn_c3_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q) with c9 | c9
  · rcases Nat.mod_two_eq_zero_or_one ((n - 5 * q)) with p | p
    · rw [f0Posn_c9_0 q n hq (by omega) (by omega) (by omega), f0Pn_c2_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c9_1 q n hq (by omega) (by omega) (by omega), f0Pn_c2_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (7 * q + 1) with c10 | c10
  · rcases Nat.mod_two_eq_zero_or_one ((n - 6 * q)) with p | p
    · rw [f0Posn_c10_0 q n hq (by omega) (by omega) (by omega), f0Pn_c4_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Posn_c10_1 q n hq (by omega) (by omega) (by omega), f0Pn_c4_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.mod_two_eq_zero_or_one ((n - (7 * q + 1))) with p | p
  · rw [f0Posn_c11_0 q n hq (by omega) (by omega) (by omega), f0Pn_c1_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  · rw [f0Posn_c11_1 q n hq (by omega) (by omega) (by omega), f0Pn_c1_1 q _ hq (by omega) (by omega) (by omega)] <;> omega

private lemma f0_Dspec (q n : ℕ) (hq : 5 ≤ q) (hn : n + 1 < 8 * q) :
    f0Pn q n + f0Dn q n = f0Pn q (n + 1) ∨ f0Pn q n + f0Dn q n = f0Pn q (n + 1) + 8 * q := by
  rcases Nat.lt_or_ge n (1) with c0 | c0
  · rw [f0Pn_c0 q n hq (by omega) (by omega), f0Dn_c0_0 q n hq (by omega) (by omega) (by omega), f0Pn_c1_0 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((2 * q - 1)) with c1 | c1
  · rcases Nat.mod_two_eq_zero_or_one ((n - 1)) with p | p
    · rw [f0Pn_c1_0 q n hq (by omega) (by omega) (by omega), f0Dn_c0_1 q n hq (by omega) (by omega) (by omega), f0Pn_c1_1 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Pn_c1_1 q n hq (by omega) (by omega) (by omega), f0Dn_c0_0 q n hq (by omega) (by omega) (by omega), f0Pn_c1_0 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q) with c2 | c2
  · rw [f0Pn_c1_0 q n hq (by omega) (by omega) (by omega), f0Dn_c1 q n hq (by omega) (by omega), f0Pn_c2_0 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 1) with c3 | c3
  · rw [f0Pn_c2_0 q n hq (by omega) (by omega) (by omega), f0Dn_c2 q n hq (by omega) (by omega), f0Pn_c2_1 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 2) with c4 | c4
  · rw [f0Pn_c2_1 q n hq (by omega) (by omega) (by omega), f0Dn_c3 q n hq (by omega) (by omega), f0Pn_c2_0 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 3) with c5 | c5
  · rw [f0Pn_c2_0 q n hq (by omega) (by omega) (by omega), f0Dn_c4 q n hq (by omega) (by omega), f0Pn_c2_1 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 2)) with c6 | c6
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 3))) with p | p
    · rw [f0Pn_c2_1 q n hq (by omega) (by omega) (by omega), f0Dn_c5_0 q n hq (by omega) (by omega) (by omega), f0Pn_c2_0 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Pn_c2_0 q n hq (by omega) (by omega) (by omega), f0Dn_c5_1 q n hq (by omega) (by omega) (by omega), f0Pn_c2_1 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c7 | c7
  · rw [f0Pn_c2_0 q n hq (by omega) (by omega) (by omega), f0Dn_c6 q n hq (by omega) (by omega), f0Pn_c3_0 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q) with c8 | c8
  · rw [f0Pn_c3_0 q n hq (by omega) (by omega) (by omega), f0Dn_c7 q n hq (by omega) (by omega), f0Pn_c3_1 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 1) with c9 | c9
  · rw [f0Pn_c3_1 q n hq (by omega) (by omega) (by omega), f0Dn_c8 q n hq (by omega) (by omega), f0Pn_c3_0 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 2) with c10 | c10
  · rw [f0Pn_c3_0 q n hq (by omega) (by omega) (by omega), f0Dn_c9 q n hq (by omega) (by omega), f0Pn_c3_1 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 3)) with c11 | c11
  · rcases Nat.mod_two_eq_zero_or_one ((n - (4 * q + 2))) with p | p
    · rw [f0Pn_c3_1 q n hq (by omega) (by omega) (by omega), f0Dn_c10_0 q n hq (by omega) (by omega) (by omega), f0Pn_c3_0 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Pn_c3_0 q n hq (by omega) (by omega) (by omega), f0Dn_c10_1 q n hq (by omega) (by omega) (by omega), f0Pn_c3_1 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 2)) with c12 | c12
  · rw [f0Pn_c3_0 q n hq (by omega) (by omega) (by omega), f0Dn_c11 q n hq (by omega) (by omega), f0Pn_c4_0 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 1)) with c13 | c13
  · rw [f0Pn_c4_0 q n hq (by omega) (by omega) (by omega), f0Dn_c12 q n hq (by omega) (by omega), f0Pn_c4_1 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q) with c14 | c14
  · rw [f0Pn_c4_1 q n hq (by omega) (by omega) (by omega), f0Dn_c13 q n hq (by omega) (by omega), f0Pn_c4_0 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 1) with c15 | c15
  · rw [f0Pn_c4_0 q n hq (by omega) (by omega) (by omega), f0Dn_c14 q n hq (by omega) (by omega), f0Pn_c4_1 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.mod_two_eq_zero_or_one ((n - (6 * q + 1))) with p | p
  · rw [f0Pn_c4_1 q n hq (by omega) (by omega) (by omega), f0Dn_c15_0 q n hq (by omega) (by omega) (by omega), f0Pn_c4_0 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega
  · rw [f0Pn_c4_0 q n hq (by omega) (by omega) (by omega), f0Dn_c15_1 q n hq (by omega) (by omega) (by omega), f0Pn_c4_1 q (n + 1) hq (by omega) (by omega) (by omega)] <;> omega

private lemma f0_Mu_Mu (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) :
    f0Mun q (f0Mun q n) = n := by
  rcases Nat.lt_or_ge n (2) with c0 | c0
  · rcases Nat.mod_two_eq_zero_or_one ((n)) with p | p
    · rw [f0Mun_c0_0 q n hq (by omega) (by omega) (by omega), f0Mun_c7 q _ hq (by omega) (by omega)] <;> omega
    · rw [f0Mun_c0_1 q n hq (by omega) (by omega) (by omega), f0Mun_c8 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (3) with c1 | c1
  · rw [f0Mun_c0_0 q n hq (by omega) (by omega) (by omega), f0Mun_c9 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4) with c2 | c2
  · rw [f0Mun_c0_1 q n hq (by omega) (by omega) (by omega), f0Mun_c10_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((2 * q - 2)) with c3 | c3
  · rcases Nat.mod_two_eq_zero_or_one ((n - 4)) with p | p
    · rw [f0Mun_c0_0 q n hq (by omega) (by omega) (by omega), f0Mun_c10_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c0_1 q n hq (by omega) (by omega) (by omega), f0Mun_c10_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((2 * q - 1)) with c4 | c4
  · rw [f0Mun_c1 q n hq (by omega) (by omega), f0Mun_c6 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q) with c5 | c5
  · rw [f0Mun_c2 q n hq (by omega) (by omega), f0Mun_c18 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 1) with c6 | c6
  · rw [f0Mun_c3 q n hq (by omega) (by omega), f0Mun_c20 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 2) with c7 | c7
  · rw [f0Mun_c4 q n hq (by omega) (by omega), f0Mun_c12 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 4) with c8 | c8
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 2))) with p | p
    · rw [f0Mun_c5_0 q n hq (by omega) (by omega) (by omega), f0Mun_c13 q _ hq (by omega) (by omega)] <;> omega
    · rw [f0Mun_c5_1 q n hq (by omega) (by omega) (by omega), f0Mun_c14 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 5) with c9 | c9
  · rw [f0Mun_c5_0 q n hq (by omega) (by omega) (by omega), f0Mun_c15_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 2)) with c10 | c10
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 5))) with p | p
    · rw [f0Mun_c5_1 q n hq (by omega) (by omega) (by omega), f0Mun_c15_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c5_0 q n hq (by omega) (by omega) (by omega), f0Mun_c15_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c11 | c11
  · rw [f0Mun_c6 q n hq (by omega) (by omega), f0Mun_c1 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q) with c12 | c12
  · rw [f0Mun_c7 q n hq (by omega) (by omega), f0Mun_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 1) with c13 | c13
  · rw [f0Mun_c8 q n hq (by omega) (by omega), f0Mun_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 2) with c14 | c14
  · rw [f0Mun_c9 q n hq (by omega) (by omega), f0Mun_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 3)) with c15 | c15
  · rcases Nat.mod_two_eq_zero_or_one ((n - (4 * q + 2))) with p | p
    · rw [f0Mun_c10_0 q n hq (by omega) (by omega) (by omega), f0Mun_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c10_1 q n hq (by omega) (by omega) (by omega), f0Mun_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 2)) with c16 | c16
  · rw [f0Mun_c11 q n hq (by omega) (by omega), f0Mun_c16 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 1)) with c17 | c17
  · rw [f0Mun_c12 q n hq (by omega) (by omega), f0Mun_c4 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q) with c18 | c18
  · rw [f0Mun_c13 q n hq (by omega) (by omega), f0Mun_c5_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 1) with c19 | c19
  · rw [f0Mun_c14 q n hq (by omega) (by omega), f0Mun_c5_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 5)) with c20 | c20
  · rcases Nat.mod_two_eq_zero_or_one ((n - (6 * q + 1))) with p | p
    · rw [f0Mun_c15_0 q n hq (by omega) (by omega) (by omega), f0Mun_c5_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c15_1 q n hq (by omega) (by omega) (by omega), f0Mun_c5_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 4)) with c21 | c21
  · rw [f0Mun_c16 q n hq (by omega) (by omega), f0Mun_c11 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 3)) with c22 | c22
  · rw [f0Mun_c17 q n hq (by omega) (by omega), f0Mun_c19 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 2)) with c23 | c23
  · rw [f0Mun_c18 q n hq (by omega) (by omega), f0Mun_c2 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 1)) with c24 | c24
  · rw [f0Mun_c19 q n hq (by omega) (by omega), f0Mun_c17 q _ hq (by omega) (by omega)] <;> omega
  rw [f0Mun_c20 q n hq (by omega) (by omega), f0Mun_c3 q _ hq (by omega) (by omega)] <;> omega

private lemma f0_D_Mu (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) :
    f0Dn q (f0Mun q n) + f0Dn q n = 8 * q := by
  rcases Nat.lt_or_ge n (2) with c0 | c0
  · rcases Nat.mod_two_eq_zero_or_one ((n)) with p | p
    · rw [f0Mun_c0_0 q n hq (by omega) (by omega) (by omega), f0Dn_c0_0 q n hq (by omega) (by omega) (by omega), f0Dn_c7 q _ hq (by omega) (by omega)] <;> omega
    · rw [f0Mun_c0_1 q n hq (by omega) (by omega) (by omega), f0Dn_c0_1 q n hq (by omega) (by omega) (by omega), f0Dn_c8 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (3) with c1 | c1
  · rw [f0Mun_c0_0 q n hq (by omega) (by omega) (by omega), f0Dn_c0_0 q n hq (by omega) (by omega) (by omega), f0Dn_c9 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4) with c2 | c2
  · rw [f0Mun_c0_1 q n hq (by omega) (by omega) (by omega), f0Dn_c0_1 q n hq (by omega) (by omega) (by omega), f0Dn_c10_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((2 * q - 2)) with c3 | c3
  · rcases Nat.mod_two_eq_zero_or_one ((n - 4)) with p | p
    · rw [f0Mun_c0_0 q n hq (by omega) (by omega) (by omega), f0Dn_c0_0 q n hq (by omega) (by omega) (by omega), f0Dn_c10_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c0_1 q n hq (by omega) (by omega) (by omega), f0Dn_c0_1 q n hq (by omega) (by omega) (by omega), f0Dn_c10_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((2 * q - 1)) with c4 | c4
  · rw [f0Mun_c1 q n hq (by omega) (by omega), f0Dn_c0_0 q n hq (by omega) (by omega) (by omega), f0Dn_c6 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q) with c5 | c5
  · rw [f0Mun_c2 q n hq (by omega) (by omega), f0Dn_c1 q n hq (by omega) (by omega), f0Dn_c15_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 1) with c6 | c6
  · rw [f0Mun_c3 q n hq (by omega) (by omega), f0Dn_c2 q n hq (by omega) (by omega), f0Dn_c16 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 2) with c7 | c7
  · rw [f0Mun_c4 q n hq (by omega) (by omega), f0Dn_c3 q n hq (by omega) (by omega), f0Dn_c12 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 3) with c8 | c8
  · rw [f0Mun_c5_0 q n hq (by omega) (by omega) (by omega), f0Dn_c4 q n hq (by omega) (by omega), f0Dn_c13 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 5) with c9 | c9
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 3))) with p | p
    · rw [f0Mun_c5_1 q n hq (by omega) (by omega) (by omega), f0Dn_c5_0 q n hq (by omega) (by omega) (by omega), f0Dn_c14 q _ hq (by omega) (by omega)] <;> omega
    · rw [f0Mun_c5_0 q n hq (by omega) (by omega) (by omega), f0Dn_c5_1 q n hq (by omega) (by omega) (by omega), f0Dn_c15_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 2)) with c10 | c10
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 5))) with p | p
    · rw [f0Mun_c5_1 q n hq (by omega) (by omega) (by omega), f0Dn_c5_0 q n hq (by omega) (by omega) (by omega), f0Dn_c15_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c5_0 q n hq (by omega) (by omega) (by omega), f0Dn_c5_1 q n hq (by omega) (by omega) (by omega), f0Dn_c15_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c11 | c11
  · rw [f0Mun_c6 q n hq (by omega) (by omega), f0Dn_c6 q n hq (by omega) (by omega), f0Dn_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q) with c12 | c12
  · rw [f0Mun_c7 q n hq (by omega) (by omega), f0Dn_c7 q n hq (by omega) (by omega), f0Dn_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 1) with c13 | c13
  · rw [f0Mun_c8 q n hq (by omega) (by omega), f0Dn_c8 q n hq (by omega) (by omega), f0Dn_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 2) with c14 | c14
  · rw [f0Mun_c9 q n hq (by omega) (by omega), f0Dn_c9 q n hq (by omega) (by omega), f0Dn_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 3)) with c15 | c15
  · rcases Nat.mod_two_eq_zero_or_one ((n - (4 * q + 2))) with p | p
    · rw [f0Mun_c10_0 q n hq (by omega) (by omega) (by omega), f0Dn_c10_0 q n hq (by omega) (by omega) (by omega), f0Dn_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c10_1 q n hq (by omega) (by omega) (by omega), f0Dn_c10_1 q n hq (by omega) (by omega) (by omega), f0Dn_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 2)) with c16 | c16
  · rw [f0Mun_c11 q n hq (by omega) (by omega), f0Dn_c11 q n hq (by omega) (by omega), f0Dn_c15_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 1)) with c17 | c17
  · rw [f0Mun_c12 q n hq (by omega) (by omega), f0Dn_c12 q n hq (by omega) (by omega), f0Dn_c3 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q) with c18 | c18
  · rw [f0Mun_c13 q n hq (by omega) (by omega), f0Dn_c13 q n hq (by omega) (by omega), f0Dn_c4 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 1) with c19 | c19
  · rw [f0Mun_c14 q n hq (by omega) (by omega), f0Dn_c14 q n hq (by omega) (by omega), f0Dn_c5_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 5)) with c20 | c20
  · rcases Nat.mod_two_eq_zero_or_one ((n - (6 * q + 1))) with p | p
    · rw [f0Mun_c15_0 q n hq (by omega) (by omega) (by omega), f0Dn_c15_0 q n hq (by omega) (by omega) (by omega), f0Dn_c5_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Mun_c15_1 q n hq (by omega) (by omega) (by omega), f0Dn_c15_1 q n hq (by omega) (by omega) (by omega), f0Dn_c5_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 4)) with c21 | c21
  · rw [f0Mun_c16 q n hq (by omega) (by omega), f0Dn_c15_0 q n hq (by omega) (by omega) (by omega), f0Dn_c11 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 3)) with c22 | c22
  · rw [f0Mun_c17 q n hq (by omega) (by omega), f0Dn_c15_1 q n hq (by omega) (by omega) (by omega), f0Dn_c15_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 2)) with c23 | c23
  · rw [f0Mun_c18 q n hq (by omega) (by omega), f0Dn_c15_0 q n hq (by omega) (by omega) (by omega), f0Dn_c1 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 1)) with c24 | c24
  · rw [f0Mun_c19 q n hq (by omega) (by omega), f0Dn_c15_1 q n hq (by omega) (by omega) (by omega), f0Dn_c15_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rw [f0Mun_c20 q n hq (by omega) (by omega), f0Dn_c16 q n hq (by omega) (by omega), f0Dn_c2 q _ hq (by omega) (by omega)] <;> omega

private lemma f0_Mu_Orb (q n : ℕ) (hq : 5 ≤ q) (hn : n + 1 < 8 * q) :
    f0Mun q (f0Orb q n) + 1 = f0Orb q (n + 1) := by
  rcases Nat.lt_or_ge n (3) with c0 | c0
  · rcases Nat.mod_two_eq_zero_or_one ((n)) with p | p
    · rw [f0Orb_c0_0 q n hq (by omega) (by omega) (by omega), f0Orb_c0_1 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Orb_c0_1 q n hq (by omega) (by omega) (by omega), f0Orb_c0_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c8 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((2 * q - 2)) with c1 | c1
  · rcases Nat.mod_two_eq_zero_or_one ((n - 3)) with p | p
    · rw [f0Orb_c0_1 q n hq (by omega) (by omega) (by omega), f0Orb_c0_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c10_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Orb_c0_0 q n hq (by omega) (by omega) (by omega), f0Orb_c0_1 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((2 * q - 1)) with c2 | c2
  · rw [f0Orb_c0_0 q n hq (by omega) (by omega) (by omega), f0Orb_c1_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c1 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 1) with c3 | c3
  · rcases Nat.mod_two_eq_zero_or_one ((n + 1 - 2 * q)) with p | p
    · rw [f0Orb_c1_0 q n hq (by omega) (by omega) (by omega), f0Orb_c1_1 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c7 q _ hq (by omega) (by omega)] <;> omega
    · rw [f0Orb_c1_1 q n hq (by omega) (by omega) (by omega), f0Orb_c1_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 3) with c4 | c4
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 1))) with p | p
    · rw [f0Orb_c1_0 q n hq (by omega) (by omega) (by omega), f0Orb_c1_1 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c9 q _ hq (by omega) (by omega)] <;> omega
    · rw [f0Orb_c1_1 q n hq (by omega) (by omega) (by omega), f0Orb_c1_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 3)) with c5 | c5
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 3))) with p | p
    · rw [f0Orb_c1_0 q n hq (by omega) (by omega) (by omega), f0Orb_c1_1 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c10_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Orb_c1_1 q n hq (by omega) (by omega) (by omega), f0Orb_c1_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 2)) with c6 | c6
  · rw [f0Orb_c1_0 q n hq (by omega) (by omega) (by omega), f0Orb_c2 q (n + 1) hq (by omega) (by omega), f0Mun_c11 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c7 | c7
  · rw [f0Orb_c2 q n hq (by omega) (by omega), f0Orb_c3 q (n + 1) hq (by omega) (by omega), f0Mun_c17 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q) with c8 | c8
  · rw [f0Orb_c3 q n hq (by omega) (by omega), f0Orb_c4 q (n + 1) hq (by omega) (by omega), f0Mun_c20 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 1) with c9 | c9
  · rw [f0Orb_c4 q n hq (by omega) (by omega), f0Orb_c5 q (n + 1) hq (by omega) (by omega), f0Mun_c4 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 2) with c10 | c10
  · rw [f0Orb_c5 q n hq (by omega) (by omega), f0Orb_c6_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c13 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 3)) with c11 | c11
  · rcases Nat.mod_two_eq_zero_or_one ((n - (4 * q + 2))) with p | p
    · rw [f0Orb_c6_0 q n hq (by omega) (by omega) (by omega), f0Orb_c6_1 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c5_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Orb_c6_1 q n hq (by omega) (by omega) (by omega), f0Orb_c6_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c15_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 2)) with c12 | c12
  · rw [f0Orb_c6_1 q n hq (by omega) (by omega) (by omega), f0Orb_c7_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c16 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q) with c13 | c13
  · rcases Nat.mod_two_eq_zero_or_one ((n + 2 - 6 * q)) with p | p
    · rw [f0Orb_c7_0 q n hq (by omega) (by omega) (by omega), f0Orb_c7_1 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c12 q _ hq (by omega) (by omega)] <;> omega
    · rw [f0Orb_c7_1 q n hq (by omega) (by omega) (by omega), f0Orb_c7_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c5_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 2) with c14 | c14
  · rcases Nat.mod_two_eq_zero_or_one ((n - 6 * q)) with p | p
    · rw [f0Orb_c7_0 q n hq (by omega) (by omega) (by omega), f0Orb_c7_1 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c14 q _ hq (by omega) (by omega)] <;> omega
    · rw [f0Orb_c7_1 q n hq (by omega) (by omega) (by omega), f0Orb_c7_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c5_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 5)) with c15 | c15
  · rcases Nat.mod_two_eq_zero_or_one ((n - (6 * q + 2))) with p | p
    · rw [f0Orb_c7_0 q n hq (by omega) (by omega) (by omega), f0Orb_c7_1 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c15_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Orb_c7_1 q n hq (by omega) (by omega) (by omega), f0Orb_c7_0 q (n + 1) hq (by omega) (by omega) (by omega), f0Mun_c5_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 4)) with c16 | c16
  · rw [f0Orb_c7_1 q n hq (by omega) (by omega) (by omega), f0Orb_c8 q (n + 1) hq (by omega) (by omega), f0Mun_c6 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 3)) with c17 | c17
  · rw [f0Orb_c8 q n hq (by omega) (by omega), f0Orb_c9 q (n + 1) hq (by omega) (by omega), f0Mun_c2 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 2)) with c18 | c18
  · rw [f0Orb_c9 q n hq (by omega) (by omega), f0Orb_c10 q (n + 1) hq (by omega) (by omega), f0Mun_c19 q _ hq (by omega) (by omega)] <;> omega
  rw [f0Orb_c10 q n hq (by omega) (by omega), f0Orb_c11 q (n + 1) hq (by omega) (by omega), f0Mun_c18 q _ hq (by omega) (by omega)] <;> omega

private lemma f0_Orb_On (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) :
    f0Orb q (f0On q n) = n := by
  rcases Nat.lt_or_ge n ((2 * q - 1)) with c0 | c0
  · rcases Nat.mod_two_eq_zero_or_one ((n)) with p | p
    · rw [f0On_c0_0 q n hq (by omega) (by omega) (by omega), f0Orb_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0On_c0_1 q n hq (by omega) (by omega) (by omega), f0Orb_c1_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q) with c1 | c1
  · rw [f0On_c1 q n hq (by omega) (by omega), f0Orb_c8 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 1) with c2 | c2
  · rw [f0On_c2 q n hq (by omega) (by omega), f0Orb_c11 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 2) with c3 | c3
  · rw [f0On_c3 q n hq (by omega) (by omega), f0Orb_c4 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 3) with c4 | c4
  · rw [f0On_c4 q n hq (by omega) (by omega), f0Orb_c7_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c5 | c5
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 3))) with p | p
    · rw [f0On_c5_0 q n hq (by omega) (by omega) (by omega), f0Orb_c6_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0On_c5_1 q n hq (by omega) (by omega) (by omega), f0Orb_c7_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 2)) with c6 | c6
  · rcases Nat.mod_two_eq_zero_or_one ((n + 1 - 4 * q)) with p | p
    · rw [f0On_c6_0 q n hq (by omega) (by omega) (by omega), f0Orb_c1_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0On_c6_1 q n hq (by omega) (by omega) (by omega), f0Orb_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 1) with c7 | c7
  · rcases Nat.mod_two_eq_zero_or_one ((n + 2 - 6 * q)) with p | p
    · rw [f0On_c7_0 q n hq (by omega) (by omega) (by omega), f0Orb_c7_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0On_c7_1 q n hq (by omega) (by omega) (by omega), f0Orb_c5 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 4)) with c8 | c8
  · rcases Nat.mod_two_eq_zero_or_one ((n - (6 * q + 1))) with p | p
    · rw [f0On_c7_1 q n hq (by omega) (by omega) (by omega), f0Orb_c6_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0On_c7_0 q n hq (by omega) (by omega) (by omega), f0Orb_c7_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 3)) with c9 | c9
  · rw [f0On_c8 q n hq (by omega) (by omega), f0Orb_c2 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 2)) with c10 | c10
  · rw [f0On_c9 q n hq (by omega) (by omega), f0Orb_c10 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 1)) with c11 | c11
  · rw [f0On_c10 q n hq (by omega) (by omega), f0Orb_c9 q _ hq (by omega) (by omega)] <;> omega
  rw [f0On_c11 q n hq (by omega) (by omega), f0Orb_c3 q _ hq (by omega) (by omega)] <;> omega

private lemma f0_D_W (q n : ℕ) (hq : 5 ≤ q) (hn : n < 8 * q) (h1 : 1 ≤ n) :
    f0Dn q (f0Wn q n) = n := by
  rcases Nat.lt_or_ge n (1) with c0 | c0
  · rw [f0Wn_c0 q n hq (by omega) (by omega), f0Dn_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2) with c1 | c1
  · rw [f0Wn_c1 q n hq (by omega) (by omega), f0Dn_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (3) with c2 | c2
  · rw [f0Wn_c2 q n hq (by omega) (by omega), f0Dn_c8 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4) with c3 | c3
  · rw [f0Wn_c3 q n hq (by omega) (by omega), f0Dn_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q) with c4 | c4
  · rcases Nat.mod_two_eq_zero_or_one ((n - 4)) with p | p
    · rw [f0Wn_c4_0 q n hq (by omega) (by omega) (by omega), f0Dn_c10_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Wn_c4_1 q n hq (by omega) (by omega) (by omega), f0Dn_c0_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 1) with c5 | c5
  · rw [f0Wn_c5 q n hq (by omega) (by omega), f0Dn_c16 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 2) with c6 | c6
  · rw [f0Wn_c6 q n hq (by omega) (by omega), f0Dn_c3 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 3) with c7 | c7
  · rw [f0Wn_c7 q n hq (by omega) (by omega), f0Dn_c13 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (2 * q + 4) with c8 | c8
  · rw [f0Wn_c8 q n hq (by omega) (by omega), f0Dn_c5_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((4 * q - 1)) with c9 | c9
  · rcases Nat.mod_two_eq_zero_or_one ((n - (2 * q + 4))) with p | p
    · rw [f0Wn_c9_0 q n hq (by omega) (by omega) (by omega), f0Dn_c15_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Wn_c9_1 q n hq (by omega) (by omega) (by omega), f0Dn_c5_0 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q) with c10 | c10
  · rw [f0Wn_c10 q n hq (by omega) (by omega), f0Dn_c15_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 1) with c11 | c11
  · rw [f0Wn_c11 q n hq (by omega) (by omega), f0Dn_c1 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 2) with c12 | c12
  · rw [f0Wn_c12 q n hq (by omega) (by omega), f0Dn_c15_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 3) with c13 | c13
  · rw [f0Wn_c13 q n hq (by omega) (by omega), f0Dn_c11 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (4 * q + 4) with c14 | c14
  · rw [f0Wn_c14 q n hq (by omega) (by omega), f0Dn_c15_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 3)) with c15 | c15
  · rcases Nat.mod_two_eq_zero_or_one ((n - (4 * q + 4))) with p | p
    · rw [f0Wn_c15_0 q n hq (by omega) (by omega) (by omega), f0Dn_c5_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Wn_c15_1 q n hq (by omega) (by omega) (by omega), f0Dn_c15_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 2)) with c16 | c16
  · rw [f0Wn_c15_1 q n hq (by omega) (by omega) (by omega), f0Dn_c14 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((6 * q - 1)) with c17 | c17
  · rw [f0Wn_c15_0 q n hq (by omega) (by omega) (by omega), f0Dn_c4 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q) with c18 | c18
  · rw [f0Wn_c15_1 q n hq (by omega) (by omega) (by omega), f0Dn_c12 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 1) with c19 | c19
  · rw [f0Wn_c15_0 q n hq (by omega) (by omega) (by omega), f0Dn_c2 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 2) with c20 | c20
  · rw [f0Wn_c16 q n hq (by omega) (by omega), f0Dn_c6 q _ hq (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 3) with c21 | c21
  · rw [f0Wn_c17 q n hq (by omega) (by omega), f0Dn_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 4) with c22 | c22
  · rw [f0Wn_c18 q n hq (by omega) (by omega), f0Dn_c10_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n (6 * q + 5) with c23 | c23
  · rw [f0Wn_c19 q n hq (by omega) (by omega), f0Dn_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 3)) with c24 | c24
  · rcases Nat.mod_two_eq_zero_or_one ((n - (6 * q + 5))) with p | p
    · rw [f0Wn_c20_0 q n hq (by omega) (by omega) (by omega), f0Dn_c10_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
    · rw [f0Wn_c20_1 q n hq (by omega) (by omega) (by omega), f0Dn_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rcases Nat.lt_or_ge n ((8 * q - 1)) with c25 | c25
  · rcases Nat.mod_two_eq_zero_or_one ((n + 3 - 8 * q)) with p | p
    · rw [f0Wn_c20_0 q n hq (by omega) (by omega) (by omega), f0Dn_c9 q _ hq (by omega) (by omega)] <;> omega
    · rw [f0Wn_c20_1 q n hq (by omega) (by omega) (by omega), f0Dn_c0_1 q _ hq (by omega) (by omega) (by omega)] <;> omega
  rw [f0Wn_c20_0 q n hq (by omega) (by omega) (by omega), f0Dn_c7 q _ hq (by omega) (by omega)] <;> omega


/-! Lifting to `ZMod (8 * q)`. -/

private def f0L (q : ℕ) (f : ℕ → ℕ → ℕ) (i : ZMod (8 * q)) : ZMod (8 * q) :=
  ((f q i.val : ℕ) : ZMod (8 * q))

private lemma f0_val_cast {q y : ℕ} (hy : y < 8 * q) : ((y : ℕ) : ZMod (8 * q)).val = y := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]

private lemma f0L_val {q : ℕ} (hq : 5 ≤ q) [NeZero (8 * q)] {f : ℕ → ℕ → ℕ}
    (hf : ∀ x, x < 8 * q → f q x < 8 * q) (i : ZMod (8 * q)) : (f0L q f i).val = f q i.val :=
  f0_val_cast (hf _ (ZMod.val_lt i))

private lemma f0_Dstep {q : ℕ} (hq : 5 ≤ q) [NeZero (8 * q)] (i : ZMod (8 * q)) :
    f0L q f0Pn (i + 1) - f0L q f0Pn i = ((f0Dn q i.val : ℕ) : ZMod (8 * q)) := by
  have hi := ZMod.val_lt i
  have hM : ((8 * q : ℕ) : ZMod (8 * q)) = 0 := ZMod.natCast_self _
  have hs : i + 1 = ((i.val + 1 : ℕ) : ZMod (8 * q)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  unfold f0L
  rcases Nat.lt_or_ge (i.val + 1) (8 * q) with h | h
  · rw [hs, f0_val_cast h]
    rcases f0_Dspec q i.val hq h with e | e
    · have e' := congrArg (Nat.cast : ℕ → ZMod (8 * q)) e
      rw [Nat.cast_add] at e'
      rw [← e', add_sub_cancel_left]
    · have e' := congrArg (Nat.cast : ℕ → ZMod (8 * q)) e
      rw [Nat.cast_add, Nat.cast_add, hM, add_zero] at e'
      rw [← e', add_sub_cancel_left]
  · have hv : i.val + 1 = 8 * q := by omega
    rw [hs, hv, hM, ZMod.val_zero]
    have e1 : f0Pn q 0 = 0 := f0Pn_c0 q 0 hq (by omega) (by omega)
    have e2 : f0Pn q i.val + f0Dn q i.val = 8 * q := by
      rw [f0Pn_c4_1 q _ hq (by omega) (by omega) (by omega), f0Dn_c16 q _ hq (by omega) (by omega)]
      omega
    rw [e1]
    have e' := congrArg (Nat.cast : ℕ → ZMod (8 * q)) e2
    rw [Nat.cast_add, hM] at e'
    rw [Nat.cast_zero, zero_sub]
    exact neg_eq_of_add_eq_zero_right e'

private lemma f0_iter {q : ℕ} (hq : 5 ≤ q) [NeZero (8 * q)] (n : ℕ) (hn : n < 8 * q) :
    (fun x => f0L q f0Mun x + 1)^[n] 0 = ((f0Orb q n : ℕ) : ZMod (8 * q)) := by
  induction n with
  | zero =>
    rw [f0Orb_c0_0 q 0 hq (by omega) (by omega) (by omega)]
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    unfold f0L
    rw [f0_val_cast (f0Orb_lt q n hq (by omega)), ← f0_Mu_Orb q n hq hn]
    push_cast; rfl

private lemma f0_iter_full {q : ℕ} (hq : 5 ≤ q) [NeZero (8 * q)] :
    (fun x => f0L q f0Mun x + 1)^[(8 * q - 1) + 1] 0 = 0 := by
  rw [Function.iterate_succ_apply', f0_iter hq _ (by omega)]
  have e1 : f0Orb q (8 * q - 1) = 2 * q := by
    rw [f0Orb_c11 q _ hq (by omega) (by omega)]
  have e2 : f0Mun q (2 * q) = 8 * q - 1 := by
    rw [f0Mun_c3 q _ hq (by omega) (by omega)]
  unfold f0L
  rw [e1, f0_val_cast (by omega), e2]
  have hM : ((8 * q - 1 + 1 : ℕ) : ZMod (8 * q)) = 0 := by
    rw [Nat.sub_add_cancel (by omega)]; exact ZMod.natCast_self _
  rw [Nat.cast_add, Nat.cast_one] at hM
  exact hM

/-- The base list for `M = 8 q`, `q ≥ 5`. -/
theorem baseList_F0 (q : ℕ) (hq : 5 ≤ q) : Nonempty (BaseList (8 * q)) := by
  have : NeZero (8 * q) := ⟨by omega⟩
  have hM : ((8 * q : ℕ) : ZMod (8 * q)) = 0 := ZMod.natCast_self _
  have hPpos : ∀ b, f0L q f0Pn (f0L q f0Posn b) = b := by
    intro b
    unfold f0L
    rw [f0_val_cast (f0Posn_lt q _ hq (ZMod.val_lt b)), f0_P_Posn q _ hq (ZMod.val_lt b),
      ZMod.natCast_zmod_val]
  have hinj : Function.Injective (f0L q f0Pn) :=
    Finite.injective_iff_surjective.mpr (fun b => ⟨_, hPpos b⟩)
  refine ⟨⟨f0L q f0Pn, f0L q f0Posn, f0L q f0Mun, hPpos, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    exact hinj (hPpos _)
  · intro i
    unfold f0L
    rw [f0_val_cast (f0Mun_lt q _ hq (ZMod.val_lt i)), f0_Mu_Mu q _ hq (ZMod.val_lt i),
      ZMod.natCast_zmod_val]
  · intro i
    rw [f0_Dstep hq, f0_Dstep hq, f0L_val hq (fun x hx => f0Mun_lt q x hq hx)]
    have e := congrArg (Nat.cast : ℕ → ZMod (8 * q)) (f0_D_Mu q i.val hq (ZMod.val_lt i))
    rw [Nat.cast_add] at e
    rw [e, hM]
  · intro i
    have hi := ZMod.val_lt i
    have hn := f0On_lt q i.val hq hi
    obtain ⟨n, hn', hni⟩ : ∃ n, n < 8 * q ∧ (fun x => f0L q f0Mun x + 1)^[n] 0 = i :=
      ⟨f0On q i.val, hn, by rw [f0_iter hq _ hn, f0_Orb_On q _ hq hi, ZMod.natCast_zmod_val]⟩
    refine ⟨8 * q - n, ?_⟩
    rw [← hni, ← Function.iterate_add_apply, show 8 * q - n + n = (8 * q - 1) + 1 by omega,
      f0_iter_full hq]
  · intro b hb
    have hb0 : b.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
    have hbl := ZMod.val_lt b
    refine ⟨((f0Wn q (8 * q - b.val) : ℕ) : ZMod (8 * q)), ?_⟩
    have hw := f0Wn_lt q (8 * q - b.val) hq (by omega)
    have e := f0_Dstep hq ((f0Wn q (8 * q - b.val) : ℕ) : ZMod (8 * q))
    rw [f0_val_cast hw, f0_D_W q _ hq (by omega) (by omega)] at e
    rw [Nat.cast_sub hbl.le, ZMod.natCast_zmod_val, hM, zero_sub] at e
    rw [← neg_sub, e, neg_neg]

end WhiteGenus
