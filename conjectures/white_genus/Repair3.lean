import conjectures.white_genus.Repair2

/-!
# Repairing a split system while adding one row, with one hexagonal face

PROOF.md, section 8 ("Use a single triple of steps `u → v → w → u` as one hexagonal face", the
table for `l = m + 1` when `m + n ≡ 3 (mod 4)`), in uniform index form. Input: a row system
`S` on the rows `ρ` and `s = card σ` symbols, `s ≡ 3 (mod 4)`, `s ≥ 7`, two rows `X`, `Y` and
a symbol `x₀`. Write `f = S.a X` and `x i = f^[i] x₀` (`0 ≤ i < s`; `f` is one cycle through
all symbols, so every symbol is `x i` for exactly one `i < s`). Suppose (the same hypotheses
as for `Sys.repair2`, with `s ≡ 3 (mod 4)`)

* `S` is split at `x 1`, with `X` and `Y` in the two different cycles around `x 1`;
* the row `Y` contains `x 1, x 4, x 3, x 0` consecutively
  (`S.a Y (x 1) = x 4`, `S.a Y (x 4) = x 3`, `S.a Y (x 3) = x 0`).

Output: a system `S'` on the rows `Option ρ`: `some X` is the rewritten row `X'`, `none` is
the new row `W`, and every other row, `Y` included, keeps its list. In `S'` every row is one
cycle, the rows around every symbol form one cycle, and the quadrangle rule holds at every
`(r, v)` except the three corners `(Y, x 4)`, `(X', x 5)`, `(W, x 1)` of one hexagonal face
`x 1, Y, x 4, X', x 5, W`. Every old step survives, at a place where the quadrangle rule
holds. This is the input of `diagonalsHex` (`DiagHex.lean`).
(Tested by machine on 55 split systems of section 8, `m ≤ 40`; the formulas below were
compared with the lists and with the links computed from the pairing rule on all of them.)

## The new rows (successor of `x i`, by the index `i`)

* `S'.a (some r) = S.a r` for `r ≠ X` (also for `r = Y`).
* `X'` (`rp3_A`), special indices first: `0 ↦ 1`, `1 ↦ 4`, `4 ↦ 5`, `5 ↦ 6`, `2 ↦ 3`, `3 ↦ 0`,
  `s-1 ↦ s-4` (but `s-1 ↦ 2` when `s = 7`); every other `i` (then `6 ≤ i ≤ s-2`):
  `i ↦ i+3` if `i % 4 = 2`, `i ↦ i+1` if `i % 4 = 1` or `3`, `i ↦ i-5` if `i % 4 = 0`
  (but `8 ↦ 2`).
  Cyclic order of `X'`:
  `0, 1, 4, 5, 6, 9, 10, 13, …, s-5, s-2, s-1, s-4, s-3, s-8, s-7, …, 7, 8, 2, 3`
  (two steps from `6+4t` give `6+4(t+1)`, up to `s-1`; then two steps from `s-4-4t` give
  `s-4-4(t+1)`, down to `7`; then `7 ↦ 8 ↦ 2 ↦ 3 ↦ 0`). For `s = 7`: `0, 1, 4, 5, 6, 2, 3`.
* `W` (`rp3_B`), special indices first: `0 ↦ 3`, `3 ↦ 4`, `4 ↦ 5`, `5 ↦ 1`, `1 ↦ 2`, `2 ↦ 8`
  (but `2 ↦ 6` when `s = 7`), `s-1 ↦ 0`, `s-4 ↦ s-1`; every other `i` (then `6 ≤ i ≤ s-2`):
  `i ↦ i+1` if `i % 4 = 0` or `2`, `i ↦ i-3` if `i % 4 = 1`, `i ↦ i+5` if `i % 4 = 3`.
  Cyclic order of `W`:
  `0, 3, 4, 5, 1, 2, 8, 9, 6, 7, 12, 13, 10, 11, …, s-3, s-2, s-5, s-4, s-1`
  (four steps from `8+4t` give `8+4(t+1)`, the last block ends with `s-4 ↦ s-1`).
  For `s = 7`: `0, 3, 4, 5, 1, 2, 6`.

## Where the old steps go

`ν r u` is the new row that holds the old step of the row `r` out of the symbol `u`:
* `ν r u = some r` for `r ≠ X, Y`;
* `ν X (x i)` (the step `x i → x (i+1)`): `X'` for `i = 0, 2, 5` and for odd `i ≥ 7`; `W` for
  `i = 1, 3, 4` and for even `i ≥ 6`;
* `ν Y u`: `X'` for `u = x 1`; `Y` otherwise.
In each case `S'.a (ν r u) u = S.a r u` (this is the survival of the old steps).

Three steps are neither old nor paired: `Y: 1 → 4` (the old step `1 → 4` of `Y` now counts in
`X'`, so the copy that stays in `Y` is free), `X': 4 → 5` (the old step `4 → 5` of `X` counts
in `W`) and `W: 5 → 1`. They form the hexagonal face. The other steps of `X'` and `W` that
are not old come in reverse pairs, always one in `X'` and one in `W`:
`X': 3 → 0`, `8 → 2` (`s-1 → 2` when `s = 7`), `s-1 → s-4` (`s > 7`), `i → i+3`
(`i % 4 = 2`, `6 ≤ i ≤ s-5`), `i → i-5` (`i % 4 = 0`, `12 ≤ i`), each with its reverse in `W`.

## The new links (`S'.mate`), with `v = x j`

Every old step keeps its old partner (moved by `ν`), the new steps are paired with their
reverses, and the three free steps are linked around the hexagon. Write `N t = ν t v` and
`φ r = S.mate r v`. In formulas:

* `r ≠ X, Y`: `S'.mate (some r) v = N (φ r)`.
* `Y`: `X'` if `j = 4`; `N (φ Y)` otherwise.
* `X'`: `N (φ Y)` if `j = 4`; `W` if `j = 0, 2, 5` or `j` is odd and `j ≥ 7`; `N (φ X)`
  otherwise (`j = 1, 3` and even `j ≥ 6`).
* `W`: `Y` if `j = 1`; `X'` if `j = 3` or `j` is even and `j ≥ 6`; `N (φ X)` otherwise
  (`j = 0, 2, 4, 5` and odd `j ≥ 7`).

The hexagon: `S'.mate Y (x 4) = X'` and `X'` has `x 4 → x 5`; `S'.mate X' (x 5) = W` and `W`
has `x 5 → x 1`; `S'.mate W (x 1) = Y` and `Y` has `x 1 → x 4`.

Consequently, around `v = x j` the new cycle is the old one with the old rows `X` and `Y`
replaced by short sequences:

| `j` | `X` is replaced by | then goes to | `Y` is replaced by | then goes to |
|---|---|---|---|---|
| `0, 2, 5`, odd `j ≥ 7` | `X', W` | `N (φ X)` | `Y` | `N (φ Y)` |
| `3`, even `j ≥ 6` | `W, X'` | `N (φ X)` | `Y` | `N (φ Y)` |
| `4` | `W` | `N (φ X)` | `Y, X'` | `N (φ Y)` |
| `1` | `W, Y` | `N (φ Y)` | `X'` | `N (φ X)` |

and a row `r ≠ X, Y` goes to `N (φ r)`, i.e. to `φ r` or, when `φ r` is `X` or `Y`, to the
first row of the sequence that replaces it. At every `j ≠ 1` this is the old single cycle
with two substitutions. At `j = 1` the two exits are interchanged: the old link there has
two cycles, one through `X` and one through `Y`, and the interchange joins them into one.

## Why the quadrangle rule holds away from the three corners

As in `Repair.lean`: if the step arriving at `v` in the row `r'` is the old step of `r` out
of `u` (so `r' = ν r u`, `v = S.a r u`), its old partner is the step of `t = S.mate r v` out
of `v`; it now sits in `ν t v`, and the formulas give `S'.mate (ν r u) v = ν t v` and, applied
to the partner, `S'.mate (ν t v) u = ν r u`. If the arriving step is new and paired, the
formulas give the row of its reverse. The three remaining arriving steps are the free ones:
they arrive at `(Y, x 4)`, `(X', x 5)`, `(W, x 1)`, the excluded corners. In particular an old
step never arrives at an excluded corner, which is the second half of the survival clause.

## Proof layout

Small lemmas evaluate `rp3_nX`, `rp3_nY`, `rp3_mX`, `rp3_mY`, `rp3_mW` and the system; the
index maps get evaluation lemmas by class of `i` (then they are irreducible), and
`rp3_A_cyc`, `rp3_B_cyc` prove that they are single cycles (`s = 7` apart, chains of
`rep_R_chain` otherwise). `rp3_H` bundles the hypotheses; `rp3_surv`, `rp3_bmate`,
`rp3_P_old` handle old steps; `rp3_PXW` pairs a new step of `X'` with its reverse in `W`;
`rp3_P_X`, `rp3_P_W`, `rp3_P` give the pairing everywhere except at the three free steps, and
`rp3_quad`, `rp3_survq` turn it into the quadrangle rule. `rp3_tuple` (with `rep_shape`) and
`rp3_mcyc` (with `rep_split_trans` at `x 1`) give the cycles around the symbols; `rp3_acyc`
the cycles of the rows; `rp3_hex4`, `rp3_hex5`, `rp3_hex1` the hexagon.
-/

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace WhiteGenus

open Function

/-- The row `X'`: successor of the index `i`. -/
def rp3_A (s i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then 4 else if i = 4 then 5 else if i = 5 then 6
  else if i = 2 then 3 else if i = 3 then 0
  else if i = s - 1 then (if s = 7 then 2 else s - 4)
  else if i % 4 = 2 then i + 3
  else if i % 4 = 0 then (if i = 8 then 2 else i - 5)
  else i + 1

/-- The new row `W`: successor of the index `i`. -/
def rp3_B (s i : ℕ) : ℕ :=
  if i = 0 then 3 else if i = 3 then 4 else if i = 4 then 5 else if i = 5 then 1
  else if i = 1 then 2 else if i = 2 then (if s = 7 then 6 else 8)
  else if i = s - 1 then 0 else if i = s - 4 then s - 1
  else if i % 4 = 1 then i - 3
  else if i % 4 = 3 then i + 5
  else i + 1

section sysdef
variable {ρ σ : Type} [DecidableEq ρ]

/-- The new row of the old step of `X` out of `x j`. -/
def rp3_nX (X : ρ) (j : ℕ) : Option ρ :=
  if j = 0 ∨ j = 2 ∨ j = 5 ∨ (7 ≤ j ∧ j % 2 = 1) then some X else none

/-- The new row of the old step of `Y` out of `x j`. -/
def rp3_nY (X Y : ρ) (j : ℕ) : Option ρ :=
  if j = 1 then some X else some Y

def rp3_nu (X Y : ρ) (idx : σ → ℕ) (r : ρ) (u : σ) : Option ρ :=
  if r = X then rp3_nX X (idx u) else if r = Y then rp3_nY X Y (idx u) else some r

def rp3_mX (j : ℕ) (NX NY : Option ρ) : Option ρ :=
  if j = 4 then NY
  else if j = 0 ∨ j = 2 ∨ j = 5 ∨ (7 ≤ j ∧ j % 2 = 1) then none else NX

def rp3_mY (X : ρ) (j : ℕ) (NY : Option ρ) : Option ρ :=
  if j = 4 then some X else NY

def rp3_mW (X Y : ρ) (j : ℕ) (NX : Option ρ) : Option ρ :=
  if j = 1 then some Y else if j = 3 ∨ (6 ≤ j ∧ j % 2 = 0) then some X else NX

/-- The repaired system. -/
def rp3_S (S : Sys ρ σ) (X Y : ρ) (s : ℕ) (x : ℕ → σ) (idx : σ → ℕ) : Sys (Option ρ) σ where
  a o u := match o with
    | some r => if r = X then x (rp3_A s (idx u)) else S.a r u
    | none => x (rp3_B s (idx u))
  mate o v := match o with
    | some r => if r = X then rp3_mX (idx v) (rp3_nu X Y idx (S.mate X v) v)
          (rp3_nu X Y idx (S.mate Y v) v)
        else if r = Y then rp3_mY X (idx v) (rp3_nu X Y idx (S.mate Y v) v)
        else rp3_nu X Y idx (S.mate r v) v
    | none => rp3_mW X Y (idx v) (rp3_nu X Y idx (S.mate X v) v)

end sysdef

section sysdef2
variable {ρ σ : Type} [DecidableEq ρ]
variable {X Y : ρ} {NX NY : Option ρ} {j : ℕ}

theorem rp3_nX_X (h : j = 0 ∨ j = 2 ∨ j = 5 ∨ (7 ≤ j ∧ j % 2 = 1)) : rp3_nX X j = some X := by
  unfold rp3_nX; rw [rep_ite_t h]
theorem rp3_nX_W (h : ¬(j = 0 ∨ j = 2 ∨ j = 5 ∨ (7 ≤ j ∧ j % 2 = 1))) : rp3_nX X j = none := by
  unfold rp3_nX; rw [rep_ite_f h]
theorem rp3_nY_1 : rp3_nY X Y 1 = some X := by unfold rp3_nY; rw [rep_ite_t rfl]
theorem rp3_nY_Y (h : j ≠ 1) : rp3_nY X Y j = some Y := by unfold rp3_nY; rw [rep_ite_f h]
theorem rp3_mX_4 : rp3_mX 4 NX NY = NY := by unfold rp3_mX; rw [rep_ite_t rfl]
theorem rp3_mX_W (h1 : j ≠ 4) (h2 : j = 0 ∨ j = 2 ∨ j = 5 ∨ (7 ≤ j ∧ j % 2 = 1)) :
    rp3_mX j NX NY = none := by
  unfold rp3_mX; rw [rep_ite_f h1, rep_ite_t h2]
theorem rp3_mX_N (h1 : j ≠ 4) (h2 : ¬(j = 0 ∨ j = 2 ∨ j = 5 ∨ (7 ≤ j ∧ j % 2 = 1))) :
    rp3_mX j NX NY = NX := by
  unfold rp3_mX; rw [rep_ite_f h1, rep_ite_f h2]
theorem rp3_mY_4 : rp3_mY X 4 NY = some X := by unfold rp3_mY; rw [rep_ite_t rfl]
theorem rp3_mY_N (h : j ≠ 4) : rp3_mY X j NY = NY := by unfold rp3_mY; rw [rep_ite_f h]
theorem rp3_mW_1 : rp3_mW X Y 1 NX = some Y := by unfold rp3_mW; rw [rep_ite_t rfl]
theorem rp3_mW_X (h1 : j ≠ 1) (h2 : j = 3 ∨ (6 ≤ j ∧ j % 2 = 0)) : rp3_mW X Y j NX = some X := by
  unfold rp3_mW; rw [rep_ite_f h1, rep_ite_t h2]
theorem rp3_mW_N (h1 : j ≠ 1) (h2 : ¬(j = 3 ∨ (6 ≤ j ∧ j % 2 = 0))) : rp3_mW X Y j NX = NX := by
  unfold rp3_mW; rw [rep_ite_f h1, rep_ite_f h2]

variable {S : Sys ρ σ} {s : ℕ} {x : ℕ → σ} {idx : σ → ℕ}

theorem rp3_sa_X (u : σ) : (rp3_S S X Y s x idx).a (some X) u = x (rp3_A s (idx u)) := by
  simp [rp3_S]
theorem rp3_sa_W (u : σ) : (rp3_S S X Y s x idx).a none u = x (rp3_B s (idx u)) := rfl
theorem rp3_sa_r {r : ρ} (h1 : r ≠ X) (u : σ) : (rp3_S S X Y s x idx).a (some r) u = S.a r u := by
  simp [rp3_S, h1]
theorem rp3_sm_X (v : σ) : (rp3_S S X Y s x idx).mate (some X) v =
    rp3_mX (idx v) (rp3_nu X Y idx (S.mate X v) v) (rp3_nu X Y idx (S.mate Y v) v) := by
  simp [rp3_S]
theorem rp3_sm_Y (hXY : X ≠ Y) (v : σ) : (rp3_S S X Y s x idx).mate (some Y) v =
    rp3_mY X (idx v) (rp3_nu X Y idx (S.mate Y v) v) := by
  simp [rp3_S, Ne.symm hXY]
theorem rp3_sm_W (v : σ) : (rp3_S S X Y s x idx).mate none v =
    rp3_mW X Y (idx v) (rp3_nu X Y idx (S.mate X v) v) := rfl
theorem rp3_sm_r {r : ρ} (h1 : r ≠ X) (h2 : r ≠ Y) (v : σ) :
    (rp3_S S X Y s x idx).mate (some r) v = rp3_nu X Y idx (S.mate r v) v := by
  simp [rp3_S, h1, h2]
theorem rp3_nu_X (u : σ) : rp3_nu X Y idx X u = rp3_nX X (idx u) := by
  simp [rp3_nu]
theorem rp3_nu_Y (hXY : X ≠ Y) (u : σ) : rp3_nu X Y idx Y u = rp3_nY X Y (idx u) := by
  simp [rp3_nu, Ne.symm hXY]
theorem rp3_nu_r {r : ρ} (h1 : r ≠ X) (h2 : r ≠ Y) (u : σ) : rp3_nu X Y idx r u = some r := by
  simp [rp3_nu, h1, h2]

end sysdef2

/-! ## Index arithmetic -/

section arith
variable {s : ℕ} (hs : s % 4 = 3) (hs7 : 7 ≤ s)
include hs hs7

theorem rp3_A_lt {i : ℕ} (hi : i < s) : rp3_A s i < s := by
  unfold rp3_A; split_ifs <;> omega
theorem rp3_B_lt {i : ℕ} (hi : i < s) : rp3_B s i < s := by
  unfold rp3_B; split_ifs <;> omega

theorem rp3_A0 : rp3_A s 0 = 1 := by unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_A1 : rp3_A s 1 = 4 := by unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_A2 : rp3_A s 2 = 3 := by unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_A3 : rp3_A s 3 = 0 := by unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_A4 : rp3_A s 4 = 5 := by unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_A5 : rp3_A s 5 = 6 := by unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_A8 : rp3_A s 8 = 2 := by unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_A_last7 (h : s = 7) : rp3_A s (s - 1) = 2 := by
  unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_A_last (h : 11 ≤ s) : rp3_A s (s - 1) = s - 4 := by
  unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_A_2 {i : ℕ} (h1 : i % 4 = 2) (h2 : 6 ≤ i) (h3 : i ≤ s - 5) : rp3_A s i = i + 3 := by
  unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_A_odd {i : ℕ} (h1 : i % 2 = 1) (h2 : 6 ≤ i) (_h3 : i ≤ s - 2) : rp3_A s i = i + 1 := by
  unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_A_0 {i : ℕ} (h1 : i % 4 = 0) (h2 : 12 ≤ i) : rp3_A s i = i - 5 := by
  unfold rp3_A; split_ifs <;> first | omega | contradiction | simp_all

theorem rp3_B0 : rp3_B s 0 = 3 := by unfold rp3_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_B1 : rp3_B s 1 = 2 := by unfold rp3_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_B3 : rp3_B s 3 = 4 := by unfold rp3_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_B4 : rp3_B s 4 = 5 := by unfold rp3_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_B5 : rp3_B s 5 = 1 := by unfold rp3_B; simp
theorem rp3_B2_7 (h : s = 7) : rp3_B s 2 = 6 := by
  unfold rp3_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_B2 (h : 11 ≤ s) : rp3_B s 2 = 8 := by
  unfold rp3_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_B_last : rp3_B s (s - 1) = 0 := by
  unfold rp3_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_B_s4 (h : 11 ≤ s) : rp3_B s (s - 4) = s - 1 := by
  unfold rp3_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_B_even {i : ℕ} (h1 : i % 2 = 0) (h2 : 6 ≤ i) (h3 : i ≤ s - 3) : rp3_B s i = i + 1 := by
  unfold rp3_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_B_1 {i : ℕ} (h1 : i % 4 = 1) (h2 : 6 ≤ i) (_h3 : i ≤ s - 2) : rp3_B s i = i - 3 := by
  unfold rp3_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp3_B_3 {i : ℕ} (h1 : i % 4 = 3) (h2 : 6 ≤ i) (h3 : i ≤ s - 8) : rp3_B s i = i + 5 := by
  unfold rp3_B; split_ifs <;> first | omega | contradiction | simp_all

end arith

attribute [irreducible] rp3_A rp3_B

section cycarith
variable {s : ℕ} (hs : s % 4 = 3) (hs7 : 7 ≤ s)
include hs hs7

theorem rp3_A_cyc : ∀ i k, i < s → k < s → ∃ n, (rp3_A s)^[n] i = k := by
  have st : ∀ a b, rp3_A s a = b → rep_R (rp3_A s) a b := fun a b h => rep_R_step h
  have r01 := st 0 1 (rp3_A0 hs hs7)
  have r14 := st 1 4 (rp3_A1 hs hs7)
  have r45 := st 4 5 (rp3_A4 hs hs7)
  have r56 := st 5 6 (rp3_A5 hs hs7)
  have r23 := st 2 3 (rp3_A2 hs hs7)
  have r30 := st 3 0 (rp3_A3 hs hs7)
  have r06 : rep_R (rp3_A s) 0 6 := rep_R_trans r01 (rep_R_trans r14 (rep_R_trans r45 r56))
  rcases (show s = 7 ∨ 11 ≤ s by omega) with h7 | h11
  · have r62 : rep_R (rp3_A s) 6 2 := st 6 2 (by
      have := rp3_A_last7 hs hs7 h7; rwa [show s - 1 = 6 by omega] at this)
    have r10 : rep_R (rp3_A s) 1 0 :=
      rep_R_trans r14 (rep_R_trans r45 (rep_R_trans r56 (rep_R_trans r62 (rep_R_trans r23 r30))))
    apply rep_cyc_of _ s r01 r10
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega)
      with h | h | h | h | h | h | h <;> subst h
    · exact rep_R_refl _ _
    · exact r01
    · exact rep_R_trans r06 r62
    · exact rep_R_trans r06 (rep_R_trans r62 r23)
    · exact rep_R_trans r01 r14
    · exact rep_R_trans r01 (rep_R_trans r14 r45)
    · exact r06
  · have up := rep_R_chain (rp3_A s) (fun t => 6 + 4 * t) ((s - 7) / 4) (by
      intro t ht
      have a1 : rp3_A s (6 + 4 * t) = 9 + 4 * t := by
        rw [rp3_A_2 hs hs7 (by omega) (by omega) (by omega)]; omega
      have a2 : rp3_A s (9 + 4 * t) = 6 + 4 * (t + 1) := by
        rw [rp3_A_odd hs hs7 (by omega) (by omega) (by omega)]; omega
      exact rep_R_trans (st _ _ a1) (st _ _ a2))
    have down := rep_R_chain (rp3_A s) (fun t => s - 4 - 4 * t) ((s - 11) / 4) (by
      intro t ht
      have a1 : rp3_A s (s - 4 - 4 * t) = s - 3 - 4 * t := by
        rw [rp3_A_odd hs hs7 (by omega) (by omega) (by omega)]; omega
      have a2 : rp3_A s (s - 3 - 4 * t) = s - 4 - 4 * (t + 1) := by
        rw [rp3_A_0 hs hs7 (by omega) (by omega)]; omega
      exact rep_R_trans (st _ _ a1) (st _ _ a2))
    have h6 : rep_R (rp3_A s) 6 (s - 1) := by
      have : rep_R (rp3_A s) 6 (6 + 4 * ((s - 7) / 4)) := up ((s - 7) / 4) le_rfl
      rwa [show 6 + 4 * ((s - 7) / 4) = s - 1 by omega] at this
    have h4 : rep_R (rp3_A s) (s - 4) 7 := by
      have : rep_R (rp3_A s) (s - 4) (s - 4 - 4 * ((s - 11) / 4)) := down ((s - 11) / 4) le_rfl
      rwa [show s - 4 - 4 * ((s - 11) / 4) = 7 by omega] at this
    have rs1 := st (s - 1) (s - 4) (rp3_A_last hs hs7 h11)
    have r78 := st 7 8 (by rw [rp3_A_odd hs hs7 (by omega) (by omega) (by omega)])
    have r82 := st 8 2 (rp3_A8 hs hs7)
    have r0s4 := rep_R_trans r06 (rep_R_trans h6 rs1)
    have r02 := rep_R_trans r0s4 (rep_R_trans h4 (rep_R_trans r78 r82))
    have r10 : rep_R (rp3_A s) 1 0 :=
      rep_R_trans r14 (rep_R_trans r45 (rep_R_trans r56 (rep_R_trans h6 (rep_R_trans rs1
        (rep_R_trans h4 (rep_R_trans r78 (rep_R_trans r82 (rep_R_trans r23 r30))))))))
    apply rep_cyc_of _ s r01 r10
    have c2 : ∀ k, k % 4 = 2 → 6 ≤ k → k < s → rep_R (rp3_A s) 0 k := by
      intro k h1 h2 h3
      have : rep_R (rp3_A s) 6 (6 + 4 * ((k - 6) / 4)) := up ((k - 6) / 4) (by omega)
      rw [show 6 + 4 * ((k - 6) / 4) = k by omega] at this
      exact rep_R_trans r06 this
    have c3 : ∀ k, k % 4 = 3 → 7 ≤ k → k < s → rep_R (rp3_A s) 0 k := by
      intro k h1 h2 h3
      have : rep_R (rp3_A s) (s - 4) (s - 4 - 4 * ((s - 4 - k) / 4)) :=
        down ((s - 4 - k) / 4) (by omega)
      rw [show s - 4 - 4 * ((s - 4 - k) / 4) = k by omega] at this
      exact rep_R_trans r0s4 this
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ (k % 4 = 2 ∧ 6 ≤ k) ∨
      (k % 4 = 3 ∧ 7 ≤ k) ∨ (k % 4 = 1 ∧ 9 ≤ k) ∨ (k % 4 = 0 ∧ 8 ≤ k) by omega)
      with h | h | h | h | h | h | h | h | h | h
    · subst h; exact rep_R_refl _ _
    · subst h; exact r01
    · subst h; exact r02
    · subst h; exact rep_R_trans r02 r23
    · subst h; exact rep_R_trans r01 r14
    · subst h; exact rep_R_trans r01 (rep_R_trans r14 r45)
    · exact c2 k h.1 h.2 hk
    · exact c3 k h.1 h.2 hk
    · exact rep_R_trans (c2 (k - 3) (by omega) (by omega) (by omega))
        (st _ _ (by rw [rp3_A_2 hs hs7 (by omega) (by omega) (by omega)]; omega))
    · exact rep_R_trans (c3 (k - 1) (by omega) (by omega) (by omega))
        (st _ _ (by rw [rp3_A_odd hs hs7 (by omega) (by omega) (by omega)]; omega))

theorem rp3_B_cyc : ∀ i k, i < s → k < s → ∃ n, (rp3_B s)^[n] i = k := by
  have st : ∀ a b, rp3_B s a = b → rep_R (rp3_B s) a b := fun a b h => rep_R_step h
  have r03 := st 0 3 (rp3_B0 hs hs7)
  have r34 := st 3 4 (rp3_B3 hs hs7)
  have r45 := st 4 5 (rp3_B4 hs hs7)
  have r51 := st 5 1 (rp3_B5 hs hs7)
  have r12 := st 1 2 (rp3_B1 hs hs7)
  have r01 : rep_R (rp3_B s) 0 1 := rep_R_trans r03 (rep_R_trans r34 (rep_R_trans r45 r51))
  rcases (show s = 7 ∨ 11 ≤ s by omega) with h7 | h11
  · have r26 := st 2 6 (rp3_B2_7 hs hs7 h7)
    have r60 : rep_R (rp3_B s) 6 0 := st 6 0 (by
      have := rp3_B_last hs hs7; rwa [show s - 1 = 6 by omega] at this)
    apply rep_cyc_of _ s r01 (rep_R_trans r12 (rep_R_trans r26 r60))
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega)
      with h | h | h | h | h | h | h <;> subst h
    · exact rep_R_refl _ _
    · exact r01
    · exact rep_R_trans r01 r12
    · exact r03
    · exact rep_R_trans r03 r34
    · exact rep_R_trans r03 (rep_R_trans r34 r45)
    · exact rep_R_trans r01 (rep_R_trans r12 r26)
  · have r28 := st 2 8 (rp3_B2 hs hs7 h11)
    have up := rep_R_chain (rp3_B s) (fun t => 8 + 4 * t) ((s - 11) / 4) (by
      intro t ht
      have a1 : rp3_B s (8 + 4 * t) = 9 + 4 * t := by
        rw [rp3_B_even hs hs7 (by omega) (by omega) (by omega)]; omega
      have a2 : rp3_B s (9 + 4 * t) = 6 + 4 * t := by
        rw [rp3_B_1 hs hs7 (by omega) (by omega) (by omega)]; omega
      have a3 : rp3_B s (6 + 4 * t) = 7 + 4 * t := by
        rw [rp3_B_even hs hs7 (by omega) (by omega) (by omega)]; omega
      have a4 : rp3_B s (7 + 4 * t) = 8 + 4 * (t + 1) := by
        rw [rp3_B_3 hs hs7 (by omega) (by omega) (by omega)]; omega
      exact rep_R_trans (st _ _ a1) (rep_R_trans (st _ _ a2) (rep_R_trans (st _ _ a3)
        (st _ _ a4))))
    have h8 : rep_R (rp3_B s) 8 (s - 3) := by
      have : rep_R (rp3_B s) 8 (8 + 4 * ((s - 11) / 4)) := up ((s - 11) / 4) le_rfl
      rwa [show 8 + 4 * ((s - 11) / 4) = s - 3 by omega] at this
    have t1 := st (s - 3) (s - 2) (by rw [rp3_B_even hs hs7 (by omega) (by omega) (by omega)]; omega)
    have t2 := st (s - 2) (s - 5) (by rw [rp3_B_1 hs hs7 (by omega) (by omega) (by omega)]; omega)
    have t3 := st (s - 5) (s - 4) (by rw [rp3_B_even hs hs7 (by omega) (by omega) (by omega)]; omega)
    have t4 := st (s - 4) (s - 1) (rp3_B_s4 hs hs7 h11)
    have t5 := st (s - 1) 0 (rp3_B_last hs hs7)
    have r08 := rep_R_trans r01 (rep_R_trans r12 r28)
    have r10 : rep_R (rp3_B s) 1 0 :=
      rep_R_trans r12 (rep_R_trans r28 (rep_R_trans h8 (rep_R_trans t1 (rep_R_trans t2
        (rep_R_trans t3 (rep_R_trans t4 t5))))))
    apply rep_cyc_of _ s r01 r10
    have c0 : ∀ k, k % 4 = 0 → 8 ≤ k → k ≤ s - 3 → rep_R (rp3_B s) 0 k := by
      intro k h1 h2 h3
      have : rep_R (rp3_B s) 8 (8 + 4 * ((k - 8) / 4)) := up ((k - 8) / 4) (by omega)
      rw [show 8 + 4 * ((k - 8) / 4) = k by omega] at this
      exact rep_R_trans r08 this
    have c1 : ∀ k, k % 4 = 1 → 9 ≤ k → k ≤ s - 2 → rep_R (rp3_B s) 0 k := by
      intro k h1 h2 h3
      exact rep_R_trans (c0 (k - 1) (by omega) (by omega) (by omega))
        (st _ _ (by rw [rp3_B_even hs hs7 (by omega) (by omega) (by omega)]; omega))
    have c2 : ∀ k, k % 4 = 2 → 6 ≤ k → k ≤ s - 5 → rep_R (rp3_B s) 0 k := by
      intro k h1 h2 h3
      exact rep_R_trans (c1 (k + 3) (by omega) (by omega) (by omega))
        (st _ _ (by rw [rp3_B_1 hs hs7 (by omega) (by omega) (by omega)]; omega))
    have c3 : ∀ k, k % 4 = 3 → 7 ≤ k → k ≤ s - 4 → rep_R (rp3_B s) 0 k := by
      intro k h1 h2 h3
      exact rep_R_trans (c2 (k - 1) (by omega) (by omega) (by omega))
        (st _ _ (by rw [rp3_B_even hs hs7 (by omega) (by omega) (by omega)]; omega))
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = s - 1 ∨
      (k % 4 = 0 ∧ 8 ≤ k ∧ k ≤ s - 3) ∨ (k % 4 = 1 ∧ 9 ≤ k ∧ k ≤ s - 2) ∨
      (k % 4 = 2 ∧ 6 ≤ k ∧ k ≤ s - 5) ∨ (k % 4 = 3 ∧ 7 ≤ k ∧ k ≤ s - 4) by omega)
      with h | h | h | h | h | h | h | h | h | h | h
    · subst h; exact rep_R_refl _ _
    · subst h; exact r01
    · subst h; exact rep_R_trans r01 r12
    · subst h; exact r03
    · subst h; exact rep_R_trans r03 r34
    · subst h; exact rep_R_trans r03 (rep_R_trans r34 r45)
    · rw [h]; exact rep_R_trans (c3 (s - 4) (by omega) (by omega) (by omega)) t4
    · exact c0 k h.1 h.2.1 h.2.2
    · exact c1 k h.1 h.2.1 h.2.2
    · exact c2 k h.1 h.2.1 h.2.2
    · exact c3 k h.1 h.2.1 h.2.2

end cycarith

/-! ## Hypotheses, survival of old steps, and the links of old steps -/

section main
variable {ρ σ : Type} [DecidableEq ρ]

structure rp3_H (S : Sys ρ σ) (X Y : ρ) (s : ℕ) (x : ℕ → σ) (idx : σ → ℕ) : Prop where
  hXY : X ≠ Y
  hs : s % 4 = 3
  hs7 : 7 ≤ s
  hidx : ∀ u, idx u < s
  hxi : ∀ u, x (idx u) = u
  hix : ∀ i, i < s → idx (x i) = i
  hxs : x s = x 0
  hf : ∀ i, S.a X (x i) = x (i + 1)
  h1 : S.a Y (x 1) = x 4
  h2 : S.a Y (x 4) = x 3
  h3 : S.a Y (x 3) = x 0
  hinj : ∀ r, Injective (S.a r)
  hsplit : S.Split (x 1) X Y

variable {S : Sys ρ σ} {X Y : ρ} {s : ℕ} {x : ℕ → σ} {idx : σ → ℕ}

theorem rp3_aXx (H : rp3_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    (rp3_S S X Y s x idx).a (some X) (x j) = x (rp3_A s j) := by
  rw [rp3_sa_X, H.hix j hj]
theorem rp3_aWx (H : rp3_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    (rp3_S S X Y s x idx).a none (x j) = x (rp3_B s j) := by
  rw [rp3_sa_W, H.hix j hj]
theorem rp3_mXx (H : rp3_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    (rp3_S S X Y s x idx).mate (some X) (x j) =
      rp3_mX j (rp3_nu X Y idx (S.mate X (x j)) (x j)) (rp3_nu X Y idx (S.mate Y (x j)) (x j)) := by
  rw [rp3_sm_X, H.hix j hj]
theorem rp3_mYx (H : rp3_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    (rp3_S S X Y s x idx).mate (some Y) (x j) =
      rp3_mY X j (rp3_nu X Y idx (S.mate Y (x j)) (x j)) := by
  rw [rp3_sm_Y H.hXY, H.hix j hj]
theorem rp3_mWx (H : rp3_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    (rp3_S S X Y s x idx).mate none (x j) =
      rp3_mW X Y j (rp3_nu X Y idx (S.mate X (x j)) (x j)) := by
  rw [rp3_sm_W, H.hix j hj]

theorem rp3_surv (H : rp3_H S X Y s x idx) (r : ρ) (u : σ) :
    (rp3_S S X Y s x idx).a (rp3_nu X Y idx r u) u = S.a r u := by
  have hs := H.hs
  have hs7 := H.hs7
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ u = x j := ⟨idx u, H.hidx u, (H.hxi u).symm⟩
  by_cases hrX : r = X
  · rw [hrX, rp3_nu_X, H.hix j hj, H.hf]
    by_cases hc : j = 0 ∨ j = 2 ∨ j = 5 ∨ (7 ≤ j ∧ j % 2 = 1)
    · rw [rp3_nX_X hc, rp3_aXx H hj]
      rcases (show j = 0 ∨ j = 2 ∨ j = 5 ∨ (j % 2 = 1 ∧ 7 ≤ j) by omega) with h | h | h | h
      · subst h; rw [rp3_A0 hs hs7]
      · subst h; rw [rp3_A2 hs hs7]
      · subst h; rw [rp3_A5 hs hs7]
      · rw [rp3_A_odd hs hs7 h.1 (by omega) (by omega)]
    · rw [rp3_nX_W hc, rp3_aWx H hj]
      rcases (show j = 1 ∨ j = 3 ∨ j = 4 ∨ (j % 2 = 0 ∧ 6 ≤ j ∧ j ≤ s - 3) ∨ j = s - 1 by omega)
        with h | h | h | h | h
      · subst h; rw [rp3_B1 hs hs7]
      · subst h; rw [rp3_B3 hs hs7]
      · subst h; rw [rp3_B4 hs hs7]
      · rw [rp3_B_even hs hs7 h.1 h.2.1 h.2.2]
      · rw [h, rp3_B_last hs hs7, show s - 1 + 1 = s by omega, H.hxs]
  by_cases hrY : r = Y
  · rw [hrY, rp3_nu_Y H.hXY, H.hix j hj]
    by_cases h1 : j = 1
    · subst h1; rw [rp3_nY_1, rp3_aXx H hj, rp3_A1 hs hs7, H.h1]
    · rw [rp3_nY_Y h1, rp3_sa_r (Ne.symm H.hXY)]
  · rw [rp3_nu_r hrX hrY, rp3_sa_r hrX]

theorem rp3_bmate (H : rp3_H S X Y s x idx) (r : ρ) (u : σ) :
    (rp3_S S X Y s x idx).mate (rp3_nu X Y idx r u) (S.a r u) =
      rp3_nu X Y idx (S.mate r (S.a r u)) (S.a r u) := by
  have hs := H.hs
  have hs7 := H.hs7
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ u = x j := ⟨idx u, H.hidx u, (H.hxi u).symm⟩
  by_cases hrX : r = X
  · rw [hrX, rp3_nu_X, H.hix j hj, H.hf]
    obtain ⟨k, hk, hxk, hkj⟩ : ∃ k, k < s ∧ x (j + 1) = x k ∧
        (k = j + 1 ∨ (j = s - 1 ∧ k = 0)) := by
      by_cases hl : j = s - 1
      · exact ⟨0, by omega, by rw [hl, show s - 1 + 1 = s by omega, H.hxs], Or.inr ⟨hl, rfl⟩⟩
      · exact ⟨j + 1, by omega, rfl, Or.inl rfl⟩
    rw [hxk]
    by_cases hc : j = 0 ∨ j = 2 ∨ j = 5 ∨ (7 ≤ j ∧ j % 2 = 1)
    · rw [rp3_nX_X hc, rp3_mXx H hk, rp3_mX_N (by omega) (by omega)]
    · rw [rp3_nX_W hc, rp3_mWx H hk, rp3_mW_N (by omega) (by omega)]
  by_cases hrY : r = Y
  · rw [hrY, rp3_nu_Y H.hXY, H.hix j hj]
    by_cases h1 : j = 1
    · subst h1; rw [rp3_nY_1, H.h1, rp3_mXx H (by omega), rp3_mX_4]
    · have n4 : idx (S.a Y (x j)) ≠ 4 := by
        intro h
        have : S.a Y (x j) = S.a Y (x 1) := by rw [H.h1, ← h, H.hxi]
        have := congrArg idx (H.hinj Y this)
        rw [H.hix j hj, H.hix 1 (by omega)] at this
        exact h1 this
      rw [rp3_nY_Y h1, rp3_sm_Y H.hXY, rp3_mY_N n4]
  · rw [rp3_nu_r hrX hrY, rp3_sm_r hrX hrY]

theorem rp3_P_old (H : rp3_H S X Y s x idx) (r : ρ) (u : σ) :
    rp2_Pp (rp3_S S X Y s x idx) (rp3_nu X Y idx r u) u := by
  unfold rp2_Pp
  rw [rp3_surv H r u, rp3_bmate H r u]
  obtain ⟨q1, q2⟩ := H.hsplit.quad r (S.a r u)
  have htv : S.a (S.mate r (S.a r u)) (S.a r u) = u := H.hinj r q2
  constructor
  · rw [rp3_surv H, htv]
  · have := rp3_bmate H (S.mate r (S.a r u)) (S.a r u)
    rw [q1, htv] at this
    exact this

/-! ## The quadrangle rule away from the hexagon -/

theorem rp3_PXW (H : rp3_H S X Y s x idx) {j k : ℕ} (hj : j < s) (hk : k < s)
    (hA : rp3_A s j = k) (hB : rp3_B s k = j)
    (hk1 : k ≠ 4) (hk2 : k = 0 ∨ k = 2 ∨ k = 5 ∨ (7 ≤ k ∧ k % 2 = 1))
    (hj1 : j ≠ 1) (hj2 : j = 3 ∨ (6 ≤ j ∧ j % 2 = 0)) :
    rp2_Pp (rp3_S S X Y s x idx) (some X) (x j) ∧ rp2_Pp (rp3_S S X Y s x idx) none (x k) := by
  have ha : (rp3_S S X Y s x idx).a (some X) (x j) = x k := by rw [rp3_aXx H hj, hA]
  have hb : (rp3_S S X Y s x idx).a none (x k) = x j := by rw [rp3_aWx H hk, hB]
  have hm : (rp3_S S X Y s x idx).mate (some X) (x k) = none := by
    rw [rp3_mXx H hk, rp3_mX_W hk1 hk2]
  have hm2 : (rp3_S S X Y s x idx).mate none (x j) = some X := by
    rw [rp3_mWx H hj, rp3_mW_X hj1 hj2]
  exact ⟨rp2_pair _ _ _ _ _ ha hm hb hm2, rp2_pair _ _ _ _ _ hb hm2 ha hm⟩

theorem rp3_P_X (H : rp3_H S X Y s x idx) {j : ℕ} (hj : j < s) (h4 : j ≠ 4) :
    rp2_Pp (rp3_S S X Y s x idx) (some X) (x j) := by
  have hs := H.hs
  have hs7 := H.hs7
  rcases (show j = 1 ∨ (j = 0 ∨ j = 2 ∨ j = 5 ∨ (7 ≤ j ∧ j % 2 = 1)) ∨ j = 3 ∨ j = 8 ∨
    j = s - 1 ∨ (j % 4 = 2 ∧ 6 ≤ j ∧ j ≤ s - 5) ∨ (j % 4 = 0 ∧ 12 ≤ j) by omega)
    with h | h | h | h | h | h | h
  · subst h
    have := rp3_P_old H Y (x 1)
    rwa [rp3_nu_Y H.hXY, H.hix 1 hj, rp3_nY_1] at this
  · have := rp3_P_old H X (x j)
    rwa [rp3_nu_X, H.hix j hj, rp3_nX_X h] at this
  · subst h
    exact (rp3_PXW H hj (by omega) (rp3_A3 hs hs7) (rp3_B0 hs hs7) (by omega) (by omega)
      (by omega) (by omega)).1
  · subst h
    exact (rp3_PXW H hj (by omega) (rp3_A8 hs hs7) (rp3_B2 hs hs7 (by omega)) (by omega)
      (by omega) (by omega) (by omega)).1
  · subst h
    rcases (show s = 7 ∨ 11 ≤ s by omega) with h7 | h11
    · exact (rp3_PXW H hj (by omega) (rp3_A_last7 hs hs7 h7)
        (by rw [rp3_B2_7 hs hs7 h7]; omega) (by omega) (by omega) (by omega) (by omega)).1
    · exact (rp3_PXW H hj (by omega) (rp3_A_last hs hs7 h11) (rp3_B_s4 hs hs7 h11) (by omega)
        (by omega) (by omega) (by omega)).1
  · exact (rp3_PXW H hj (by omega) (rp3_A_2 hs hs7 h.1 h.2.1 h.2.2)
      (by rw [rp3_B_1 hs hs7 (by omega) (by omega) (by omega)]; omega) (by omega)
      (by omega) (by omega) (by omega)).1
  · exact (rp3_PXW H hj (by omega) (rp3_A_0 hs hs7 h.1 h.2)
      (by rw [rp3_B_3 hs hs7 (by omega) (by omega) (by omega)]; omega) (by omega)
      (by omega) (by omega) (by omega)).1

theorem rp3_P_W (H : rp3_H S X Y s x idx) {j : ℕ} (hj : j < s) (h5 : j ≠ 5) :
    rp2_Pp (rp3_S S X Y s x idx) none (x j) := by
  have hs := H.hs
  have hs7 := H.hs7
  rcases (show ¬(j = 0 ∨ j = 2 ∨ j = 5 ∨ (7 ≤ j ∧ j % 2 = 1)) ∨ j = 0 ∨ j = 2 ∨
    (11 ≤ s ∧ j = s - 4) ∨ (j % 4 = 1 ∧ 9 ≤ j) ∨ (j % 4 = 3 ∧ 7 ≤ j ∧ j ≤ s - 8) by omega)
    with h | h | h | h | h | h
  · have := rp3_P_old H X (x j)
    rwa [rp3_nu_X, H.hix j hj, rp3_nX_W h] at this
  · subst h
    exact (rp3_PXW H (j := 3) (by omega) hj (rp3_A3 hs hs7) (rp3_B0 hs hs7) (by omega)
      (by omega) (by omega) (by omega)).2
  · subst h
    rcases (show s = 7 ∨ 11 ≤ s by omega) with h7 | h11
    · exact (rp3_PXW H (j := s - 1) (by omega) hj (rp3_A_last7 hs hs7 h7)
        (by rw [rp3_B2_7 hs hs7 h7]; omega) (by omega) (by omega) (by omega) (by omega)).2
    · exact (rp3_PXW H (j := 8) (by omega) hj (rp3_A8 hs hs7) (rp3_B2 hs hs7 h11) (by omega)
        (by omega) (by omega) (by omega)).2
  · rw [h.2]
    exact (rp3_PXW H (j := s - 1) (by omega) (by omega) (rp3_A_last hs hs7 h.1)
      (rp3_B_s4 hs hs7 h.1) (by omega) (by omega) (by omega) (by omega)).2
  · exact (rp3_PXW H (j := j - 3) (by omega) hj
      (by rw [rp3_A_2 hs hs7 (by omega) (by omega) (by omega)]; omega)
      (rp3_B_1 hs hs7 h.1 (by omega) (by omega)) (by omega) (by omega) (by omega)
      (by omega)).2
  · exact (rp3_PXW H (j := j + 5) (by omega) hj
      (by rw [rp3_A_0 hs hs7 (by omega) (by omega)]; omega)
      (rp3_B_3 hs hs7 h.1 (by omega) h.2.2) (by omega) (by omega) (by omega)
      (by omega)).2

theorem rp3_P (H : rp3_H S X Y s x idx) (r' : Option ρ) {j : ℕ} (hj : j < s)
    (cY : ¬(r' = some Y ∧ j = 1)) (cX : ¬(r' = some X ∧ j = 4)) (cW : ¬(r' = none ∧ j = 5)) :
    rp2_Pp (rp3_S S X Y s x idx) r' (x j) := by
  rcases r' with _ | r
  · exact rp3_P_W H hj (fun h => cW ⟨rfl, h⟩)
  by_cases hrX : r = X
  · rw [hrX] at cX ⊢; exact rp3_P_X H hj (fun h => cX ⟨rfl, h⟩)
  by_cases hrY : r = Y
  · rw [hrY] at cY ⊢
    have h1 : j ≠ 1 := fun h => cY ⟨rfl, h⟩
    have := rp3_P_old H Y (x j)
    rwa [rp3_nu_Y H.hXY, H.hix j hj, rp3_nY_Y h1] at this
  have := rp3_P_old H r (x j)
  rwa [rp3_nu_r hrX hrY] at this

theorem rp3_quad (H : rp3_H S X Y s x idx)
    (hsurj : ∀ r', Surjective ((rp3_S S X Y s x idx).a r')) (r' : Option ρ) (v : σ)
    (c1 : ¬(r' = some Y ∧ v = x 4)) (c2 : ¬(r' = some X ∧ v = x 5))
    (c3 : ¬(r' = none ∧ v = x 1)) :
    (rp3_S S X Y s x idx).mate ((rp3_S S X Y s x idx).mate r' v)
        ((rp3_S S X Y s x idx).a ((rp3_S S X Y s x idx).mate r' v) v) = r' ∧
      (rp3_S S X Y s x idx).a r' ((rp3_S S X Y s x idx).a ((rp3_S S X Y s x idx).mate r' v) v)
        = v := by
  have hs := H.hs
  have hs7 := H.hs7
  obtain ⟨u, rfl⟩ := hsurj r' v
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ u = x j := ⟨idx u, H.hidx u, (H.hxi u).symm⟩
  have hP : rp2_Pp (rp3_S S X Y s x idx) r' (x j) := by
    refine rp3_P H r' hj ?_ ?_ ?_
    · rintro ⟨rfl, rfl⟩
      exact c1 ⟨rfl, by rw [rp3_sa_r (Ne.symm H.hXY), H.h1]⟩
    · rintro ⟨rfl, rfl⟩
      exact c2 ⟨rfl, by rw [rp3_aXx H hj, rp3_A4 hs hs7]⟩
    · rintro ⟨rfl, rfl⟩
      exact c3 ⟨rfl, by rw [rp3_aWx H hj, rp3_B5 hs hs7]⟩
  obtain ⟨p1, p2⟩ := hP
  rw [p1]
  exact ⟨p2, rfl⟩

theorem rp3_survq (H : rp3_H S X Y s x idx) (r : ρ) (u : σ) :
    ∃ r' : Option ρ, (rp3_S S X Y s x idx).a r' u = S.a r u ∧
      (rp3_S S X Y s x idx).mate ((rp3_S S X Y s x idx).mate r' (S.a r u))
          ((rp3_S S X Y s x idx).a ((rp3_S S X Y s x idx).mate r' (S.a r u)) (S.a r u)) = r' ∧
        (rp3_S S X Y s x idx).a r'
          ((rp3_S S X Y s x idx).a ((rp3_S S X Y s x idx).mate r' (S.a r u)) (S.a r u))
          = S.a r u := by
  refine ⟨rp3_nu X Y idx r u, rp3_surv H r u, ?_⟩
  obtain ⟨p1, p2⟩ := rp3_P_old H r u
  rw [rp3_surv H r u] at p1 p2
  rw [p1]
  exact ⟨p2, rp3_surv H r u⟩

theorem rp3_hex4 (H : rp3_H S X Y s x idx) :
    (rp3_S S X Y s x idx).mate (some Y) (x 4) = some X ∧
      (rp3_S S X Y s x idx).a (some X) (x 4) = x 5 := by
  have hs := H.hs
  have hs7 := H.hs7
  exact ⟨by rw [rp3_mYx H (by omega), rp3_mY_4], by rw [rp3_aXx H (by omega), rp3_A4 hs hs7]⟩

theorem rp3_hex5 (H : rp3_H S X Y s x idx) :
    (rp3_S S X Y s x idx).mate (some X) (x 5) = none ∧
      (rp3_S S X Y s x idx).a none (x 5) = x 1 := by
  have hs := H.hs
  have hs7 := H.hs7
  exact ⟨by rw [rp3_mXx H (by omega), rp3_mX_W (by omega) (by omega)],
    by rw [rp3_aWx H (by omega), rp3_B5 hs hs7]⟩

theorem rp3_hex1 (H : rp3_H S X Y s x idx) :
    (rp3_S S X Y s x idx).mate none (x 1) = some Y ∧
      (rp3_S S X Y s x idx).a (some Y) (x 1) = x 4 := by
  have hs7 := H.hs7
  exact ⟨by rw [rp3_mWx H (by omega), rp3_mW_1], by rw [rp3_sa_r (Ne.symm H.hXY), H.h1]⟩

/-! ## The cycle of rows around each symbol -/

theorem rp3_tuple (H : rp3_H S X Y s x idx) (v : σ) (gX gY : ρ)
    (hg : (idx v = 1 ∧ gX = S.mate Y v ∧ gY = S.mate X v) ∨
      (idx v ≠ 1 ∧ gX = S.mate X v ∧ gY = S.mate Y v)) :
    let F := fun o => (rp3_S S X Y s x idx).mate o v
    let e := fun t => rp3_nu X Y idx t v
    let φ := fun t => S.mate t v
    (∀ r, r ≠ X → r ≠ Y → ∃ i, F^[i] (e r) = e (φ r)) ∧ (∃ i, F^[i] (e X) = e gX) ∧
    (∃ i, F^[i] (e Y) = e gY) ∧ (∀ o, ∃ r i, F^[i] (e r) = o) ∧
    (∀ o, ∃ r i, F^[i] o = e r) := by
  intro F e φ
  have hs := H.hs
  have hs7 := H.hs7
  have hother : ∀ r, r ≠ X → r ≠ Y → e r = some r ∧ F (some r) = e (φ r) :=
    fun r h1 h2 => ⟨rp3_nu_r h1 h2 v, rp3_sm_r h1 h2 v⟩
  have hother' : ∀ r, r ≠ Y → r ≠ X → e r = some r ∧ F (some r) = e (φ r) :=
    fun r h1 h2 => hother r h2 h1
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ v = x j := ⟨idx v, H.hidx v, (H.hxi v).symm⟩
  have hjj : idx (x j) = j := H.hix j hj
  have fW : F none = rp3_mW X Y j (e (φ X)) := by
    show (rp3_S S X Y s x idx).mate none (x j) = _; rw [rp3_sm_W, hjj]
  have fX : F (some X) = rp3_mX j (e (φ X)) (e (φ Y)) := by
    show (rp3_S S X Y s x idx).mate (some X) (x j) = _; rw [rp3_sm_X, hjj]
  have fY : F (some Y) = rp3_mY X j (e (φ Y)) := by
    show (rp3_S S X Y s x idx).mate (some Y) (x j) = _; rw [rp3_sm_Y H.hXY, hjj]
  have eX : e X = rp3_nX X j := by
    show rp3_nu X Y idx X (x j) = _; rw [rp3_nu_X, hjj]
  have eY : e Y = rp3_nY X Y j := by
    show rp3_nu X Y idx Y (x j) = _; rw [rp3_nu_Y H.hXY, hjj]
  rw [hjj] at hg
  rcases (show j = 1 ∨ j = 4 ∨ (j = 0 ∨ j = 2 ∨ j = 5 ∨ (7 ≤ j ∧ j % 2 = 1)) ∨
    (j = 3 ∨ (6 ≤ j ∧ j % 2 = 0)) by omega) with h | h | h | h
  · -- split symbol: X: W, Y; Y: X'
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_right (by omega)
    subst h
    exact rep_shape X Y F e φ _ _ hother none (some Y) (some X)
      (by rw [eX, rp3_nX_W (by omega)])
      (by rw [fW, rp3_mW_1])
      (by rw [fY, rp3_mY_N (by omega)])
      (by rw [eY, rp3_nY_1])
      (by rw [fX, rp3_mX_N (by omega) (by omega)])
      (by rintro o (rfl | rfl | rfl) <;> simp)
  · -- X: W; Y: Y, X'
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    subst h
    obtain ⟨t1, t2, t3, t4, t5⟩ := rep_shape Y X F e φ _ _ hother' (some Y) (some X) none
      (by rw [eY, rp3_nY_Y (by omega)])
      (by rw [fY, rp3_mY_4])
      (by rw [fX, rp3_mX_4])
      (by rw [eX, rp3_nX_W (by omega)])
      (by rw [fW, rp3_mW_N (by omega) (by omega)])
      (fun _ h => h)
    exact ⟨fun r h1 h2 => t1 r h2 h1, t3, t2, t4, t5⟩
  · -- X: X', W; Y: Y
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact rep_shape X Y F e φ _ _ hother (some X) none (some Y)
      (by rw [eX, rp3_nX_X h])
      (by rw [fX, rp3_mX_W (by omega) h])
      (by rw [fW, rp3_mW_N (by omega) (by omega)])
      (by rw [eY, rp3_nY_Y (by omega)])
      (by rw [fY, rp3_mY_N (by omega)])
      (by rintro o (rfl | rfl | rfl) <;> simp)
  · -- X: W, X'; Y: Y
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact rep_shape X Y F e φ _ _ hother none (some X) (some Y)
      (by rw [eX, rp3_nX_W (by omega)])
      (by rw [fW, rp3_mW_X (by omega) h])
      (by rw [fX, rp3_mX_N (by omega) (by omega)])
      (by rw [eY, rp3_nY_Y (by omega)])
      (by rw [fY, rp3_mY_N (by omega)])
      (by rintro o (rfl | rfl | rfl) <;> simp)

theorem rp3_msurj (H : rp3_H S X Y s x idx) (v : σ) (t : ρ) : ∃ r, S.mate r v = t := by
  obtain ⟨q1, q2⟩ := H.hsplit.quad t (S.a t v)
  have hw := H.hinj t q2
  rw [hw] at q1
  exact ⟨_, q1⟩

theorem rp3_mcyc (H : rp3_H S X Y s x idx) (v : σ) (o o' : Option ρ) :
    ∃ i, (fun o => (rp3_S S X Y s x idx).mate o v)^[i] o = o' := by
  by_cases h1 : idx v = 1
  · obtain ⟨t1, t2, t3, t4, t5⟩ := rp3_tuple H v (S.mate Y v) (S.mate X v) (Or.inl ⟨h1, rfl, rfl⟩)
    have hv : v = x 1 := by rw [← H.hxi v, h1]
    subst hv
    refine rep_glue _ _ ?_ t4 t5 o o'
    have hcov := H.hsplit.mcyc₀
    have hsep := H.hsplit.sep
    obtain ⟨pX, pY⟩ := rep_periodic (fun r => S.mate r (x 1)) X Y (rp3_msurj H (x 1)) hcov hsep
    refine rep_split_trans (fun a b => ∃ i, (fun o => (rp3_S S X Y s x idx).mate o (x 1))^[i]
      (rp3_nu X Y idx a (x 1)) = rp3_nu X Y idx b (x 1)) (fun a => ⟨0, rfl⟩) ?_
      (fun r => S.mate r (x 1)) X Y t1 t2 t3 hcov hsep pX pY
    rintro a b c ⟨i, hi⟩ ⟨k, hk⟩
    exact ⟨k + i, by rw [iterate_add_apply, hi, hk]⟩
  · obtain ⟨t1, t2, t3, t4, t5⟩ := rp3_tuple H v (S.mate X v) (S.mate Y v) (Or.inr ⟨h1, rfl, rfl⟩)
    have hv : v ≠ x 1 := by
      intro h; apply h1; rw [h, H.hix 1 (by have := H.hs7; omega)]
    refine rep_glue _ _ ?_ t4 t5 o o'
    refine rep_R_of_trans _ _ (fun r => S.mate r v) ?_ (H.hsplit.mcyc v hv)
    intro r
    by_cases hrX : r = X
    · rw [hrX]; exact t2
    by_cases hrY : r = Y
    · rw [hrY]; exact t3
    exact t1 r hrX hrY

/-! ## Each row is one cycle -/

theorem rp3_iterA (H : rp3_H S X Y s x idx) : ∀ n i, i < s →
    ((rp3_S S X Y s x idx).a (some X))^[n] (x i) = x ((rp3_A s)^[n] i) := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    rw [iterate_succ_apply, iterate_succ_apply, rp3_sa_X, H.hix i hi]
    exact ih _ (rp3_A_lt H.hs H.hs7 hi)

theorem rp3_iterB (H : rp3_H S X Y s x idx) : ∀ n i, i < s →
    ((rp3_S S X Y s x idx).a none)^[n] (x i) = x ((rp3_B s)^[n] i) := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    rw [iterate_succ_apply, iterate_succ_apply, rp3_sa_W, H.hix i hi]
    exact ih _ (rp3_B_lt H.hs H.hs7 hi)

theorem rp3_acyc (H : rp3_H S X Y s x idx) (r' : Option ρ) (u v : σ) :
    ∃ i, ((rp3_S S X Y s x idx).a r')^[i] u = v := by
  rcases r' with _ | r
  · obtain ⟨n, hn⟩ := rp3_B_cyc H.hs H.hs7 (idx u) (idx v) (H.hidx u) (H.hidx v)
    refine ⟨n, ?_⟩
    rw [← H.hxi u, rp3_iterB H n _ (H.hidx u), hn, H.hxi]
  by_cases hrX : r = X
  · rw [hrX]
    obtain ⟨n, hn⟩ := rp3_A_cyc H.hs H.hs7 (idx u) (idx v) (H.hidx u) (H.hidx v)
    refine ⟨n, ?_⟩
    rw [← H.hxi u, rp3_iterA H n _ (H.hidx u), hn, H.hxi]
  · rw [show (rp3_S S X Y s x idx).a (some r) = S.a r from funext (rp3_sa_r hrX)]
    exact H.hsplit.acyc r u v

end main


/-- The repair of section 8 for `l = m + 1`: a split system with the pattern
`x 1, x 4, x 3, x 0` in the row `Y` and `s ≡ 3 (mod 4)` symbols becomes, with one more row, a
system in which all rows and all links are single cycles and the quadrangle rule holds
except at the three corners of one hexagonal face; every old step survives at a place where
the quadrangle rule holds. -/
theorem Sys.repair3 {ρ σ : Type} [Fintype σ] (S : Sys ρ σ) (X Y : ρ) (x₀ : σ)
    (hS : S.Split (S.a X x₀) X Y)
    (hs : Fintype.card σ % 4 = 3) (hs7 : 7 ≤ Fintype.card σ)
    (h1 : S.a Y (S.a X x₀) = (S.a X)^[4] x₀)
    (h2 : S.a Y ((S.a X)^[4] x₀) = (S.a X)^[3] x₀)
    (h3 : S.a Y ((S.a X)^[3] x₀) = x₀) :
    ∃ S' : Sys (Option ρ) σ,
      (∀ (r : Option ρ) (u v : σ), ∃ i : ℕ, (S'.a r)^[i] u = v) ∧
      (∀ (v : σ) (r t : Option ρ), ∃ i : ℕ, (fun z => S'.mate z v)^[i] r = t) ∧
      (S'.mate (some Y) ((S.a X)^[4] x₀) = some X ∧
        S'.a (some X) ((S.a X)^[4] x₀) = (S.a X)^[5] x₀) ∧
      (S'.mate (some X) ((S.a X)^[5] x₀) = none ∧
        S'.a none ((S.a X)^[5] x₀) = S.a X x₀) ∧
      (S'.mate none (S.a X x₀) = some Y ∧
        S'.a (some Y) (S.a X x₀) = (S.a X)^[4] x₀) ∧
      (∀ (r : Option ρ) (v : σ), ¬(r = some Y ∧ v = (S.a X)^[4] x₀) →
        ¬(r = some X ∧ v = (S.a X)^[5] x₀) → ¬(r = none ∧ v = S.a X x₀) →
        S'.mate (S'.mate r v) (S'.a (S'.mate r v) v) = r ∧
          S'.a r (S'.a (S'.mate r v) v) = v) ∧
      (∀ (r : ρ) (u : σ), ∃ r' : Option ρ, S'.a r' u = S.a r u ∧
        S'.mate (S'.mate r' (S.a r u)) (S'.a (S'.mate r' (S.a r u)) (S.a r u)) = r' ∧
          S'.a r' (S'.a (S'.mate r' (S.a r u)) (S.a r u)) = S.a r u) := by
  classical
  set s := Fintype.card σ with hsdef
  let x : ℕ → σ := fun i => (S.a X)^[i] x₀
  have hper : minimalPeriod (S.a X) x₀ = s := rp2_period _ x₀ (hS.acyc X)
  have hspos : 0 < s := by omega
  have hex : ∀ u, ∃ i, x i = u := fun u => hS.acyc X x₀ u
  let idx : σ → ℕ := fun u => Nat.find (hex u)
  have hxi : ∀ u, x (idx u) = u := fun u => Nat.find_spec (hex u)
  have hidx : ∀ u, idx u < s := by
    intro u
    obtain ⟨i, hi⟩ := hex u
    have : x (i % s) = u := by
      show (S.a X)^[i % s] x₀ = u
      rw [← hper, iterate_mod_minimalPeriod_eq]; exact hi
    exact lt_of_le_of_lt (Nat.find_min' (hex u) this) (Nat.mod_lt _ hspos)
  have hxinj : ∀ a b, a < s → b < s → x a = x b → a = b := by
    intro a b ha hb hab
    rw [← hper] at ha hb
    exact iterate_injOn_Iio_minimalPeriod (f := S.a X) (x := x₀) ha hb hab
  have hix : ∀ i, i < s → idx (x i) = i := fun i hi =>
    hxinj _ _ (hidx _) hi (hxi _)
  have hinj : ∀ r, Injective (S.a r) := fun r =>
    Finite.injective_iff_surjective.mpr (diag_surj _ (hS.acyc r))
  have H : rp3_H S X Y s x idx :=
    { hXY := hS.sep 0
      hs := hs
      hs7 := hs7
      hidx := hidx
      hxi := hxi
      hix := hix
      hxs := by
        show (S.a X)^[s] x₀ = x₀
        rw [← hper]; exact iterate_minimalPeriod
      hf := fun i => by
        show S.a X ((S.a X)^[i] x₀) = (S.a X)^[i + 1] x₀
        rw [iterate_succ_apply']
      h1 := h1
      h2 := h2
      h3 := h3
      hinj := hinj
      hsplit := hS }
  have hsurj : ∀ r', Surjective ((rp3_S S X Y s x idx).a r') :=
    fun r' => diag_surj _ (rp3_acyc H r')
  exact ⟨rp3_S S X Y s x idx, rp3_acyc H, rp3_mcyc H, rp3_hex4 H, rp3_hex5 H, rp3_hex1 H,
    fun r v c1 c2 c3 => rp3_quad H hsurj r v c1 c2 c3, rp3_survq H⟩

end WhiteGenus
