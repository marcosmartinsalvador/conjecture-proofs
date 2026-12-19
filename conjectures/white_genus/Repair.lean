import conjectures.white_genus.Split

/-!
# Repairing a split system while adding one row

PROOF.md, section 4 ("One more row", the replacement table and "Expanding a letter"), in
uniform index form. Input: a row system `S` on the rows `ρ` and `s = card σ` symbols,
`4 ∣ s`, `s ≥ 12`, two rows `X`, `Y` and a symbol `x₀`. Write `f = S.a X` and
`x i = f^[i] x₀` (`0 ≤ i < s`; `f` is one cycle through all symbols, so every symbol is
`x i` for exactly one `i < s`). Suppose

* `S` is split at `x 3`, with `X` and `Y` in the two different cycles around `x 3`;
* the row `Y` contains `x (s-1), x 2, x 1, x 3` consecutively
  (`S.a Y (x (s-1)) = x 2`, `S.a Y (x 2) = x 1`, `S.a Y (x 1) = x 3`).

Output: a **good** system `S'` on the rows `Option ρ` in which every old step survives. The
rows `some X`, `some Y` are the rewritten rows `X'`, `Y'`, and `none` is the new row `W`.
(Tested by machine against the program of the written proof on 61 systems, `m ≤ 33`.)

## The new rows (successor of `x i`, by the index `i`)

* `S'.a (some r) = S.a r` for `r ≠ X, Y`.
* `Y'`: as `Y`, except `x (s-1) ↦ x 1`, `x 1 ↦ x 2`, `x 2 ↦ x 3`
  (the segment `x (s-1), x 2, x 1, x 3` becomes `x (s-1), x 1, x 2, x 3`).
* `X'`, special indices first: `0 ↦ 1`, `1 ↦ s-1`, `2 ↦ s-3`, `3 ↦ 4`, `6 ↦ 0`,
  `s-4 ↦ s-7`, `s-3 ↦ s-2`, `s-2 ↦ 3`, `s-1 ↦ 2`; every other `i` (then `4 ≤ i ≤ s-5`):
  `i ↦ i+3` if `i % 4 = 0`, `i ↦ i+1` if `i % 4 = 1` or `3`, `i ↦ i-5` if `i % 4 = 2`.
  Cyclic order of `X'`:
  `0, 1, s-1, 2, s-3, s-2, 3, 4, 7, 8, 11, 12, …, s-8, s-5, s-4, s-7, s-6, s-11, s-10, …, 5, 6`
  (two steps from `4+4t` give `4+4(t+1)`, up to `s-4`; then two steps from `s-7-4t` give
  `s-7-4(t+1)`, down to `5`; then `6 ↦ 0`).
* `W`, special indices first: `0 ↦ 6`, `1 ↦ 3`, `2 ↦ 1`, `3 ↦ s-2`, `s-7 ↦ s-4`,
  `s-3 ↦ 2`, `s-2 ↦ s-1`, `s-1 ↦ 0`; every other `i` (then `4 ≤ i ≤ s-4`):
  `i ↦ i+1` if `i % 4 = 0` or `2`, `i ↦ i-3` if `i % 4 = 3`, `i ↦ i+5` if `i % 4 = 1`.
  Cyclic order of `W`:
  `s-1, 0, 6, 7, 4, 5, 10, 11, 8, 9, …, s-6, s-5, s-8, s-7, s-4, s-3, 2, 1, 3, s-2`
  (four steps from `6+4t` give `6+4(t+1)`, up to `s-6`).

## Where the old steps go

`ν r u` is the new row that holds the old step of the row `r` out of the symbol `u`:
* `ν r u = some r` for `r ≠ X, Y`;
* `ν X (x i)` (the step `x i → x (i+1)`): `Y'` for `i = 1, 2`; `W` for `i = s-1`; `X'` for
  `i = 0`; for every other `i`: `W` if `i` is even, `X'` if `i` is odd;
* `ν Y u`: `X'` for `u = x (s-1)`; `W` for `u = x 1, x 2`; `Y'` otherwise.
In each case `S'.a (ν r u) u = S.a r u` (this is the survival of the old steps).

The steps of the new rows that are not old steps come in reverse pairs:
`X': 1 → s-1` with `Y': s-1 → 1`; and with `W` on the other side:
`X': 2 → s-3`, `s-2 → 3`, `6 → 0`, `s-4 → s-7`, `i → i+3` (`i % 4 = 0`, `4 ≤ i ≤ s-8`),
`i → i-5` (`i % 4 = 2`, `10 ≤ i ≤ s-6`), each with its reverse in `W`.

## The new links (`S'.mate`), with `v = x j`

Every old step keeps its old partner (moved by `ν`), and the new steps are paired with their
reverses. Write `N t = ν t v` for the row that `ν` gives to the step of the old row `t` out
of `v`. In formulas:

* `r ≠ X, Y`: `S'.mate (some r) v = N (S.mate r v)`.
* `Y'`: `X'` if `j = 1`; `N (S.mate X v)` if `j = 2, 3`; `N (S.mate Y v)` otherwise.
* `X'`: `N (S.mate X v)` if `j = 1`; `N (S.mate Y v)` if `j = 2`; `Y'` if `j = s-1`;
  `N (S.mate X v)` if `j` is even and `j ≥ 4`; `W` otherwise (`j = 0`, and `j` odd with
  `3 ≤ j ≤ s-3`).
* `W`: `N (S.mate Y v)` if `j = 1, 3`; `N (S.mate X v)` if `j = 0` or `j` is odd and
  `j ≥ 5`; `X'` otherwise (`j` even, `2 ≤ j ≤ s-2`).

Consequently, around `v = x j` the new cycle is the old one with the old rows `X` and `Y`
replaced by short sequences (write `φ r = S.mate r v` for the old successor):

| `j` | `X` is replaced by | then goes to | `Y` is replaced by | then goes to |
|---|---|---|---|---|
| `0` | `X', W` | `N (φ X)` | `Y'` | `N (φ Y)` |
| `1` | `Y', X'` | `N (φ X)` | `W` | `N (φ Y)` |
| `2` | `Y'` | `N (φ X)` | `W, X'` | `N (φ Y)` |
| `3` | `X', W` | `N (φ Y)` | `Y'` | `N (φ X)` |
| even, `4 ≤ j ≤ s-2` | `W, X'` | `N (φ X)` | `Y'` | `N (φ Y)` |
| odd, `5 ≤ j ≤ s-3` | `X', W` | `N (φ X)` | `Y'` | `N (φ Y)` |
| `s-1` | `W` | `N (φ X)` | `X', Y'` | `N (φ Y)` |

and a row `r ≠ X, Y` goes to `N (φ r)`, i.e. to `φ r` or, when `φ r` is `X` or `Y`, to the
first row of the sequence that replaces it. At every `j ≠ 3` this is the old single cycle
with two substitutions. At `j = 3` the two exits are interchanged: the old link there has
two cycles, one through `X` and one through `Y`, and the interchange joins them into one.

## Why the quadrangle rule holds

`quad` for `S'` says: the step that arrives at `v` in the row `r'` is paired with a step
out of `v` in the row `S'.mate r' v`, and pairing is symmetric. If the arriving step is the
old step of `r` out of `u` (so `r' = ν r u`, `v = S.a r u`), its old partner is the step of
`t = S.mate r v` out of `v` (back to `u`, and `S.mate t u = r` by the old rule); it now sits
in `ν t v`, and the formulas above give `S'.mate (ν r u) v = ν t v` and, applied to the
partner, `S'.mate (ν t v) u = ν r u`. If the arriving step is new, the formulas give the row
of its reverse. (A direct case check by the class of `j` and of the rows also works.)
-/

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace WhiteGenus

open Function


def rep_A (s i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then s - 1 else if i = 2 then s - 3 else if i = 3 then 4
  else if i = 6 then 0 else if i = s - 4 then s - 7 else if i = s - 3 then s - 2
  else if i = s - 2 then 3 else if i = s - 1 then 2
  else if i % 4 = 0 then i + 3 else if i % 4 = 2 then i - 5 else i + 1

def rep_B (s i : ℕ) : ℕ :=
  if i = 0 then 6 else if i = 1 then 3 else if i = 2 then 1 else if i = 3 then s - 2
  else if i = s - 7 then s - 4 else if i = s - 3 then 2 else if i = s - 2 then s - 1
  else if i = s - 1 then 0 else if i % 4 = 3 then i - 3 else if i % 4 = 1 then i + 5 else i + 1

attribute [irreducible] rep_A rep_B

theorem rep_ite_t {α : Type} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem rep_ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- Reachability under iteration. -/
def rep_R (g : ℕ → ℕ) (a b : ℕ) : Prop := ∃ n, g^[n] a = b

theorem rep_R_refl (g : ℕ → ℕ) (a : ℕ) : rep_R g a a := ⟨0, rfl⟩

theorem rep_R_trans {g : ℕ → ℕ} {a b c : ℕ} (h1 : rep_R g a b) (h2 : rep_R g b c) :
    rep_R g a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨m + n, by rw [iterate_add_apply, hn, hm]⟩

theorem rep_R_step {g : ℕ → ℕ} {a b : ℕ} (h : g a = b) : rep_R g a b := ⟨1, h⟩

theorem rep_R_chain (g : ℕ → ℕ) (h : ℕ → ℕ) (T : ℕ)
    (hs : ∀ t, t < T → rep_R g (h t) (h (t + 1))) : ∀ t, t ≤ T → rep_R g (h 0) (h t) := by
  intro t
  induction t with
  | zero => intro _; exact rep_R_refl g _
  | succ t ih => intro ht; exact rep_R_trans (ih (by omega)) (hs t (by omega))

theorem rep_cyc_of (g : ℕ → ℕ) (s : ℕ) (h01 : rep_R g 0 1) (h10 : rep_R g 1 0)
    (hreach : ∀ k, k < s → rep_R g 0 k) : ∀ i k, i < s → k < s → ∃ n, g^[n] i = k := by
  obtain ⟨n1, hn1⟩ := h01
  obtain ⟨n2, hn2⟩ := h10
  have hL : g^[n2 + n1] 0 = 0 := by rw [iterate_add_apply, hn1, hn2]
  intro i k hi hk
  obtain ⟨m, rfl⟩ := hreach i hi
  obtain ⟨n, rfl⟩ := hreach k hk
  refine ⟨n + (n2 + n1 - 1) * m, ?_⟩
  have hpos : 1 ≤ n2 + n1 := by
    rcases Nat.eq_zero_or_pos n1 with h | h
    · subst h; simp at hn1
    · omega
  have hLm : g^[(n2 + n1) * m] 0 = 0 := by
    rw [iterate_mul]; exact iterate_fixed hL m
  rw [← iterate_add_apply, show n + (n2 + n1 - 1) * m + m = n + (n2 + n1) * m by
    rw [Nat.add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos],
    iterate_add_apply, hLm]

section arith
variable {s : ℕ} (hs4 : s % 4 = 0) (hs12 : 12 ≤ s)
include hs4 hs12

theorem rep_A_lt {i : ℕ} (hi : i < s) : rep_A s i < s := by
  unfold rep_A; split_ifs <;> omega

theorem rep_B_lt {i : ℕ} (hi : i < s) : rep_B s i < s := by
  unfold rep_B; split_ifs <;> omega

theorem rep_BA {i : ℕ} (h0 : i % 2 = 0) (h2 : 2 ≤ i) (h3 : i ≤ s - 2) :
    rep_B s (rep_A s i) = i ∧ (rep_A s i = 0 ∨ (rep_A s i % 2 = 1 ∧ 3 ≤ rep_A s i ∧ rep_A s i ≤ s - 3)) := by
  rcases (show i = 2 ∨ i = 6 ∨ i = s - 4 ∨ i = s - 2 ∨ (i % 4 = 0 ∧ 4 ≤ i ∧ i ≤ s - 8) ∨
    (i % 4 = 2 ∧ 10 ≤ i ∧ i ≤ s - 6) by omega) with h | h | h | h | h | h
  · rw [show rep_A s i = s - 3 by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_B s (s - 3) = i by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega
  · rw [show rep_A s i = 0 by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_B s 0 = i by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega
  · rw [show rep_A s i = s - 7 by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_B s (s - 7) = i by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega
  · rw [show rep_A s i = 3 by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_B s 3 = i by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega
  · rw [show rep_A s i = i + 3 by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_B s (i + 3) = i by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega
  · rw [show rep_A s i = i - 5 by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_B s (i - 5) = i by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega

theorem rep_AB {i : ℕ} (h : i = 0 ∨ i = 3 ∨ (i % 2 = 1 ∧ 5 ≤ i ∧ i ≤ s - 3)) :
    rep_A s (rep_B s i) = i ∧ (rep_B s i % 2 = 0 ∧ 2 ≤ rep_B s i ∧ rep_B s i ≤ s - 2) := by
  rcases (show i = 0 ∨ i = 3 ∨ i = s - 7 ∨ i = s - 3 ∨ (i % 4 = 3 ∧ 7 ≤ i ∧ i ≤ s - 5) ∨
    (i % 4 = 1 ∧ 5 ≤ i ∧ i ≤ s - 11) by omega) with h | h | h | h | h | h
  · rw [show rep_B s i = 6 by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_A s 6 = i by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega
  · rw [show rep_B s i = s - 2 by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_A s (s - 2) = i by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega
  · rw [show rep_B s i = s - 4 by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_A s (s - 4) = i by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega
  · rw [show rep_B s i = 2 by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_A s 2 = i by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega
  · rw [show rep_B s i = i - 3 by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_A s (i - 3) = i by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega
  · rw [show rep_B s i = i + 5 by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega, show rep_A s (i + 5) = i by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega]; omega

theorem rep_A_odd {i : ℕ} (h : i = 0 ∨ (i % 2 = 1 ∧ 3 ≤ i ∧ i ≤ s - 3)) : rep_A s i = i + 1 :=
  by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega

theorem rep_A_last : rep_A s (s - 1) = 2 := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega

theorem rep_B_even {i : ℕ} (h : i % 2 = 0 ∧ 4 ≤ i ∧ i ≤ s - 2) : rep_B s i = i + 1 :=
  by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega

theorem rep_B_1 : rep_B s 1 = 3 := by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
theorem rep_B_2 : rep_B s 2 = 1 := by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
theorem rep_B_last : rep_B s (s - 1) = 0 := by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega

set_option maxHeartbeats 2000000 in
theorem rep_A_cyc : ∀ i k, i < s → k < s → ∃ n, (rep_A s)^[n] i = k := by
  have st : ∀ a b, rep_A s a = b → rep_R (rep_A s) a b := fun a b h => rep_R_step h
  have e0 : rep_A s 0 = 1 := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
  have e1 : rep_A s 1 = s - 1 := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
  have e2 : rep_A s (s - 1) = 2 := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
  have e3 : rep_A s 2 = s - 3 := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
  have e4 : rep_A s (s - 3) = s - 2 := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
  have e5 : rep_A s (s - 2) = 3 := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
  have e6 : rep_A s 3 = 4 := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
  have e7 : rep_A s (s - 4) = s - 7 := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
  have e8 : rep_A s 5 = 6 := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
  have e9 : rep_A s 6 = 0 := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
  have r01 := st _ _ e0
  have r1s1 := rep_R_trans r01 (st _ _ e1)
  have r02 := rep_R_trans r1s1 (st _ _ e2)
  have r0s3 := rep_R_trans r02 (st _ _ e3)
  have r0s2 := rep_R_trans r0s3 (st _ _ e4)
  have r03 := rep_R_trans r0s2 (st _ _ e5)
  have r04 := rep_R_trans r03 (st _ _ e6)
  have r14 : rep_R (rep_A s) 1 4 :=
    rep_R_trans (st _ _ e1) (rep_R_trans (st _ _ e2) (rep_R_trans (st _ _ e3)
      (rep_R_trans (st _ _ e4) (rep_R_trans (st _ _ e5) (st _ _ e6)))))
  -- ascending chain
  have up := rep_R_chain (rep_A s) (fun t => 4 + 4 * t) ((s - 8) / 4) (by
    intro t ht
    have a1 : rep_A s (4 + 4 * t) = 7 + 4 * t := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
    have a2 : rep_A s (7 + 4 * t) = 4 + 4 * (t + 1) := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
    exact rep_R_trans (st _ _ a1) (st _ _ a2))
  have down := rep_R_chain (rep_A s) (fun t => s - 7 - 4 * t) ((s - 12) / 4) (by
    intro t ht
    have a1 : rep_A s (s - 7 - 4 * t) = s - 6 - 4 * t := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
    have a2 : rep_A s (s - 6 - 4 * t) = s - 7 - 4 * (t + 1) := 
      by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
    exact rep_R_trans (st _ _ a1) (st _ _ a2))
  have h4s4 : rep_R (rep_A s) 4 (s - 4) := by
    have : rep_R (rep_A s) 4 (4 + 4 * ((s - 8) / 4)) := up ((s - 8) / 4) le_rfl
    rwa [show 4 + 4 * ((s - 8) / 4) = s - 4 by omega] at this
  have hs75 : rep_R (rep_A s) (s - 7) 5 := by
    have : rep_R (rep_A s) (s - 7) (s - 7 - 4 * ((s - 12) / 4)) := down ((s - 12) / 4) le_rfl
    rwa [show s - 7 - 4 * ((s - 12) / 4) = 5 by omega] at this
  have r0s7 := rep_R_trans r04 (rep_R_trans h4s4 (st _ _ e7))
  have r10 : rep_R (rep_A s) 1 0 :=
    rep_R_trans r14 (rep_R_trans h4s4 (rep_R_trans (st _ _ e7)
      (rep_R_trans hs75 (rep_R_trans (st _ _ e8) (st _ _ e9)))))
  apply rep_cyc_of _ s r01 r10
  intro k hk
  have c0 : ∀ k, k % 4 = 0 → 4 ≤ k → k ≤ s - 4 → rep_R (rep_A s) 0 k := by
    intro k h1 h2 h3
    have : rep_R (rep_A s) 4 (4 + 4 * ((k - 4) / 4)) := up ((k - 4) / 4) (by omega)
    rw [show 4 + 4 * ((k - 4) / 4) = k by omega] at this
    exact rep_R_trans r04 this
  have c1 : ∀ k, k % 4 = 1 → 5 ≤ k → k ≤ s - 7 → rep_R (rep_A s) 0 k := by
    intro k h1 h2 h3
    have : rep_R (rep_A s) (s - 7) (s - 7 - 4 * ((s - 7 - k) / 4)) :=
      down ((s - 7 - k) / 4) (by omega)
    rw [show s - 7 - 4 * ((s - 7 - k) / 4) = k by omega] at this
    exact rep_R_trans r0s7 this
  by_cases hk0 : k = 0
  · subst hk0; exact rep_R_refl _ _
  by_cases hk1 : k = 1
  · subst hk1; exact r01
  by_cases hk2 : k = 2
  · subst hk2; exact r02
  by_cases hk3 : k = 3
  · subst hk3; exact r03
  by_cases hk4 : k = s - 1
  · subst hk4; exact r1s1
  by_cases hk5 : k = s - 2
  · subst hk5; exact r0s2
  by_cases hk6 : k = s - 3
  · subst hk6; exact r0s3
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with hr | hr | hr | hr
  · exact c0 k hr (by omega) (by omega)
  · exact c1 k hr (by omega) (by omega)
  · have a : rep_A s (k - 1) = k := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
    exact rep_R_trans (c1 (k - 1) (by omega) (by omega) (by omega)) (st _ _ a)
  · have a : rep_A s (k - 3) = k := by simp (disch := omega) only [rep_A, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
    exact rep_R_trans (c0 (k - 3) (by omega) (by omega) (by omega)) (st _ _ a)

set_option maxHeartbeats 2000000 in
theorem rep_B_cyc : ∀ i k, i < s → k < s → ∃ n, (rep_B s)^[n] i = k := by
  have st : ∀ a b, rep_B s a = b → rep_R (rep_B s) a b := fun a b h => rep_R_step h
  have up := rep_R_chain (rep_B s) (fun t => 6 + 4 * t) ((s - 12) / 4) (by
    intro t ht
    have a1 : rep_B s (6 + 4 * t) = 7 + 4 * t := by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
    have a2 : rep_B s (7 + 4 * t) = 4 + 4 * t := by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
    have a3 : rep_B s (4 + 4 * t) = 5 + 4 * t := by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
    have a4 : rep_B s (5 + 4 * t) = 6 + 4 * (t + 1) := by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega
    exact rep_R_trans (st _ _ a1) (rep_R_trans (st _ _ a2) (rep_R_trans (st _ _ a3) (st _ _ a4))))
  have r06 : rep_R (rep_B s) 0 6 := st _ _ (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega)
  have r0s6 : rep_R (rep_B s) 0 (s - 6) := by
    have : rep_R (rep_B s) 6 (6 + 4 * ((s - 12) / 4)) := up ((s - 12) / 4) le_rfl
    rw [show 6 + 4 * ((s - 12) / 4) = s - 6 by omega] at this
    exact rep_R_trans r06 this
  have r0s4 : rep_R (rep_B s) 0 (s - 4) := by
    refine rep_R_trans r0s6 (rep_R_trans (st (s - 6) (s - 5) (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega)) ?_)
    refine rep_R_trans (st (s - 5) (s - 8) (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega)) ?_
    refine rep_R_trans (st (s - 8) (s - 7) (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega)) ?_
    exact st (s - 7) (s - 4) (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega)
  have r0s3 := rep_R_trans r0s4 (st (s - 4) (s - 3) (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega))
  have r02 := rep_R_trans r0s3 (st (s - 3) 2 (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega))
  have r01 := rep_R_trans r02 (st 2 1 (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega))
  have r13 : rep_R (rep_B s) 1 3 := st 1 3 (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega)
  have r1s2 := rep_R_trans r13 (st 3 (s - 2) (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega))
  have r1s1 := rep_R_trans r1s2 (st (s - 2) (s - 1) (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega))
  have r10 := rep_R_trans r1s1 (st (s - 1) 0 (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega))
  apply rep_cyc_of _ s r01 r10
  intro k hk
  have c2 : ∀ k, k % 4 = 2 → 6 ≤ k → k ≤ s - 6 → rep_R (rep_B s) 0 k := by
    intro k h1 h2 h3
    have : rep_R (rep_B s) 6 (6 + 4 * ((k - 6) / 4)) := up ((k - 6) / 4) (by omega)
    rw [show 6 + 4 * ((k - 6) / 4) = k by omega] at this
    exact rep_R_trans r06 this
  have c3 : ∀ k, k % 4 = 3 → 7 ≤ k → k ≤ s - 5 → rep_R (rep_B s) 0 k := by
    intro k h1 h2 h3
    exact rep_R_trans (c2 (k - 1) (by omega) (by omega) (by omega)) (st _ _ (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega))
  have c0 : ∀ k, k % 4 = 0 → 4 ≤ k → k ≤ s - 8 → rep_R (rep_B s) 0 k := by
    intro k h1 h2 h3
    exact rep_R_trans (c3 (k + 3) (by omega) (by omega) (by omega)) (st _ _ (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega))
  have c1 : ∀ k, k % 4 = 1 → 5 ≤ k → k ≤ s - 7 → rep_R (rep_B s) 0 k := by
    intro k h1 h2 h3
    exact rep_R_trans (c0 (k - 1) (by omega) (by omega) (by omega)) (st _ _ (by simp (disch := omega) only [rep_B, rep_ite_t, rep_ite_f] <;> (try split_ifs) <;> omega))
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = s - 4 ∨ k = s - 3 ∨ k = s - 2 ∨ k = s - 1 ∨
    (k % 4 = 0 ∧ 4 ≤ k ∧ k ≤ s - 8) ∨ (k % 4 = 1 ∧ 5 ≤ k ∧ k ≤ s - 7) ∨
    (k % 4 = 2 ∧ 6 ≤ k ∧ k ≤ s - 6) ∨ (k % 4 = 3 ∧ 7 ≤ k ∧ k ≤ s - 5) by omega)
    with h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact rep_R_refl _ _
  · subst h; exact r01
  · subst h; exact r02
  · subst h; exact rep_R_trans r01 r13
  · rw [h]; exact r0s4
  · rw [h]; exact r0s3
  · rw [h]; exact rep_R_trans r01 r1s2
  · rw [h]; exact rep_R_trans r01 r1s1
  · exact c0 k h.1 h.2.1 h.2.2
  · exact c1 k h.1 h.2.1 h.2.2
  · exact c2 k h.1 h.2.1 h.2.2
  · exact c3 k h.1 h.2.1 h.2.2

end arith

/-! ## Generic lemmas on reachability -/

theorem rep_glue {α β : Type} (F : α → α) (e : β → α) (hR : ∀ a b, ∃ i, F^[i] (e a) = e b)
    (hin : ∀ o, ∃ r i, F^[i] (e r) = o) (hout : ∀ o, ∃ r i, F^[i] o = e r) :
    ∀ o o', ∃ i, F^[i] o = o' := by
  intro o o'
  obtain ⟨r1, i1, h1⟩ := hout o
  obtain ⟨r2, i2, h2⟩ := hin o'
  obtain ⟨i, hi⟩ := hR r1 r2
  exact ⟨i2 + i + i1, by rw [iterate_add_apply, iterate_add_apply, h1, hi, h2]⟩

theorem rep_R_of_trans {α β : Type} (F : α → α) (e : β → α) (ψ : β → β)
    (hstep : ∀ r, ∃ i, F^[i] (e r) = e (ψ r)) (hψ : ∀ r t, ∃ k, ψ^[k] r = t) :
    ∀ a b, ∃ i, F^[i] (e a) = e b := by
  have hk : ∀ k r, ∃ i, F^[i] (e r) = e (ψ^[k] r) := by
    intro k
    induction k with
    | zero => intro r; exact ⟨0, rfl⟩
    | succ k ih =>
      intro r
      obtain ⟨i, hi⟩ := ih r
      obtain ⟨j, hj⟩ := hstep (ψ^[k] r)
      exact ⟨j + i, by rw [iterate_add_apply, hi, hj, iterate_succ_apply']⟩
  intro a b
  obtain ⟨k, rfl⟩ := hψ a b
  exact hk k a

theorem rep_shape {ρ : Type} (X Y : ρ) (F : Option ρ → Option ρ) (e : ρ → Option ρ)
    (φ : ρ → ρ) (gX gY : ρ)
    (hother : ∀ r, r ≠ X → r ≠ Y → e r = some r ∧ F (some r) = e (φ r))
    (a b c : Option ρ) (ha : e X = a) (hb : F a = b) (hbX : F b = e gX) (hc : e Y = c)
    (hcY : F c = e gY)
    (hcov : ∀ o, o = some X ∨ o = some Y ∨ o = none → o = a ∨ o = b ∨ o = c) :
    (∀ r, r ≠ X → r ≠ Y → ∃ i, F^[i] (e r) = e (φ r)) ∧ (∃ i, F^[i] (e X) = e gX) ∧
    (∃ i, F^[i] (e Y) = e gY) ∧ (∀ o, ∃ r i, F^[i] (e r) = o) ∧
    (∀ o, ∃ r i, F^[i] o = e r) := by
  refine ⟨fun r h1 h2 => ⟨1, by rw [(hother r h1 h2).1]; exact (hother r h1 h2).2⟩,
    ⟨2, by show F (F (e X)) = _; rw [ha, hb, hbX]⟩, ⟨1, by show F (e Y) = _; rw [hc, hcY]⟩,
    ?_, ?_⟩
  · intro o
    have key : o = a ∨ o = b ∨ o = c → ∃ r i, F^[i] (e r) = o := by
      rintro (h | h | h)
      · exact ⟨X, 0, by rw [h, ← ha]; rfl⟩
      · exact ⟨X, 1, by rw [h, ← hb, ← ha]; rfl⟩
      · exact ⟨Y, 0, by rw [h, ← hc]; rfl⟩
    rcases o with _ | r
    · exact key (hcov _ (Or.inr (Or.inr rfl)))
    · by_cases h1 : r = X
      · subst h1; exact key (hcov _ (Or.inl rfl))
      by_cases h2 : r = Y
      · subst h2; exact key (hcov _ (Or.inr (Or.inl rfl)))
      exact ⟨r, 0, (hother r h1 h2).1⟩
  · intro o
    have key : o = a ∨ o = b ∨ o = c → ∃ r i, F^[i] o = e r := by
      rintro (h | h | h)
      · exact ⟨gX, 2, by rw [h]; show F (F a) = _; rw [hb, hbX]⟩
      · exact ⟨gX, 1, by rw [h]; exact hbX⟩
      · exact ⟨gY, 1, by rw [h]; exact hcY⟩
    rcases o with _ | r
    · exact key (hcov _ (Or.inr (Or.inr rfl)))
    · by_cases h1 : r = X
      · subst h1; exact key (hcov _ (Or.inl rfl))
      by_cases h2 : r = Y
      · subst h2; exact key (hcov _ (Or.inr (Or.inl rfl)))
      exact ⟨r, 0, (hother r h1 h2).1.symm⟩

theorem rep_periodic {ρ : Type} (φ : ρ → ρ) (X Y : ρ) (hsurj : ∀ t, ∃ r, φ r = t)
    (hcov : ∀ r, (∃ i, φ^[i] X = r) ∨ (∃ i, φ^[i] Y = r)) (hsep : ∀ i, φ^[i] X ≠ Y) :
    (∃ p, 0 < p ∧ φ^[p] X = X) ∧ (∃ p, 0 < p ∧ φ^[p] Y = Y) := by
  have hY : ∃ p, 0 < p ∧ φ^[p] Y = Y := by
    obtain ⟨q, hq⟩ := hsurj Y
    rcases hcov q with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact absurd (by rw [iterate_succ_apply', hi, hq]) (hsep (i + 1))
    · exact ⟨i + 1, by omega, by rw [iterate_succ_apply', hi, hq]⟩
  refine ⟨?_, hY⟩
  obtain ⟨q, hq⟩ := hsurj X
  rcases hcov q with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨i + 1, by omega, by rw [iterate_succ_apply', hi, hq]⟩
  · exfalso
    obtain ⟨p, hp, hpY⟩ := hY
    have hYX : φ^[i + 1] Y = X := by rw [iterate_succ_apply', hi, hq]
    have hper : φ^[p * (i + 1)] Y = Y := by rw [iterate_mul]; exact iterate_fixed hpY _
    apply hsep ((p - 1) * (i + 1))
    rw [← hYX, ← iterate_add_apply, show (p - 1) * (i + 1) + (i + 1) = p * (i + 1) by
      rcases p with _ | p
      · omega
      · simp [Nat.succ_mul]]
    exact hper

theorem rep_split_trans {ρ : Type} (R : ρ → ρ → Prop) (hrefl : ∀ a, R a a)
    (htrans : ∀ a b c, R a b → R b c → R a c) (φ : ρ → ρ) (X Y : ρ)
    (hst : ∀ r, r ≠ X → r ≠ Y → R r (φ r)) (hX : R X (φ Y)) (hY : R Y (φ X))
    (hcov : ∀ r, (∃ i, φ^[i] X = r) ∨ (∃ i, φ^[i] Y = r)) (hsep : ∀ i, φ^[i] X ≠ Y)
    (hpX : ∃ p, 0 < p ∧ φ^[p] X = X) (hpY : ∃ p, 0 < p ∧ φ^[p] Y = Y) :
    ∀ a b, R a b := by
  classical
  -- for one of the two cycles
  have cyc : ∀ (Z Z' : ρ) (hp : ∃ p, 0 < p ∧ φ^[p] Z = Z)
      (hne : ∀ k, 0 < k → k < Nat.find hp → φ^[k] Z ≠ X ∧ φ^[k] Z ≠ Y)
      (hin : R Z' (φ Z)),
      R (φ Z) Z ∧ ∀ i, R (φ^[i] Z) Z ∧ R Z' (φ^[i] Z) := by
    intro Z Z' hp hne hin
    set p := Nat.find hp with hpdef
    have hp0 : 0 < p := (Nat.find_spec hp).1
    have hpp : φ^[p] Z = Z := (Nat.find_spec hp).2
    have chain : ∀ d i, 1 ≤ i → i + d ≤ p → R (φ^[i] Z) (φ^[i + d] Z) := by
      intro d
      induction d with
      | zero => intro i _ _; exact hrefl _
      | succ d ih =>
        intro i h1 h2
        refine htrans _ _ _ (ih i h1 (by omega)) ?_
        have hn := hne (i + d) (by omega) (by omega)
        have := hst _ hn.1 hn.2
        rwa [← iterate_succ_apply' φ] at this
    have h1 : R (φ Z) Z := by
      have := chain (p - 1) 1 le_rfl (by omega)
      rwa [show 1 + (p - 1) = p by omega, hpp] at this
    refine ⟨h1, fun i => ?_⟩
    have hmod : φ^[i] Z = φ^[i % p] Z := ((show IsPeriodicPt φ p Z from hpp).iterate_mod_apply i).symm
    rw [hmod]
    have hlt := Nat.mod_lt i hp0
    rcases Nat.eq_zero_or_pos (i % p) with h0 | h0
    · rw [h0]; exact ⟨hrefl _, htrans _ _ _ hin h1⟩
    · constructor
      · have := chain (p - i % p) (i % p) h0 (by omega)
        rwa [show i % p + (p - i % p) = p by omega, hpp] at this
      · have := chain (i % p - 1) 1 le_rfl (by omega)
        rw [show 1 + (i % p - 1) = i % p by omega] at this
        exact htrans _ _ _ hin this
  have neX : ∀ k, 0 < k → k < Nat.find hpX → φ^[k] X ≠ X ∧ φ^[k] X ≠ Y :=
    fun k hk hk' => ⟨fun h => Nat.find_min hpX hk' ⟨hk, h⟩, hsep k⟩
  have neY : ∀ k, 0 < k → k < Nat.find hpY → φ^[k] Y ≠ X ∧ φ^[k] Y ≠ Y := by
    intro k hk hk'
    refine ⟨fun h => ?_, fun h => Nat.find_min hpY hk' ⟨hk, h⟩⟩
    obtain ⟨hp0, hpp⟩ := Nat.find_spec hpY
    apply hsep (Nat.find hpY - k)
    rw [← h, ← iterate_add_apply, show Nat.find hpY - k + k = Nat.find hpY by omega, hpp]
  obtain ⟨cX1, cX2⟩ := cyc X Y hpX neX hY
  obtain ⟨cY1, cY2⟩ := cyc Y X hpY neY hX
  have hXY : R X Y := (cY2 0).2
  have hYX : R Y X := (cX2 0).2
  have toX : ∀ r, R r X ∧ R X r := by
    intro r
    rcases hcov r with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨(cX2 i).1, htrans _ _ _ hXY (cX2 i).2⟩
    · exact ⟨htrans _ _ _ (cY2 i).1 hYX, (cY2 i).2⟩
  intro a b
  exact htrans _ _ _ (toX a).1 (toX b).2

/-! ## The new system -/

section sysdef
variable {ρ σ : Type} [DecidableEq ρ]

def rep_nX (X Y : ρ) (s j : ℕ) : Option ρ :=
  if j = 1 ∨ j = 2 then some Y else if j = s - 1 then none else if j = 0 then some X
  else if j % 2 = 0 then none else some X

def rep_nY (X Y : ρ) (s j : ℕ) : Option ρ :=
  if j = s - 1 then some X else if j = 1 ∨ j = 2 then none else some Y

def rep_nu (X Y : ρ) (s : ℕ) (idx : σ → ℕ) (r : ρ) (u : σ) : Option ρ :=
  if r = X then rep_nX X Y s (idx u) else if r = Y then rep_nY X Y s (idx u) else some r

def rep_mX (Y : ρ) (s j : ℕ) (NX NY : Option ρ) : Option ρ :=
  if j = 1 then NX else if j = 2 then NY else if j = s - 1 then some Y
  else if j % 2 = 0 ∧ 4 ≤ j then NX else none

def rep_mY (X : ρ) (j : ℕ) (NX NY : Option ρ) : Option ρ :=
  if j = 1 then some X else if j = 2 ∨ j = 3 then NX else NY

def rep_mW (X : ρ) (j : ℕ) (NX NY : Option ρ) : Option ρ :=
  if j = 1 ∨ j = 3 then NY else if j = 0 ∨ (j % 2 = 1 ∧ 5 ≤ j) then NX else some X

def rep_aY (S : Sys ρ σ) (Y : ρ) (s : ℕ) (x : ℕ → σ) (idx : σ → ℕ) (u : σ) : σ :=
  if idx u = s - 1 then x 1 else if idx u = 1 then x 2 else if idx u = 2 then x 3 else S.a Y u

def rep_S (S : Sys ρ σ) (X Y : ρ) (s : ℕ) (x : ℕ → σ) (idx : σ → ℕ) : Sys (Option ρ) σ where
  a o u := match o with
    | some r => if r = X then x (rep_A s (idx u)) else if r = Y then rep_aY S Y s x idx u
        else S.a r u
    | none => x (rep_B s (idx u))
  mate o v := match o with
    | some r => if r = X then rep_mX Y s (idx v) (rep_nu X Y s idx (S.mate X v) v)
          (rep_nu X Y s idx (S.mate Y v) v)
        else if r = Y then rep_mY X (idx v) (rep_nu X Y s idx (S.mate X v) v)
          (rep_nu X Y s idx (S.mate Y v) v)
        else rep_nu X Y s idx (S.mate r v) v
    | none => rep_mW X (idx v) (rep_nu X Y s idx (S.mate X v) v)
          (rep_nu X Y s idx (S.mate Y v) v)

variable {S : Sys ρ σ} {X Y : ρ} {s : ℕ} {x : ℕ → σ} {idx : σ → ℕ}

theorem rep_sa_X (u : σ) : (rep_S S X Y s x idx).a (some X) u = x (rep_A s (idx u)) := by
  simp [rep_S]
theorem rep_sa_Y (hXY : X ≠ Y) (u : σ) :
    (rep_S S X Y s x idx).a (some Y) u = rep_aY S Y s x idx u := by
  simp [rep_S, Ne.symm hXY]
theorem rep_sa_r {r : ρ} (h1 : r ≠ X) (h2 : r ≠ Y) (u : σ) :
    (rep_S S X Y s x idx).a (some r) u = S.a r u := by
  simp [rep_S, h1, h2]
theorem rep_sa_N (u : σ) : (rep_S S X Y s x idx).a none u = x (rep_B s (idx u)) := by
  simp [rep_S]
theorem rep_sm_X (v : σ) : (rep_S S X Y s x idx).mate (some X) v =
    rep_mX Y s (idx v) (rep_nu X Y s idx (S.mate X v) v) (rep_nu X Y s idx (S.mate Y v) v) := by
  simp [rep_S]
theorem rep_sm_Y (hXY : X ≠ Y) (v : σ) : (rep_S S X Y s x idx).mate (some Y) v =
    rep_mY X (idx v) (rep_nu X Y s idx (S.mate X v) v) (rep_nu X Y s idx (S.mate Y v) v) := by
  simp [rep_S, Ne.symm hXY]
theorem rep_sm_r {r : ρ} (h1 : r ≠ X) (h2 : r ≠ Y) (v : σ) :
    (rep_S S X Y s x idx).mate (some r) v = rep_nu X Y s idx (S.mate r v) v := by
  simp [rep_S, h1, h2]
theorem rep_sm_N (v : σ) : (rep_S S X Y s x idx).mate none v =
    rep_mW X (idx v) (rep_nu X Y s idx (S.mate X v) v) (rep_nu X Y s idx (S.mate Y v) v) := by
  simp [rep_S]
theorem rep_nu_X (u : σ) : rep_nu X Y s idx X u = rep_nX X Y s (idx u) := by
  simp [rep_nu]
theorem rep_nu_Y (hXY : X ≠ Y) (u : σ) : rep_nu X Y s idx Y u = rep_nY X Y s (idx u) := by
  simp [rep_nu, Ne.symm hXY]
theorem rep_nu_r {r : ρ} (h1 : r ≠ X) (h2 : r ≠ Y) (u : σ) : rep_nu X Y s idx r u = some r := by
  simp [rep_nu, h1, h2]

end sysdef

/-! ## Hypotheses, survival of old steps, and the links of old steps -/

section main
variable {ρ σ : Type} [DecidableEq ρ]

structure rep_H (S : Sys ρ σ) (X Y : ρ) (s : ℕ) (x : ℕ → σ) (idx : σ → ℕ) : Prop where
  hXY : X ≠ Y
  hs4 : s % 4 = 0
  hs12 : 12 ≤ s
  hidx : ∀ u, idx u < s
  hxi : ∀ u, x (idx u) = u
  hix : ∀ i, i < s → idx (x i) = i
  hxs : x s = x 0
  hf : ∀ i, S.a X (x i) = x (i + 1)
  h1 : S.a Y (x (s - 1)) = x 2
  h2 : S.a Y (x 2) = x 1
  h3 : S.a Y (x 1) = x 3
  hinj : ∀ r, Injective (S.a r)
  hsplit : S.Split (x 3) X Y

variable {S : Sys ρ σ} {X Y : ρ} {s : ℕ} {x : ℕ → σ} {idx : σ → ℕ}

theorem rep_surv (H : rep_H S X Y s x idx) (r : ρ) (u : σ) :
    (rep_S S X Y s x idx).a (rep_nu X Y s idx r u) u = S.a r u := by
  have hs4 := H.hs4
  have hs12 := H.hs12
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ u = x j := ⟨idx u, H.hidx u, (H.hxi u).symm⟩
  by_cases hrX : r = X
  · rw [hrX, rep_nu_X, H.hix j hj, H.hf]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = s - 1 ∨ (j % 2 = 0 ∧ 4 ≤ j ∧ j ≤ s - 2) ∨
      (j % 2 = 1 ∧ 3 ≤ j ∧ j ≤ s - 3) by omega) with h | h | h | h | h | h
    · rw [show rep_nX X Y s j = some X by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rep_sa_X, H.hix j hj, rep_A_odd hs4 hs12 (Or.inl h)]
    · rw [show rep_nX X Y s j = some Y by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rep_sa_Y H.hXY, rep_aY, H.hix j hj]
      simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
      rw [h]
    · rw [show rep_nX X Y s j = some Y by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rep_sa_Y H.hXY, rep_aY, H.hix j hj]
      simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
      rw [h]
    · rw [show rep_nX X Y s j = none by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rep_sa_N, H.hix j hj, h, rep_B_last hs4 hs12, show s - 1 + 1 = s by omega, H.hxs]
    · rw [show rep_nX X Y s j = none by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rep_sa_N, H.hix j hj, rep_B_even hs4 hs12 h]
    · rw [show rep_nX X Y s j = some X by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rep_sa_X, H.hix j hj, rep_A_odd hs4 hs12 (Or.inr h)]
  by_cases hrY : r = Y
  · rw [hrY, rep_nu_Y H.hXY, H.hix j hj]
    by_cases ha : j = s - 1
    · rw [show rep_nY X Y s j = some X by
        simp (disch := omega) only [rep_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rep_sa_X, H.hix j hj, ha, rep_A_last hs4 hs12, H.h1]
    by_cases hb : j = 1
    · rw [show rep_nY X Y s j = none by
        simp (disch := omega) only [rep_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rep_sa_N, H.hix j hj, hb, rep_B_1 hs4 hs12, H.h3]
    by_cases hc : j = 2
    · rw [show rep_nY X Y s j = none by
        simp (disch := omega) only [rep_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rep_sa_N, H.hix j hj, hc, rep_B_2 hs4 hs12, H.h2]
    rw [show rep_nY X Y s j = some Y by
        simp (disch := omega) only [rep_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rep_sa_Y H.hXY, rep_aY, H.hix j hj]
    simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · rw [rep_nu_r hrX hrY, rep_sa_r hrX hrY]

theorem rep_bmate (H : rep_H S X Y s x idx) (r : ρ) (u : σ) :
    (rep_S S X Y s x idx).mate (rep_nu X Y s idx r u) (S.a r u) =
      rep_nu X Y s idx (S.mate r (S.a r u)) (S.a r u) := by
  have hs4 := H.hs4
  have hs12 := H.hs12
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ u = x j := ⟨idx u, H.hidx u, (H.hxi u).symm⟩
  by_cases hrX : r = X
  · rw [hrX, rep_nu_X, H.hix j hj, H.hf]
    by_cases hl : j = s - 1
    · rw [show rep_nX X Y s j = none by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        show j + 1 = s by omega, H.hxs, rep_sm_N, H.hix 0 (by omega)]
      simp (disch := omega) only [rep_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    have hv : idx (x (j + 1)) = j + 1 := H.hix (j + 1) (by omega)
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ (j % 2 = 0 ∧ 4 ≤ j ∧ j ≤ s - 2) ∨
      (j % 2 = 1 ∧ 3 ≤ j ∧ j ≤ s - 3) by omega) with h | h | h | h | h
    · rw [show rep_nX X Y s j = some X by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte], rep_sm_X, hv]
      simp (disch := omega) only [rep_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [show rep_nX X Y s j = some Y by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte], rep_sm_Y H.hXY, hv]
      simp (disch := omega) only [rep_mY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [show rep_nX X Y s j = some Y by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte], rep_sm_Y H.hXY, hv]
      simp (disch := omega) only [rep_mY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [show rep_nX X Y s j = none by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte], rep_sm_N, hv]
      simp (disch := omega) only [rep_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [show rep_nX X Y s j = some X by
        simp (disch := omega) only [rep_nX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte], rep_sm_X, hv]
      simp (disch := omega) only [rep_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  by_cases hrY : r = Y
  · rw [hrY, rep_nu_Y H.hXY, H.hix j hj]
    by_cases ha : j = s - 1
    · rw [show rep_nY X Y s j = some X by
        simp (disch := omega) only [rep_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        ha, H.h1, rep_sm_X, H.hix 2 (by omega)]
      simp (disch := omega) only [rep_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    by_cases hb : j = 1
    · rw [show rep_nY X Y s j = none by
        simp (disch := omega) only [rep_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        hb, H.h3, rep_sm_N, H.hix 3 (by omega)]
      simp (disch := omega) only [rep_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    by_cases hc : j = 2
    · rw [show rep_nY X Y s j = none by
        simp (disch := omega) only [rep_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        hc, H.h2, rep_sm_N, H.hix 1 (by omega)]
      simp (disch := omega) only [rep_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    rw [show rep_nY X Y s j = some Y by
        simp (disch := omega) only [rep_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte], rep_sm_Y H.hXY]
    have n1 : idx (S.a Y (x j)) ≠ 1 := by
      intro h
      have : S.a Y (x j) = S.a Y (x 2) := by rw [H.h2, ← h, H.hxi]
      have := congrArg idx (H.hinj Y this)
      rw [H.hix j hj, H.hix 2 (by omega)] at this
      exact hc this
    have n2 : idx (S.a Y (x j)) ≠ 2 := by
      intro h
      have : S.a Y (x j) = S.a Y (x (s - 1)) := by rw [H.h1, ← h, H.hxi]
      have := congrArg idx (H.hinj Y this)
      rw [H.hix j hj, H.hix (s - 1) (by omega)] at this
      exact ha this
    have n3 : idx (S.a Y (x j)) ≠ 3 := by
      intro h
      have : S.a Y (x j) = S.a Y (x 1) := by rw [H.h3, ← h, H.hxi]
      have := congrArg idx (H.hinj Y this)
      rw [H.hix j hj, H.hix 1 (by omega)] at this
      exact hb this
    simp (disch := omega) only [rep_mY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · rw [rep_nu_r hrX hrY, rep_sm_r hrX hrY]

def rep_Pp {ρ σ : Type} (S' : Sys (Option ρ) σ) (r' : Option ρ) (u : σ) : Prop :=
  S'.a (S'.mate r' (S'.a r' u)) (S'.a r' u) = u ∧ S'.mate (S'.mate r' (S'.a r' u)) u = r'

theorem rep_P_old (H : rep_H S X Y s x idx) (r : ρ) (u : σ) :
    rep_Pp (rep_S S X Y s x idx) (rep_nu X Y s idx r u) u := by
  unfold rep_Pp
  rw [rep_surv H r u, rep_bmate H r u]
  obtain ⟨q1, q2⟩ := H.hsplit.quad r (S.a r u)
  have htv : S.a (S.mate r (S.a r u)) (S.a r u) = u := H.hinj r q2
  constructor
  · rw [rep_surv H, htv]
  · have := rep_bmate H (S.mate r (S.a r u)) (S.a r u)
    rw [q1, htv] at this
    exact this

theorem rep_P (H : rep_H S X Y s x idx) (r' : Option ρ) (u : σ) :
    rep_Pp (rep_S S X Y s x idx) r' u := by
  have hs4 := H.hs4
  have hs12 := H.hs12
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ u = x j := ⟨idx u, H.hidx u, (H.hxi u).symm⟩
  have old : ∀ r o, rep_nu X Y s idx r (x j) = o → rep_Pp (rep_S S X Y s x idx) o (x j) := by
    intro r o h; rw [← h]; exact rep_P_old H r (x j)
  have hA1 : rep_A s 1 = s - 1 := by
    simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_A]
  rcases r' with _ | r
  · rcases (show j = s - 1 ∨ (j % 2 = 0 ∧ 4 ≤ j ∧ j ≤ s - 2) ∨ j = 1 ∨ j = 2 ∨
      (j = 0 ∨ j = 3 ∨ (j % 2 = 1 ∧ 5 ≤ j ∧ j ≤ s - 3)) by omega) with h | h | h | h | h
    · exact old X _ (by rw [rep_nu_X, H.hix j hj]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nX])
    · exact old X _ (by rw [rep_nu_X, H.hix j hj]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nX])
    · exact old Y _ (by rw [rep_nu_Y H.hXY, H.hix j hj]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_nY])
    · exact old Y _ (by rw [rep_nu_Y H.hXY, H.hix j hj]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_nY])
    · obtain ⟨hAB, hcls⟩ := rep_AB hs4 hs12 h
      have hB : rep_B s j < s := rep_B_lt hs4 hs12 hj
      unfold rep_Pp
      rw [rep_sa_N, H.hix j hj, rep_sm_N, H.hix _ hB]
      rw [show rep_mW X (rep_B s j) (rep_nu X Y s idx (S.mate X (x (rep_B s j))) (x (rep_B s j)))
          (rep_nu X Y s idx (S.mate Y (x (rep_B s j))) (x (rep_B s j))) = some X by
        simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_mW]]
      rw [rep_sa_X, H.hix _ hB, hAB, rep_sm_X, H.hix j hj]
      exact ⟨rfl, by simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_mX]⟩
  · by_cases hrX : r = X
    · rw [hrX]
      rcases (show j = s - 1 ∨ (j = 0 ∨ (j % 2 = 1 ∧ 3 ≤ j ∧ j ≤ s - 3)) ∨ j = 1 ∨
        (j % 2 = 0 ∧ 2 ≤ j ∧ j ≤ s - 2) by omega) with h | h | h | h
      · exact old Y _ (by rw [rep_nu_Y H.hXY, H.hix j hj]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_nY])
      · exact old X _ (by rw [rep_nu_X, H.hix j hj]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nX])
      · unfold rep_Pp
        rw [rep_sa_X, H.hix j hj, h, hA1, rep_sm_X, H.hix _ (by omega)]
        rw [show rep_mX Y s (s - 1) (rep_nu X Y s idx (S.mate X (x (s - 1))) (x (s - 1)))
          (rep_nu X Y s idx (S.mate Y (x (s - 1))) (x (s - 1))) = some Y by
          simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_mX]]
        rw [rep_sa_Y H.hXY, rep_aY, H.hix _ (by omega), rep_ite_t rfl, rep_sm_Y H.hXY,
          H.hix _ (by omega)]
        exact ⟨rfl, by simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_mY]⟩
      · obtain ⟨hBA, hcls⟩ := rep_BA hs4 hs12 h.1 h.2.1 h.2.2
        have hA : rep_A s j < s := rep_A_lt hs4 hs12 hj
        unfold rep_Pp
        rw [rep_sa_X, H.hix j hj, rep_sm_X, H.hix _ hA]
        rw [show rep_mX Y s (rep_A s j) (rep_nu X Y s idx (S.mate X (x (rep_A s j))) (x (rep_A s j)))
          (rep_nu X Y s idx (S.mate Y (x (rep_A s j))) (x (rep_A s j))) = none by
          simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_mX]]
        rw [rep_sa_N, H.hix _ hA, hBA, rep_sm_N, H.hix j hj]
        exact ⟨rfl, by simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_mW]⟩
    by_cases hrY : r = Y
    · rw [hrY]
      by_cases h12 : j = 1 ∨ j = 2
      · exact old X _ (by rw [rep_nu_X, H.hix j hj]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nX])
      by_cases hl : j = s - 1
      · unfold rep_Pp
        rw [rep_sa_Y H.hXY, rep_aY, H.hix j hj, rep_ite_t hl, rep_sm_Y H.hXY, H.hix 1 (by omega)]
        rw [show rep_mY X 1 (rep_nu X Y s idx (S.mate X (x 1)) (x 1))
          (rep_nu X Y s idx (S.mate Y (x 1)) (x 1)) = some X by simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_mY]]
        rw [rep_sa_X, H.hix 1 (by omega), hA1, rep_sm_X, H.hix j hj, hl]
        exact ⟨rfl, by simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_mX]⟩
      · exact old Y _ (by rw [rep_nu_Y H.hXY, H.hix j hj]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rep_nY])
    · exact old r _ (rep_nu_r hrX hrY _)

theorem rep_quad (H : rep_H S X Y s x idx)
    (hsurj : ∀ r', Surjective ((rep_S S X Y s x idx).a r')) (r' : Option ρ) (v : σ) :
    (rep_S S X Y s x idx).mate ((rep_S S X Y s x idx).mate r' v)
        ((rep_S S X Y s x idx).a ((rep_S S X Y s x idx).mate r' v) v) = r' ∧
      (rep_S S X Y s x idx).a r' ((rep_S S X Y s x idx).a ((rep_S S X Y s x idx).mate r' v) v)
        = v := by
  obtain ⟨u, rfl⟩ := hsurj r' v
  obtain ⟨p1, p2⟩ := rep_P H r' u
  rw [p1]
  exact ⟨p2, rfl⟩

end main

section main2
variable {ρ σ : Type} [DecidableEq ρ]
variable {S : Sys ρ σ} {X Y : ρ} {s : ℕ} {x : ℕ → σ} {idx : σ → ℕ}

theorem rep_tuple (H : rep_H S X Y s x idx) (v : σ) (gX gY : ρ)
    (hg : (idx v = 3 ∧ gX = S.mate Y v ∧ gY = S.mate X v) ∨
      (idx v ≠ 3 ∧ gX = S.mate X v ∧ gY = S.mate Y v)) :
    let F := fun o => (rep_S S X Y s x idx).mate o v
    let e := fun t => rep_nu X Y s idx t v
    let φ := fun t => S.mate t v
    (∀ r, r ≠ X → r ≠ Y → ∃ i, F^[i] (e r) = e (φ r)) ∧ (∃ i, F^[i] (e X) = e gX) ∧
    (∃ i, F^[i] (e Y) = e gY) ∧ (∀ o, ∃ r i, F^[i] (e r) = o) ∧
    (∀ o, ∃ r i, F^[i] o = e r) := by
  intro F e φ
  have hs4 := H.hs4
  have hs12 := H.hs12
  have hother : ∀ r, r ≠ X → r ≠ Y → e r = some r ∧ F (some r) = e (φ r) :=
    fun r h1 h2 => ⟨rep_nu_r h1 h2 v, rep_sm_r h1 h2 v⟩
  have hother' : ∀ r, r ≠ Y → r ≠ X → e r = some r ∧ F (some r) = e (φ r) :=
    fun r h1 h2 => hother r h2 h1
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ v = x j := ⟨idx v, H.hidx v, (H.hxi v).symm⟩
  have hjj : idx (x j) = j := H.hix j hj
  have fX : F (some X) = rep_mX Y s j (e (φ X)) (e (φ Y)) := by
    show (rep_S S X Y s x idx).mate (some X) (x j) = _; rw [rep_sm_X, hjj]
  have fY : F (some Y) = rep_mY X j (e (φ X)) (e (φ Y)) := by
    show (rep_S S X Y s x idx).mate (some Y) (x j) = _; rw [rep_sm_Y H.hXY, hjj]
  have fN : F none = rep_mW X j (e (φ X)) (e (φ Y)) := by
    show (rep_S S X Y s x idx).mate none (x j) = _; rw [rep_sm_N, hjj]
  have eX : e X = rep_nX X Y s j := by
    show rep_nu X Y s idx X (x j) = _; rw [rep_nu_X, hjj]
  have eY : e Y = rep_nY X Y s j := by
    show rep_nu X Y s idx Y (x j) = _; rw [rep_nu_Y H.hXY, hjj]
  rw [hjj] at hg
  have swap5 : ∀ {P1 P2 P3 P4 P5 : Prop}, (P1' : Prop) → (P1' → P1) →
      P1' ∧ P3 ∧ P2 ∧ P4 ∧ P5 → P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 :=
    fun _ h ⟨a, b, c, d, f⟩ => ⟨h a, c, b, d, f⟩
  have flip : (∀ r, r ≠ Y → r ≠ X → ∃ i, F^[i] (e r) = e (φ r)) →
      (∀ r, r ≠ X → r ≠ Y → ∃ i, F^[i] (e r) = e (φ r)) := fun h r h1 h2 => h r h2 h1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = s - 1 ∨ (j % 2 = 0 ∧ 4 ≤ j ∧ j ≤ s - 2) ∨
    (j % 2 = 1 ∧ 5 ≤ j ∧ j ≤ s - 3) by omega) with h | h | h | h | h | h | h
  · obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact rep_shape X Y F e φ _ _ hother (some X) none (some Y)
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nX])
      (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mX]; try rfl) (by rw [fN]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mW]; try rfl)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nY]) (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mY]; try rfl)
      (by rintro o (rfl | rfl | rfl) <;> simp)
  · obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact rep_shape X Y F e φ _ _ hother (some Y) (some X) none
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nX])
      (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mY]; try rfl) (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mX]; try rfl)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nY]) (by rw [fN]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mW]; try rfl)
      (by rintro o (rfl | rfl | rfl) <;> simp)
  · obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact swap5 _ flip (rep_shape Y X F e φ _ _ hother' none (some X) (some Y)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nY])
      (by rw [fN]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mW]; try rfl) (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mX]; try rfl)
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nX]) (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mY]; try rfl)
      (by rintro o (rfl | rfl | rfl) <;> simp))
  · obtain ⟨-, rfl, rfl⟩ := hg.resolve_right (by omega)
    exact rep_shape X Y F e φ _ _ hother (some X) none (some Y)
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nX])
      (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mX]; try rfl) (by rw [fN]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mW]; try rfl)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nY]) (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mY]; try rfl)
      (by rintro o (rfl | rfl | rfl) <;> simp)
  · obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact swap5 _ flip (rep_shape Y X F e φ _ _ hother' (some X) (some Y) none
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nY])
      (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mX]; try rfl) (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mY]; try rfl)
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nX]) (by rw [fN]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mW]; try rfl)
      (by rintro o (rfl | rfl | rfl) <;> simp))
  · obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact rep_shape X Y F e φ _ _ hother none (some X) (some Y)
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nX])
      (by rw [fN]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mW]; try rfl) (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mX]; try rfl)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nY]) (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mY]; try rfl)
      (by rintro o (rfl | rfl | rfl) <;> simp)
  · obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact rep_shape X Y F e φ _ _ hother (some X) none (some Y)
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nX])
      (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mX]; try rfl) (by rw [fN]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mW]; try rfl)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_nY]) (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rep_mY]; try rfl)
      (by rintro o (rfl | rfl | rfl) <;> simp)

end main2

section main3
variable {ρ σ : Type} [DecidableEq ρ]
variable {S : Sys ρ σ} {X Y : ρ} {s : ℕ} {x : ℕ → σ} {idx : σ → ℕ}

theorem rep_iterA (H : rep_H S X Y s x idx) : ∀ n i, i < s →
    ((rep_S S X Y s x idx).a (some X))^[n] (x i) = x ((rep_A s)^[n] i) := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    rw [iterate_succ_apply, iterate_succ_apply, rep_sa_X, H.hix i hi]
    exact ih _ (rep_A_lt H.hs4 H.hs12 hi)

theorem rep_iterB (H : rep_H S X Y s x idx) : ∀ n i, i < s →
    ((rep_S S X Y s x idx).a none)^[n] (x i) = x ((rep_B s)^[n] i) := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    rw [iterate_succ_apply, iterate_succ_apply, rep_sa_N, H.hix i hi]
    exact ih _ (rep_B_lt H.hs4 H.hs12 hi)

theorem rep_xne (H : rep_H S X Y s x idx) {a b : ℕ} (ha : a < s) (hb : b < s) (hab : a ≠ b) :
    x a ≠ x b := by
  intro h
  have := congrArg idx h
  rw [H.hix a ha, H.hix b hb] at this
  exact hab this

theorem rep_acyc (H : rep_H S X Y s x idx) (r' : Option ρ) (u v : σ) :
    ∃ i, ((rep_S S X Y s x idx).a r')^[i] u = v := by
  classical
  have hs4 := H.hs4
  have hs12 := H.hs12
  rcases r' with _ | r
  · obtain ⟨n, hn⟩ := rep_B_cyc hs4 hs12 (idx u) (idx v) (H.hidx u) (H.hidx v)
    refine ⟨n, ?_⟩
    rw [← H.hxi u, rep_iterB H n _ (H.hidx u), hn, H.hxi]
  by_cases hrX : r = X
  · rw [hrX]
    obtain ⟨n, hn⟩ := rep_A_cyc hs4 hs12 (idx u) (idx v) (H.hidx u) (H.hidx v)
    refine ⟨n, ?_⟩
    rw [← H.hxi u, rep_iterA H n _ (H.hidx u), hn, H.hxi]
  by_cases hrY : r = Y
  · rw [hrY]
    set τ := Equiv.swap (x 1) (x 2) with hτ
    have hconj : ∀ w, (rep_S S X Y s x idx).a (some Y) w = τ (S.a Y (τ w)) := by
      intro w
      obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ w = x j := ⟨idx w, H.hidx w, (H.hxi w).symm⟩
      rw [rep_sa_Y H.hXY, rep_aY, H.hix j hj]
      by_cases ha : j = s - 1
      · rw [rep_ite_t ha, hτ, Equiv.swap_apply_of_ne_of_ne (rep_xne H hj (by omega) (by omega))
          (rep_xne H hj (by omega) (by omega)), ha, H.h1, Equiv.swap_apply_right]
      rw [rep_ite_f ha]
      by_cases hb : j = 1
      · rw [rep_ite_t hb, hb, hτ, Equiv.swap_apply_left, H.h2, Equiv.swap_apply_left]
      rw [rep_ite_f hb]
      by_cases hc : j = 2
      · rw [rep_ite_t hc, hc, hτ, Equiv.swap_apply_right, H.h3,
          Equiv.swap_apply_of_ne_of_ne (rep_xne H (by omega) (by omega) (by omega))
          (rep_xne H (by omega) (by omega) (by omega))]
      rw [rep_ite_f hc, hτ, Equiv.swap_apply_of_ne_of_ne (rep_xne H hj (by omega) hb)
          (rep_xne H hj (by omega) hc)]
      have n1 : S.a Y (x j) ≠ x 1 := by
        rw [← H.h2]; intro h; exact rep_xne H hj (by omega) hc (H.hinj Y h)
      have n2 : S.a Y (x j) ≠ x 2 := by
        rw [← H.h1]; intro h; exact rep_xne H hj (by omega) ha (H.hinj Y h)
      rw [Equiv.swap_apply_of_ne_of_ne n1 n2]
    have hit : ∀ n w, ((rep_S S X Y s x idx).a (some Y))^[n] w = τ ((S.a Y)^[n] (τ w)) := by
      intro n
      induction n with
      | zero => intro w; show w = τ (τ w); rw [hτ, Equiv.swap_apply_self]
      | succ n ih =>
        intro w
        rw [iterate_succ_apply, iterate_succ_apply, hconj, ih, Equiv.swap_apply_self]
    obtain ⟨n, hn⟩ := H.hsplit.acyc Y (τ u) (τ v)
    exact ⟨n, by rw [hit, hn, Equiv.swap_apply_self]⟩
  · rw [show (rep_S S X Y s x idx).a (some r) = S.a r from funext (rep_sa_r hrX hrY)]
    exact H.hsplit.acyc r u v

theorem rep_msurj (H : rep_H S X Y s x idx) (v : σ) (t : ρ) : ∃ r, S.mate r v = t := by
  obtain ⟨q1, q2⟩ := H.hsplit.quad t (S.a t v)
  have hw := H.hinj t q2
  rw [hw] at q1
  exact ⟨_, q1⟩

theorem rep_mcyc (H : rep_H S X Y s x idx) (v : σ) (o o' : Option ρ) :
    ∃ i, (fun o => (rep_S S X Y s x idx).mate o v)^[i] o = o' := by
  by_cases h3 : idx v = 3
  · obtain ⟨t1, t2, t3, t4, t5⟩ := rep_tuple H v (S.mate Y v) (S.mate X v) (Or.inl ⟨h3, rfl, rfl⟩)
    have hv : v = x 3 := by rw [← H.hxi v, h3]
    subst hv
    refine rep_glue _ _ ?_ t4 t5 o o'
    have hcov := H.hsplit.mcyc₀
    have hsep := H.hsplit.sep
    obtain ⟨pX, pY⟩ := rep_periodic (fun r => S.mate r (x 3)) X Y (rep_msurj H (x 3)) hcov hsep
    refine rep_split_trans (fun a b => ∃ i, (fun o => (rep_S S X Y s x idx).mate o (x 3))^[i]
      (rep_nu X Y s idx a (x 3)) = rep_nu X Y s idx b (x 3)) (fun a => ⟨0, rfl⟩) ?_
      (fun r => S.mate r (x 3)) X Y t1 t2 t3 hcov hsep pX pY
    rintro a b c ⟨i, hi⟩ ⟨k, hk⟩
    exact ⟨k + i, by rw [iterate_add_apply, hi, hk]⟩
  · obtain ⟨t1, t2, t3, t4, t5⟩ := rep_tuple H v (S.mate X v) (S.mate Y v) (Or.inr ⟨h3, rfl, rfl⟩)
    have hv : v ≠ x 3 := by
      intro h; apply h3; rw [h, H.hix 3 (by have := H.hs12; omega)]
    refine rep_glue _ _ ?_ t4 t5 o o'
    refine rep_R_of_trans _ _ (fun r => S.mate r v) ?_ (H.hsplit.mcyc v hv)
    intro r
    by_cases hrX : r = X
    · rw [hrX]; exact t2
    by_cases hrY : r = Y
    · rw [hrY]; exact t3
    exact t1 r hrX hrY

theorem rep_good (H : rep_H S X Y s x idx) : (rep_S S X Y s x idx).Good where
  acyc := rep_acyc H
  mcyc v := rep_mcyc H v
  quad := rep_quad H (fun r' => diag_surj _ (rep_acyc H r'))

end main3

private theorem rep_period {σ : Type} [Fintype σ] (f : σ → σ) (e₀ : σ)
    (h : ∀ u v : σ, ∃ i, f^[i] u = v) :
    minimalPeriod f e₀ = Fintype.card σ := by
  obtain ⟨j, hj⟩ := h (f e₀) e₀
  have hper : IsPeriodicPt f (j + 1) e₀ := by
    show f^[j+1] e₀ = e₀
    rw [iterate_succ_apply]; exact hj
  have hpos := hper.minimalPeriod_pos (Nat.succ_pos j)
  set p := minimalPeriod f e₀ with hp
  let φ : Fin p → σ := fun i => f^[i.val] e₀
  have hinj : Injective φ := by
    intro a b hab
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod (f := f) (x := e₀) a.isLt b.isLt hab)
  have hsurj : Surjective φ := by
    intro u
    obtain ⟨i, hi⟩ := h e₀ u
    refine ⟨⟨i % p, Nat.mod_lt _ hpos⟩, ?_⟩
    simp only [φ, hp]
    rw [iterate_mod_minimalPeriod_eq]; exact hi
  have := Fintype.card_of_bijective ⟨hinj, hsurj⟩
  simpa using this

theorem rep_main {ρ σ : Type} [Fintype σ] (S : Sys ρ σ) (X Y : ρ) (x₀ : σ)
    (hS : S.Split ((S.a X)^[3] x₀) X Y)
    (hs : Fintype.card σ % 4 = 0) (hs12 : 12 ≤ Fintype.card σ)
    (h1 : S.a Y ((S.a X)^[Fintype.card σ - 1] x₀) = (S.a X)^[2] x₀)
    (h2 : S.a Y ((S.a X)^[2] x₀) = S.a X x₀)
    (h3 : S.a Y (S.a X x₀) = (S.a X)^[3] x₀) :
    ∃ S' : Sys (Option ρ) σ, S'.Good ∧
      (∀ (r : ρ) (u : σ), ∃ r' : Option ρ, S'.a r' u = S.a r u) := by
  classical
  set s := Fintype.card σ with hsdef
  let x : ℕ → σ := fun i => (S.a X)^[i] x₀
  have hper : minimalPeriod (S.a X) x₀ = s := rep_period _ x₀ (hS.acyc X)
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
  have H : rep_H S X Y s x idx :=
    { hXY := hS.sep 0
      hs4 := hs
      hs12 := hs12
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
  exact ⟨rep_S S X Y s x idx, rep_good H, fun r u => ⟨_, rep_surv H r u⟩⟩

/-- The repair of section 4: a split system with the pattern `x (s-1), x 2, x 1, x 3` in the
row `Y` becomes a good system with one more row, and every old step survives. -/
theorem Sys.repair {ρ σ : Type} [Fintype σ] (S : Sys ρ σ) (X Y : ρ) (x₀ : σ)
    (hS : S.Split ((S.a X)^[3] x₀) X Y)
    (hs : Fintype.card σ % 4 = 0) (hs12 : 12 ≤ Fintype.card σ)
    (h1 : S.a Y ((S.a X)^[Fintype.card σ - 1] x₀) = (S.a X)^[2] x₀)
    (h2 : S.a Y ((S.a X)^[2] x₀) = S.a X x₀)
    (h3 : S.a Y (S.a X x₀) = (S.a X)^[3] x₀) :
    ∃ S' : Sys (Option ρ) σ, S'.Good ∧
      (∀ (r : ρ) (u : σ), ∃ r' : Option ρ, S'.a r' u = S.a r u) := by
  exact rep_main S X Y x₀ hS hs hs12 h1 h2 h3

end WhiteGenus
