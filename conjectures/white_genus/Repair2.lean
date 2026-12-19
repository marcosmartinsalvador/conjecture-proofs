import conjectures.white_genus.Repair

/-!
# Repairing a split system while adding two rows

PROOF.md, section 8 ("Repair while adding rows", the table for `l = m + 2`), in uniform index
form. Input: a row system `S` on the rows `ρ` and `s = card σ` symbols, `s` odd, `s ≥ 7`, two
rows `X`, `Y` and a symbol `x₀`. Write `f = S.a X` and `x i = f^[i] x₀` (`0 ≤ i < s`; `f` is
one cycle through all symbols, so every symbol is `x i` for exactly one `i < s`), and
`t = s - 1` (even, `t ≥ 6`). Suppose

* `S` is split at `x 1`, with `X` and `Y` in the two different cycles around `x 1`;
* the row `Y` contains `x 1, x 4, x 3, x 0` consecutively
  (`S.a Y (x 1) = x 4`, `S.a Y (x 4) = x 3`, `S.a Y (x 3) = x 0`).

Output: a **good** system `S'` on the rows `Option (Option ρ)` in which every old step
survives. The rows `some (some X)`, `some (some Y)` are the rewritten rows `X'`, `Y'`,
`some none` is the new row `W` and `none` is the new row `Z`. (Tested by machine on 144 split
systems, `m ≤ 48`: the result is good; the formulas for the new links below were compared with
the links computed from the pairing rule on 100 of them.)

## The new rows (successor of `x i`, by the index `i`)

* `S'.a (some (some r)) = S.a r` for `r ≠ X, Y`.
* `Y'`: as `Y`, except `x 1 ↦ x 3`, `x 3 ↦ x 4`, `x 4 ↦ x 0`
  (the segment `x 1, x 4, x 3, x 0` becomes `x 1, x 3, x 4, x 0`).
* `X'`: `0 ↦ 4`, `4 ↦ 3`, `3 ↦ 1`, `1 ↦ 2`, `2 ↦ t`, `5 ↦ 0`, and `i ↦ i - 1` for `6 ≤ i ≤ t`.
  Cyclic order of `X'`: `0, 4, 3, 1, 2, t, t-1, …, 6, 5`.
* `W`: `0 ↦ 5`, `i ↦ i + 1` for `5 ≤ i < t`, `t ↦ 2`, `2 ↦ 1`, `1 ↦ 4`, `4 ↦ 3`, `3 ↦ 0`.
  Cyclic order of `W`: `0, 5, 6, …, t, 2, 1, 4, 3`.
* `Z`: `i ↦ i + 1` for `i < t` and `t ↦ 0` (the old row `X`).

## Where the old steps go

`ν r u` is the new row that holds the old step of the row `r` out of the symbol `u`:
* `ν r u = some (some r)` for `r ≠ X, Y`;
* `ν X (x i)` (the step `x i → x (i+1)`): `Z` for `i = 0, 2`; `X'` for `i = 1`; `Y'` for
  `i = 3`; for `i ≥ 4`: `Z` if `i` is even, `W` if `i` is odd;
* `ν Y u`: `W` for `u = x 1, x 3, x 4`; `Y'` otherwise.
In each case `S'.a (ν r u) u = S.a r u` (this is the survival of the old steps).

The steps of the new rows that are not old steps come in reverse pairs:
`X': 0 → 4` with `Y': 4 → 0`; `W: 0 → 5` with `X': 5 → 0`; `Z: 1 → 2` with `W: 2 → 1`
(the step `1 → 2` of `X'` is the old one); `Y': 1 → 3` with `X': 3 → 1`; `X': 2 → t` with
`W: t → 2`; `Z: 3 → 4` with `X': 4 → 3`; and for `5 ≤ i < t`: `X': i + 1 → i` with the step
`i → i + 1` of `Z` if `i` is odd, of `W` if `i` is even.

## The new links (`S'.mate`), with `v = x j`

Every old step keeps its old partner (moved by `ν`), and the new steps are paired with their
reverses. Write `N t = ν t v` for the row that `ν` gives to the step of the old row `t` out
of `v`, and `φ r = S.mate r v`. In formulas:

* `r ≠ X, Y`: `S'.mate (some (some r)) v = N (φ r)`.
* `Z`: `N (φ X)` if `j = 0` or `j` is odd; `W` if `j = 2`; `X'` if `j` is even and `j ≥ 4`.
* `X'`: `W` if `j = 0`; `Y'` if `j = 1`; `N (φ X)` if `j = 2`; `Z` if `j = 3`; `Y'` if
  `j = 4`; `W` if `j = t`; for `5 ≤ j ≤ t - 1`: `Z` if `j` is odd, `W` if `j` is even.
* `W`: `N (φ Y)` if `j = 0, 3, 4`; `Z` if `j = 1`; `X'` if `j = 2` or `j = 5`; for `j ≥ 6`:
  `N (φ X)` if `j` is even, `X'` if `j` is odd.
* `Y'`: `X'` if `j = 0` or `j = 3`; `N (φ X)` if `j = 4`; `N (φ Y)` otherwise.

Consequently, around `v = x j` the new cycle is the old one with the old rows `X` and `Y`
replaced by short sequences:

| `j` | `X` is replaced by | then goes to | `Y` is replaced by | then goes to |
|---|---|---|---|---|
| `0` | `Z` | `N (φ X)` | `Y', X', W` | `N (φ Y)` |
| `1` | `X', Y'` | `N (φ Y)` | `W, Z` | `N (φ X)` |
| `2` | `Z, W, X'` | `N (φ X)` | `Y'` | `N (φ Y)` |
| `3` | `Y', X', Z` | `N (φ X)` | `W` | `N (φ Y)` |
| `4` | `Z, X', Y'` | `N (φ X)` | `W` | `N (φ Y)` |
| odd, `5 ≤ j ≤ t - 1` | `W, X', Z` | `N (φ X)` | `Y'` | `N (φ Y)` |
| even, `6 ≤ j ≤ t` | `Z, X', W` | `N (φ X)` | `Y'` | `N (φ Y)` |

and a row `r ≠ X, Y` goes to `N (φ r)`, i.e. to `φ r` or, when `φ r` is `X` or `Y`, to the
first row of the sequence that replaces it. At every `j ≠ 1` this is the old single cycle
with two substitutions. At `j = 1` the two exits are interchanged: the old link there has
two cycles, one through `X` and one through `Y`, and the interchange joins them into one.

## Why the quadrangle rule holds

As in `Repair.lean`: if the step arriving at `v` in the row `r'` is the old step of `r` out
of `u` (so `r' = ν r u`, `v = S.a r u`), its old partner is the step of `t = S.mate r v` out
of `v`; it now sits in `ν t v`, and the formulas give `S'.mate (ν r u) v = ν t v` and, applied
to the partner, `S'.mate (ν t v) u = ν r u`. If the arriving step is new, the formulas give
the row of its reverse.
-/

namespace WhiteGenus

open Function

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

def rp2_A (s i : ℕ) : ℕ :=
  if i = 0 then 4 else if i = 4 then 3 else if i = 3 then 1 else if i = 1 then 2
  else if i = 2 then s - 1 else if i = 5 then 0 else i - 1

def rp2_B (s i : ℕ) : ℕ :=
  if i = 0 then 5 else if i = s - 1 then 2 else if i = 2 then 1 else if i = 1 then 4
  else if i = 4 then 3 else if i = 3 then 0 else i + 1

section arith
variable {s : ℕ}

theorem rp2_A_lt (hs7 : 7 ≤ s) {i : ℕ} (hi : i < s) : rp2_A s i < s := by
  unfold rp2_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_B_lt (hs7 : 7 ≤ s) {i : ℕ} (hi : i < s) : rp2_B s i < s := by
  unfold rp2_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_A0 : rp2_A s 0 = 4 := by unfold rp2_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_A4 : rp2_A s 4 = 3 := by unfold rp2_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_A3 : rp2_A s 3 = 1 := by unfold rp2_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_A1 : rp2_A s 1 = 2 := by unfold rp2_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_A2 : rp2_A s 2 = s - 1 := by unfold rp2_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_A5 : rp2_A s 5 = 0 := by unfold rp2_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_Adn {i : ℕ} (h : 6 ≤ i) : rp2_A s i = i - 1 := by unfold rp2_A; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_B0 : rp2_B s 0 = 5 := by unfold rp2_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_Bt (hs7 : 7 ≤ s) : rp2_B s (s - 1) = 2 := by unfold rp2_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_B2 (hs7 : 7 ≤ s) : rp2_B s 2 = 1 := by unfold rp2_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_B1 (hs7 : 7 ≤ s) : rp2_B s 1 = 4 := by unfold rp2_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_B4 (hs7 : 7 ≤ s) : rp2_B s 4 = 3 := by unfold rp2_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_B3 (hs7 : 7 ≤ s) : rp2_B s 3 = 0 := by unfold rp2_B; split_ifs <;> first | omega | contradiction | simp_all
theorem rp2_Bup {i : ℕ} (h1 : 5 ≤ i) (h2 : i < s - 1) : rp2_B s i = i + 1 := by
  unfold rp2_B; split_ifs <;> first | omega | contradiction | simp_all

attribute [irreducible] rp2_A rp2_B

theorem rp2_A_cyc (hs7 : 7 ≤ s) : ∀ i k, i < s → k < s → ∃ n, (rp2_A s)^[n] i = k := by
  have st : ∀ a b, rp2_A s a = b → rep_R (rp2_A s) a b := fun a b h => rep_R_step h
  have down := rep_R_chain (rp2_A s) (fun t => s - 1 - t) (s - 6) (by
    intro t ht
    exact st _ _ (by
      show rp2_A s (s - 1 - t) = s - 1 - (t + 1)
      rw [rp2_Adn (by omega)]; omega))
  have ht5 : rep_R (rp2_A s) (s - 1) 5 := by
    have : rep_R (rp2_A s) (s - 1 - 0) (s - 1 - (s - 6)) := down (s - 6) le_rfl
    rwa [show s - 1 - 0 = s - 1 by omega, show s - 1 - (s - 6) = 5 by omega] at this
  have r04 := st 0 4 rp2_A0
  have r43 := st 4 3 rp2_A4
  have r31 := st 3 1 rp2_A3
  have r12 := st 1 2 rp2_A1
  have r2t := st 2 (s - 1) rp2_A2
  have r50 := st 5 0 rp2_A5
  have r01 : rep_R (rp2_A s) 0 1 := rep_R_trans r04 (rep_R_trans r43 r31)
  have r10 : rep_R (rp2_A s) 1 0 := rep_R_trans r12 (rep_R_trans r2t (rep_R_trans ht5 r50))
  have r0t : rep_R (rp2_A s) 0 (s - 1) := rep_R_trans r01 (rep_R_trans r12 r2t)
  apply rep_cyc_of _ s r01 r10
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with h | h | h | h | h | h
  · subst h; exact rep_R_refl _ _
  · subst h; exact r01
  · subst h; exact rep_R_trans r01 r12
  · subst h; exact rep_R_trans r04 r43
  · subst h; exact r04
  · have : rep_R (rp2_A s) (s - 1 - 0) (s - 1 - (s - 1 - k)) := down (s - 1 - k) (by omega)
    rw [show s - 1 - 0 = s - 1 by omega, show s - 1 - (s - 1 - k) = k by omega] at this
    exact rep_R_trans r0t this

theorem rp2_B_cyc (hs7 : 7 ≤ s) : ∀ i k, i < s → k < s → ∃ n, (rp2_B s)^[n] i = k := by
  have st : ∀ a b, rp2_B s a = b → rep_R (rp2_B s) a b := fun a b h => rep_R_step h
  have up := rep_R_chain (rp2_B s) (fun t => 5 + t) (s - 6) (by
    intro t ht
    exact st _ _ (by
      show rp2_B s (5 + t) = 5 + (t + 1)
      rw [rp2_Bup (by omega) (by omega)]; omega))
  have h5t : rep_R (rp2_B s) 5 (s - 1) := by
    have : rep_R (rp2_B s) (5 + 0) (5 + (s - 6)) := up (s - 6) le_rfl
    rwa [show 5 + (s - 6) = s - 1 by omega] at this
  have r05 := st 0 5 rp2_B0
  have rt2 := st (s - 1) 2 (rp2_Bt hs7)
  have r21 := st 2 1 (rp2_B2 hs7)
  have r14 := st 1 4 (rp2_B1 hs7)
  have r43 := st 4 3 (rp2_B4 hs7)
  have r30 := st 3 0 (rp2_B3 hs7)
  have r02 : rep_R (rp2_B s) 0 2 := rep_R_trans r05 (rep_R_trans h5t rt2)
  have r01 : rep_R (rp2_B s) 0 1 := rep_R_trans r02 r21
  have r10 : rep_R (rp2_B s) 1 0 := rep_R_trans r14 (rep_R_trans r43 r30)
  apply rep_cyc_of _ s r01 r10
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with h | h | h | h | h | h
  · subst h; exact rep_R_refl _ _
  · subst h; exact r01
  · subst h; exact r02
  · subst h; exact rep_R_trans r01 (rep_R_trans r14 r43)
  · subst h; exact rep_R_trans r01 r14
  · have : rep_R (rp2_B s) (5 + 0) (5 + (k - 5)) := up (k - 5) (by omega)
    rw [show 5 + (k - 5) = k by omega] at this
    exact rep_R_trans r05 this

end arith

/-! ## Generic shapes of the cycle around a symbol -/

theorem rp2_shape31 {ρ : Type} (X Y : ρ) (F : Option (Option ρ) → Option (Option ρ))
    (e : ρ → Option (Option ρ)) (φ : ρ → ρ) (gX gY : ρ)
    (hother : ∀ r, r ≠ X → r ≠ Y → e r = some (some r) ∧ F (some (some r)) = e (φ r))
    (a1 a2 a3 c1 : Option (Option ρ)) (ha : e X = a1) (h1 : F a1 = a2) (h2 : F a2 = a3)
    (h3 : F a3 = e gX) (hc : e Y = c1) (hc1 : F c1 = e gY)
    (hcov : ∀ o, (o = some (some X) ∨ o = some (some Y) ∨ o = some none ∨ o = none) →
      o = a1 ∨ o = a2 ∨ o = a3 ∨ o = c1) :
    (∀ r, r ≠ X → r ≠ Y → ∃ i, F^[i] (e r) = e (φ r)) ∧ (∃ i, F^[i] (e X) = e gX) ∧
    (∃ i, F^[i] (e Y) = e gY) ∧ (∀ o, ∃ r i, F^[i] (e r) = o) ∧
    (∀ o, ∃ r i, F^[i] o = e r) := by
  refine ⟨fun r h1 h2 => ⟨1, by rw [(hother r h1 h2).1]; exact (hother r h1 h2).2⟩,
    ⟨3, by show F (F (F (e X))) = _; rw [ha, h1, h2, h3]⟩,
    ⟨1, by show F (e Y) = _; rw [hc, hc1]⟩, ?_, ?_⟩
  · intro o
    have key : o = a1 ∨ o = a2 ∨ o = a3 ∨ o = c1 → ∃ r i, F^[i] (e r) = o := by
      rintro (h | h | h | h)
      · exact ⟨X, 0, by rw [h, ← ha]; rfl⟩
      · exact ⟨X, 1, by rw [h, ← h1, ← ha]; rfl⟩
      · exact ⟨X, 2, by rw [h, ← h2, ← h1, ← ha]; rfl⟩
      · exact ⟨Y, 0, by rw [h, ← hc]; rfl⟩
    rcases o with _ | _ | r
    · exact key (hcov _ (Or.inr (Or.inr (Or.inr rfl))))
    · exact key (hcov _ (Or.inr (Or.inr (Or.inl rfl))))
    · by_cases hr1 : r = X
      · subst hr1; exact key (hcov _ (Or.inl rfl))
      by_cases hr2 : r = Y
      · subst hr2; exact key (hcov _ (Or.inr (Or.inl rfl)))
      exact ⟨r, 0, (hother r hr1 hr2).1⟩
  · intro o
    have key : o = a1 ∨ o = a2 ∨ o = a3 ∨ o = c1 → ∃ r i, F^[i] o = e r := by
      rintro (h | h | h | h)
      · exact ⟨gX, 3, by rw [h]; show F (F (F a1)) = _; rw [h1, h2, h3]⟩
      · exact ⟨gX, 2, by rw [h]; show F (F a2) = _; rw [h2, h3]⟩
      · exact ⟨gX, 1, by rw [h]; exact h3⟩
      · exact ⟨gY, 1, by rw [h]; exact hc1⟩
    rcases o with _ | _ | r
    · exact key (hcov _ (Or.inr (Or.inr (Or.inr rfl))))
    · exact key (hcov _ (Or.inr (Or.inr (Or.inl rfl))))
    · by_cases hr1 : r = X
      · subst hr1; exact key (hcov _ (Or.inl rfl))
      by_cases hr2 : r = Y
      · subst hr2; exact key (hcov _ (Or.inr (Or.inl rfl)))
      exact ⟨r, 0, (hother r hr1 hr2).1.symm⟩

theorem rp2_shape22 {ρ : Type} (X Y : ρ) (F : Option (Option ρ) → Option (Option ρ))
    (e : ρ → Option (Option ρ)) (φ : ρ → ρ) (gX gY : ρ)
    (hother : ∀ r, r ≠ X → r ≠ Y → e r = some (some r) ∧ F (some (some r)) = e (φ r))
    (a1 a2 c1 c2 : Option (Option ρ)) (ha : e X = a1) (h1 : F a1 = a2) (h2 : F a2 = e gX)
    (hc : e Y = c1) (hc1 : F c1 = c2) (hc2 : F c2 = e gY)
    (hcov : ∀ o, (o = some (some X) ∨ o = some (some Y) ∨ o = some none ∨ o = none) →
      o = a1 ∨ o = a2 ∨ o = c1 ∨ o = c2) :
    (∀ r, r ≠ X → r ≠ Y → ∃ i, F^[i] (e r) = e (φ r)) ∧ (∃ i, F^[i] (e X) = e gX) ∧
    (∃ i, F^[i] (e Y) = e gY) ∧ (∀ o, ∃ r i, F^[i] (e r) = o) ∧
    (∀ o, ∃ r i, F^[i] o = e r) := by
  refine ⟨fun r h1 h2 => ⟨1, by rw [(hother r h1 h2).1]; exact (hother r h1 h2).2⟩,
    ⟨2, by show F (F (e X)) = _; rw [ha, h1, h2]⟩,
    ⟨2, by show F (F (e Y)) = _; rw [hc, hc1, hc2]⟩, ?_, ?_⟩
  · intro o
    have key : o = a1 ∨ o = a2 ∨ o = c1 ∨ o = c2 → ∃ r i, F^[i] (e r) = o := by
      rintro (h | h | h | h)
      · exact ⟨X, 0, by rw [h, ← ha]; rfl⟩
      · exact ⟨X, 1, by rw [h, ← h1, ← ha]; rfl⟩
      · exact ⟨Y, 0, by rw [h, ← hc]; rfl⟩
      · exact ⟨Y, 1, by rw [h, ← hc1, ← hc]; rfl⟩
    rcases o with _ | _ | r
    · exact key (hcov _ (Or.inr (Or.inr (Or.inr rfl))))
    · exact key (hcov _ (Or.inr (Or.inr (Or.inl rfl))))
    · by_cases hr1 : r = X
      · subst hr1; exact key (hcov _ (Or.inl rfl))
      by_cases hr2 : r = Y
      · subst hr2; exact key (hcov _ (Or.inr (Or.inl rfl)))
      exact ⟨r, 0, (hother r hr1 hr2).1⟩
  · intro o
    have key : o = a1 ∨ o = a2 ∨ o = c1 ∨ o = c2 → ∃ r i, F^[i] o = e r := by
      rintro (h | h | h | h)
      · exact ⟨gX, 2, by rw [h]; show F (F a1) = _; rw [h1, h2]⟩
      · exact ⟨gX, 1, by rw [h]; exact h2⟩
      · exact ⟨gY, 2, by rw [h]; show F (F c1) = _; rw [hc1, hc2]⟩
      · exact ⟨gY, 1, by rw [h]; exact hc2⟩
    rcases o with _ | _ | r
    · exact key (hcov _ (Or.inr (Or.inr (Or.inr rfl))))
    · exact key (hcov _ (Or.inr (Or.inr (Or.inl rfl))))
    · by_cases hr1 : r = X
      · subst hr1; exact key (hcov _ (Or.inl rfl))
      by_cases hr2 : r = Y
      · subst hr2; exact key (hcov _ (Or.inr (Or.inl rfl)))
      exact ⟨r, 0, (hother r hr1 hr2).1.symm⟩

/-! ## The new system -/

section sysdef
variable {ρ σ : Type} [DecidableEq ρ]

def rp2_nX (X Y : ρ) (j : ℕ) : Option (Option ρ) :=
  if j = 1 then some (some X) else if j = 3 then some (some Y) else if j % 2 = 0 then none
  else some none

def rp2_nY (Y : ρ) (j : ℕ) : Option (Option ρ) :=
  if j = 1 ∨ j = 3 ∨ j = 4 then some none else some (some Y)

def rp2_nu (X Y : ρ) (idx : σ → ℕ) (r : ρ) (u : σ) : Option (Option ρ) :=
  if r = X then rp2_nX X Y (idx u) else if r = Y then rp2_nY Y (idx u) else some (some r)

def rp2_mZ (X : ρ) (j : ℕ) (NX : Option (Option ρ)) : Option (Option ρ) :=
  if j = 2 then some none else if j % 2 = 1 ∨ j = 0 then NX else some (some X)

def rp2_mX (Y : ρ) (s j : ℕ) (NX : Option (Option ρ)) : Option (Option ρ) :=
  if j = 0 then some none else if j = 1 then some (some Y) else if j = 2 then NX
  else if j = 3 then none else if j = 4 then some (some Y) else if j = s - 1 then some none
  else if j % 2 = 1 then none else some none

def rp2_mW (X : ρ) (j : ℕ) (NX NY : Option (Option ρ)) : Option (Option ρ) :=
  if j = 0 ∨ j = 3 ∨ j = 4 then NY else if j = 1 then none
  else if j = 2 ∨ j = 5 then some (some X) else if j % 2 = 0 then NX else some (some X)

def rp2_mY (X : ρ) (j : ℕ) (NX NY : Option (Option ρ)) : Option (Option ρ) :=
  if j = 0 ∨ j = 3 then some (some X) else if j = 4 then NX else NY

def rp2_aY (S : Sys ρ σ) (Y : ρ) (x : ℕ → σ) (idx : σ → ℕ) (u : σ) : σ :=
  if idx u = 1 then x 3 else if idx u = 3 then x 4 else if idx u = 4 then x 0 else S.a Y u

def rp2_S (S : Sys ρ σ) (X Y : ρ) (s : ℕ) (x : ℕ → σ) (idx : σ → ℕ) :
    Sys (Option (Option ρ)) σ where
  a o u := match o with
    | none => S.a X u
    | some none => x (rp2_B s (idx u))
    | some (some r) => if r = X then x (rp2_A s (idx u)) else if r = Y then rp2_aY S Y x idx u
        else S.a r u
  mate o v := match o with
    | none => rp2_mZ X (idx v) (rp2_nu X Y idx (S.mate X v) v)
    | some none => rp2_mW X (idx v) (rp2_nu X Y idx (S.mate X v) v)
        (rp2_nu X Y idx (S.mate Y v) v)
    | some (some r) => if r = X then rp2_mX Y s (idx v) (rp2_nu X Y idx (S.mate X v) v)
        else if r = Y then rp2_mY X (idx v) (rp2_nu X Y idx (S.mate X v) v)
          (rp2_nu X Y idx (S.mate Y v) v)
        else rp2_nu X Y idx (S.mate r v) v

variable {S : Sys ρ σ} {X Y : ρ} {s : ℕ} {x : ℕ → σ} {idx : σ → ℕ}

theorem rp2_sa_Z (u : σ) : (rp2_S S X Y s x idx).a none u = S.a X u := rfl
theorem rp2_sa_W (u : σ) : (rp2_S S X Y s x idx).a (some none) u = x (rp2_B s (idx u)) := rfl
theorem rp2_sa_X (u : σ) : (rp2_S S X Y s x idx).a (some (some X)) u = x (rp2_A s (idx u)) := by
  simp [rp2_S]
theorem rp2_sa_Y (hXY : X ≠ Y) (u : σ) :
    (rp2_S S X Y s x idx).a (some (some Y)) u = rp2_aY S Y x idx u := by
  simp [rp2_S, Ne.symm hXY]
theorem rp2_sa_r {r : ρ} (h1 : r ≠ X) (h2 : r ≠ Y) (u : σ) :
    (rp2_S S X Y s x idx).a (some (some r)) u = S.a r u := by
  simp [rp2_S, h1, h2]
theorem rp2_sm_Z (v : σ) : (rp2_S S X Y s x idx).mate none v =
    rp2_mZ X (idx v) (rp2_nu X Y idx (S.mate X v) v) := rfl
theorem rp2_sm_W (v : σ) : (rp2_S S X Y s x idx).mate (some none) v =
    rp2_mW X (idx v) (rp2_nu X Y idx (S.mate X v) v) (rp2_nu X Y idx (S.mate Y v) v) := rfl
theorem rp2_sm_X (v : σ) : (rp2_S S X Y s x idx).mate (some (some X)) v =
    rp2_mX Y s (idx v) (rp2_nu X Y idx (S.mate X v) v) := by
  simp [rp2_S]
theorem rp2_sm_Y (hXY : X ≠ Y) (v : σ) : (rp2_S S X Y s x idx).mate (some (some Y)) v =
    rp2_mY X (idx v) (rp2_nu X Y idx (S.mate X v) v) (rp2_nu X Y idx (S.mate Y v) v) := by
  simp [rp2_S, Ne.symm hXY]
theorem rp2_sm_r {r : ρ} (h1 : r ≠ X) (h2 : r ≠ Y) (v : σ) :
    (rp2_S S X Y s x idx).mate (some (some r)) v = rp2_nu X Y idx (S.mate r v) v := by
  simp [rp2_S, h1, h2]
theorem rp2_nu_X (u : σ) : rp2_nu X Y idx X u = rp2_nX X Y (idx u) := by
  simp [rp2_nu]
theorem rp2_nu_Y (hXY : X ≠ Y) (u : σ) : rp2_nu X Y idx Y u = rp2_nY Y (idx u) := by
  simp [rp2_nu, Ne.symm hXY]
theorem rp2_nu_r {r : ρ} (h1 : r ≠ X) (h2 : r ≠ Y) (u : σ) :
    rp2_nu X Y idx r u = some (some r) := by
  simp [rp2_nu, h1, h2]

end sysdef

/-! ## Hypotheses, survival of old steps, and the links of old steps -/

section main
variable {ρ σ : Type} [DecidableEq ρ]

structure rp2_H (S : Sys ρ σ) (X Y : ρ) (s : ℕ) (x : ℕ → σ) (idx : σ → ℕ) : Prop where
  hXY : X ≠ Y
  hs : s % 2 = 1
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

theorem rp2_surv (H : rp2_H S X Y s x idx) (r : ρ) (u : σ) :
    (rp2_S S X Y s x idx).a (rp2_nu X Y idx r u) u = S.a r u := by
  have hs := H.hs
  have hs7 := H.hs7
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ u = x j := ⟨idx u, H.hidx u, (H.hxi u).symm⟩
  by_cases hrX : r = X
  · rw [hrX, rp2_nu_X, H.hix j hj, H.hf]
    rcases (show j = 1 ∨ j = 3 ∨ j % 2 = 0 ∨ (j % 2 = 1 ∧ 5 ≤ j ∧ j ≤ s - 2) by omega)
      with h | h | h | h
    · rw [show rp2_nX X Y j = some (some X) by
        simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte],
        rp2_sa_X, H.hix j hj, h, rp2_A1]
    · rw [show rp2_nX X Y j = some (some Y) by
        simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte],
        rp2_sa_Y H.hXY, rp2_aY, H.hix j hj, h]
      simp (disch := omega) only [rep_ite_t, rep_ite_f, ↓reduceIte]
    · rw [show rp2_nX X Y j = none by
        simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte], rp2_sa_Z, H.hf]
    · rw [show rp2_nX X Y j = some none by
        simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte],
        rp2_sa_W, H.hix j hj, rp2_Bup (by omega) (by omega)]
  by_cases hrY : r = Y
  · rw [hrY, rp2_nu_Y H.hXY, H.hix j hj]
    by_cases ha : j = 1
    · rw [show rp2_nY Y j = some none by
        simp (disch := omega) only [rp2_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rp2_sa_W, H.hix j hj, ha, rp2_B1 hs7, H.h1]
    by_cases hb : j = 3
    · rw [show rp2_nY Y j = some none by
        simp (disch := omega) only [rp2_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rp2_sa_W, H.hix j hj, hb, rp2_B3 hs7, H.h3]
    by_cases hc : j = 4
    · rw [show rp2_nY Y j = some none by
        simp (disch := omega) only [rp2_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rp2_sa_W, H.hix j hj, hc, rp2_B4 hs7, H.h2]
    rw [show rp2_nY Y j = some (some Y) by
        simp (disch := omega) only [rp2_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rp2_sa_Y H.hXY, rp2_aY, H.hix j hj]
    simp (disch := omega) only [rep_ite_t, rep_ite_f, ↓reduceIte]
  · rw [rp2_nu_r hrX hrY, rp2_sa_r hrX hrY]

theorem rp2_bmate (H : rp2_H S X Y s x idx) (r : ρ) (u : σ) :
    (rp2_S S X Y s x idx).mate (rp2_nu X Y idx r u) (S.a r u) =
      rp2_nu X Y idx (S.mate r (S.a r u)) (S.a r u) := by
  have hs := H.hs
  have hs7 := H.hs7
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ u = x j := ⟨idx u, H.hidx u, (H.hxi u).symm⟩
  by_cases hrX : r = X
  · rw [hrX, rp2_nu_X, H.hix j hj, H.hf]
    by_cases hl : j = s - 1
    · rw [show rp2_nX X Y j = none by
        simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte],
        show j + 1 = s by omega, H.hxs, rp2_sm_Z, H.hix 0 (by omega)]
      simp (disch := omega) only [rp2_mZ, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    have hv : idx (x (j + 1)) = j + 1 := H.hix (j + 1) (by omega)
    rcases (show j = 1 ∨ j = 3 ∨ j % 2 = 0 ∨ (j % 2 = 1 ∧ 5 ≤ j ∧ j ≤ s - 2) by omega)
      with h | h | h | h
    · rw [show rp2_nX X Y j = some (some X) by
        simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte], rp2_sm_X, hv]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [show rp2_nX X Y j = some (some Y) by
        simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte], rp2_sm_Y H.hXY, hv]
      simp (disch := omega) only [rp2_mY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [show rp2_nX X Y j = none by
        simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte], rp2_sm_Z, hv]
      simp (disch := omega) only [rp2_mZ, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [show rp2_nX X Y j = some none by
        simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte], rp2_sm_W, hv]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  by_cases hrY : r = Y
  · rw [hrY, rp2_nu_Y H.hXY, H.hix j hj]
    by_cases ha : j = 1
    · rw [show rp2_nY Y j = some none by
        simp (disch := omega) only [rp2_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        ha, H.h1, rp2_sm_W, H.hix 4 (by omega)]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    by_cases hb : j = 3
    · rw [show rp2_nY Y j = some none by
        simp (disch := omega) only [rp2_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        hb, H.h3, rp2_sm_W, H.hix 0 (by omega)]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    by_cases hc : j = 4
    · rw [show rp2_nY Y j = some none by
        simp (disch := omega) only [rp2_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        hc, H.h2, rp2_sm_W, H.hix 3 (by omega)]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    rw [show rp2_nY Y j = some (some Y) by
        simp (disch := omega) only [rp2_nY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte],
        rp2_sm_Y H.hXY]
    have n0 : idx (S.a Y (x j)) ≠ 0 := by
      intro h
      have : S.a Y (x j) = S.a Y (x 3) := by rw [H.h3, ← h, H.hxi]
      have := congrArg idx (H.hinj Y this)
      rw [H.hix j hj, H.hix 3 (by omega)] at this
      exact hb this
    have n3 : idx (S.a Y (x j)) ≠ 3 := by
      intro h
      have : S.a Y (x j) = S.a Y (x 4) := by rw [H.h2, ← h, H.hxi]
      have := congrArg idx (H.hinj Y this)
      rw [H.hix j hj, H.hix 4 (by omega)] at this
      exact hc this
    have n4 : idx (S.a Y (x j)) ≠ 4 := by
      intro h
      have : S.a Y (x j) = S.a Y (x 1) := by rw [H.h1, ← h, H.hxi]
      have := congrArg idx (H.hinj Y this)
      rw [H.hix j hj, H.hix 1 (by omega)] at this
      exact ha this
    simp (disch := omega) only [rp2_mY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · rw [rp2_nu_r hrX hrY, rp2_sm_r hrX hrY]

end main

/-! ## The quadrangle rule -/

def rp2_Pp {α σ : Type} (S' : Sys α σ) (r' : α) (u : σ) : Prop :=
  S'.a (S'.mate r' (S'.a r' u)) (S'.a r' u) = u ∧ S'.mate (S'.mate r' (S'.a r' u)) u = r'

theorem rp2_pair {α σ : Type} (S' : Sys α σ) (r' m : α) (u w : σ) (ha : S'.a r' u = w)
    (hm : S'.mate r' w = m) (hb : S'.a m w = u) (hm2 : S'.mate m u = r') : rp2_Pp S' r' u := by
  unfold rp2_Pp; rw [ha, hm, hb, hm2]; exact ⟨rfl, rfl⟩

section quad
variable {ρ σ : Type} [DecidableEq ρ]
variable {S : Sys ρ σ} {X Y : ρ} {s : ℕ} {x : ℕ → σ} {idx : σ → ℕ}

theorem rp2_P_old (H : rp2_H S X Y s x idx) (r : ρ) (u : σ) :
    rp2_Pp (rp2_S S X Y s x idx) (rp2_nu X Y idx r u) u := by
  unfold rp2_Pp
  rw [rp2_surv H r u, rp2_bmate H r u]
  obtain ⟨q1, q2⟩ := H.hsplit.quad r (S.a r u)
  have htv : S.a (S.mate r (S.a r u)) (S.a r u) = u := H.hinj r q2
  constructor
  · rw [rp2_surv H, htv]
  · have := rp2_bmate H (S.mate r (S.a r u)) (S.a r u)
    rw [q1, htv] at this
    exact this

theorem rp2_aZx (H : rp2_H S X Y s x idx) (j : ℕ) :
    (rp2_S S X Y s x idx).a none (x j) = x (j + 1) := H.hf j
theorem rp2_aWx (H : rp2_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    (rp2_S S X Y s x idx).a (some none) (x j) = x (rp2_B s j) := by
  rw [rp2_sa_W, H.hix j hj]
theorem rp2_aXx (H : rp2_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    (rp2_S S X Y s x idx).a (some (some X)) (x j) = x (rp2_A s j) := by
  rw [rp2_sa_X, H.hix j hj]
theorem rp2_aY1 (H : rp2_H S X Y s x idx) :
    (rp2_S S X Y s x idx).a (some (some Y)) (x 1) = x 3 := by
  have := H.hs7
  rw [rp2_sa_Y H.hXY, rp2_aY, H.hix 1 (by omega)]
  simp (disch := omega) only [rep_ite_t, rep_ite_f, ↓reduceIte]
theorem rp2_aY4 (H : rp2_H S X Y s x idx) :
    (rp2_S S X Y s x idx).a (some (some Y)) (x 4) = x 0 := by
  have := H.hs7
  rw [rp2_sa_Y H.hXY, rp2_aY, H.hix 4 (by omega)]
  simp (disch := omega) only [rep_ite_t, rep_ite_f, ↓reduceIte]
theorem rp2_mZx (H : rp2_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    (rp2_S S X Y s x idx).mate none (x j) =
      rp2_mZ X j (rp2_nu X Y idx (S.mate X (x j)) (x j)) := by
  rw [rp2_sm_Z, H.hix j hj]
theorem rp2_mWx (H : rp2_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    (rp2_S S X Y s x idx).mate (some none) (x j) =
      rp2_mW X j (rp2_nu X Y idx (S.mate X (x j)) (x j))
        (rp2_nu X Y idx (S.mate Y (x j)) (x j)) := by
  rw [rp2_sm_W, H.hix j hj]
theorem rp2_mXx (H : rp2_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    (rp2_S S X Y s x idx).mate (some (some X)) (x j) =
      rp2_mX Y s j (rp2_nu X Y idx (S.mate X (x j)) (x j)) := by
  rw [rp2_sm_X, H.hix j hj]
theorem rp2_mYx (H : rp2_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    (rp2_S S X Y s x idx).mate (some (some Y)) (x j) =
      rp2_mY X j (rp2_nu X Y idx (S.mate X (x j)) (x j))
        (rp2_nu X Y idx (S.mate Y (x j)) (x j)) := by
  rw [rp2_sm_Y H.hXY, H.hix j hj]

theorem rp2_P_Z (H : rp2_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    rp2_Pp (rp2_S S X Y s x idx) none (x j) := by
  have hs := H.hs
  have hs7 := H.hs7
  rcases (show j % 2 = 0 ∨ j = 1 ∨ j = 3 ∨ (j % 2 = 1 ∧ 5 ≤ j ∧ j ≤ s - 2) by omega)
    with h | h | h | h
  · have := rp2_P_old H X (x j)
    rwa [rp2_nu_X, H.hix j hj, show rp2_nX X Y j = none by
      simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte]] at this
  · subst h
    refine rp2_pair _ _ (some none) _ (x 2) (rp2_aZx H 1) ?_ ?_ ?_
    · rw [rp2_mZx H (by omega)]
      simp (disch := omega) only [rp2_mZ, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aWx H (by omega), rp2_B2 hs7]
    · rw [rp2_mWx H (by omega)]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · subst h
    refine rp2_pair _ _ (some (some X)) _ (x 4) (rp2_aZx H 3) ?_ ?_ ?_
    · rw [rp2_mZx H (by omega)]
      simp (disch := omega) only [rp2_mZ, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aXx H (by omega), rp2_A4]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · refine rp2_pair _ _ (some (some X)) _ (x (j + 1)) (rp2_aZx H j) ?_ ?_ ?_
    · rw [rp2_mZx H (by omega)]
      simp (disch := omega) only [rp2_mZ, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aXx H (by omega), rp2_Adn (by omega), Nat.add_sub_cancel]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]

theorem rp2_P_W (H : rp2_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    rp2_Pp (rp2_S S X Y s x idx) (some none) (x j) := by
  have hs := H.hs
  have hs7 := H.hs7
  rcases (show (j = 1 ∨ j = 3 ∨ j = 4) ∨ (j % 2 = 1 ∧ 5 ≤ j) ∨ j = 0 ∨ j = 2 ∨ j = s - 1 ∨
    (j % 2 = 0 ∧ 6 ≤ j ∧ j ≤ s - 3) by omega) with h | h | h | h | h | h
  · have := rp2_P_old H Y (x j)
    rwa [rp2_nu_Y H.hXY, H.hix j hj, show rp2_nY Y j = some none by
      simp (disch := omega) only [rp2_nY, rep_ite_t, rep_ite_f, ↓reduceIte]] at this
  · have := rp2_P_old H X (x j)
    rwa [rp2_nu_X, H.hix j hj, show rp2_nX X Y j = some none by
      simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte]] at this
  · subst h
    refine rp2_pair _ _ (some (some X)) _ (x 5) ?_ ?_ ?_ ?_
    · rw [rp2_aWx H (by omega), rp2_B0]
    · rw [rp2_mWx H (by omega)]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aXx H (by omega), rp2_A5]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · subst h
    refine rp2_pair _ _ none _ (x 1) ?_ ?_ (rp2_aZx H 1) ?_
    · rw [rp2_aWx H (by omega), rp2_B2 hs7]
    · rw [rp2_mWx H (by omega)]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_mZx H (by omega)]
      simp (disch := omega) only [rp2_mZ, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · subst h
    refine rp2_pair _ _ (some (some X)) _ (x 2) ?_ ?_ ?_ ?_
    · rw [rp2_aWx H (by omega), rp2_Bt hs7]
    · rw [rp2_mWx H (by omega)]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aXx H (by omega), rp2_A2]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · refine rp2_pair _ _ (some (some X)) _ (x (j + 1)) ?_ ?_ ?_ ?_
    · rw [rp2_aWx H (by omega), rp2_Bup (by omega) (by omega)]
    · rw [rp2_mWx H (by omega)]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aXx H (by omega), rp2_Adn (by omega), Nat.add_sub_cancel]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]

theorem rp2_P_X (H : rp2_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    rp2_Pp (rp2_S S X Y s x idx) (some (some X)) (x j) := by
  have hs := H.hs
  have hs7 := H.hs7
  rcases (show j = 1 ∨ j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ (j % 2 = 0 ∧ 6 ≤ j) ∨
    (j % 2 = 1 ∧ 7 ≤ j ∧ j ≤ s - 2) by omega) with h | h | h | h | h | h | h | h
  · have := rp2_P_old H X (x j)
    rwa [rp2_nu_X, H.hix j hj, show rp2_nX X Y j = some (some X) by
      simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte]] at this
  · subst h
    refine rp2_pair _ _ (some (some Y)) _ (x 4) ?_ ?_ (rp2_aY4 H) ?_
    · rw [rp2_aXx H (by omega), rp2_A0]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_mYx H (by omega)]
      simp (disch := omega) only [rp2_mY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · subst h
    refine rp2_pair _ _ (some none) _ (x (s - 1)) ?_ ?_ ?_ ?_
    · rw [rp2_aXx H (by omega), rp2_A2]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aWx H (by omega), rp2_Bt hs7]
    · rw [rp2_mWx H (by omega)]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · subst h
    refine rp2_pair _ _ (some (some Y)) _ (x 1) ?_ ?_ (rp2_aY1 H) ?_
    · rw [rp2_aXx H (by omega), rp2_A3]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_mYx H (by omega)]
      simp (disch := omega) only [rp2_mY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · subst h
    refine rp2_pair _ _ none _ (x 3) ?_ ?_ (rp2_aZx H 3) ?_
    · rw [rp2_aXx H (by omega), rp2_A4]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_mZx H (by omega)]
      simp (disch := omega) only [rp2_mZ, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · subst h
    refine rp2_pair _ _ (some none) _ (x 0) ?_ ?_ ?_ ?_
    · rw [rp2_aXx H (by omega), rp2_A5]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aWx H (by omega), rp2_B0]
    · rw [rp2_mWx H (by omega)]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · refine rp2_pair _ _ none _ (x (j - 1)) ?_ ?_ ?_ ?_
    · rw [rp2_aXx H (by omega), rp2_Adn (by omega)]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aZx H, Nat.sub_add_cancel (by omega)]
    · rw [rp2_mZx H (by omega)]
      simp (disch := omega) only [rp2_mZ, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · refine rp2_pair _ _ (some none) _ (x (j - 1)) ?_ ?_ ?_ ?_
    · rw [rp2_aXx H (by omega), rp2_Adn (by omega)]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aWx H (by omega), rp2_Bup (by omega) (by omega), Nat.sub_add_cancel (by omega)]
    · rw [rp2_mWx H (by omega)]
      simp (disch := omega) only [rp2_mW, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]

theorem rp2_P_Y (H : rp2_H S X Y s x idx) {j : ℕ} (hj : j < s) :
    rp2_Pp (rp2_S S X Y s x idx) (some (some Y)) (x j) := by
  have hs := H.hs
  have hs7 := H.hs7
  rcases (show j = 3 ∨ (j ≠ 1 ∧ j ≠ 3 ∧ j ≠ 4) ∨ j = 1 ∨ j = 4 by omega) with h | h | h | h
  · have := rp2_P_old H X (x j)
    rwa [rp2_nu_X, H.hix j hj, show rp2_nX X Y j = some (some Y) by
      simp (disch := omega) only [rp2_nX, rep_ite_t, rep_ite_f, ↓reduceIte]] at this
  · have := rp2_P_old H Y (x j)
    rwa [rp2_nu_Y H.hXY, H.hix j hj, show rp2_nY Y j = some (some Y) by
      simp (disch := omega) only [rp2_nY, rep_ite_t, rep_ite_f, ↓reduceIte]] at this
  · subst h
    refine rp2_pair _ _ (some (some X)) _ (x 3) (rp2_aY1 H) ?_ ?_ ?_
    · rw [rp2_mYx H (by omega)]
      simp (disch := omega) only [rp2_mY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aXx H (by omega), rp2_A3]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
  · subst h
    refine rp2_pair _ _ (some (some X)) _ (x 0) (rp2_aY4 H) ?_ ?_ ?_
    · rw [rp2_mYx H (by omega)]
      simp (disch := omega) only [rp2_mY, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]
    · rw [rp2_aXx H (by omega), rp2_A0]
    · rw [rp2_mXx H (by omega)]
      simp (disch := omega) only [rp2_mX, rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte]

theorem rp2_P (H : rp2_H S X Y s x idx) (r' : Option (Option ρ)) (u : σ) :
    rp2_Pp (rp2_S S X Y s x idx) r' u := by
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ u = x j := ⟨idx u, H.hidx u, (H.hxi u).symm⟩
  rcases r' with _ | _ | r
  · exact rp2_P_Z H hj
  · exact rp2_P_W H hj
  · by_cases hrX : r = X
    · rw [hrX]; exact rp2_P_X H hj
    by_cases hrY : r = Y
    · rw [hrY]; exact rp2_P_Y H hj
    have := rp2_P_old H r (x j)
    rwa [rp2_nu_r hrX hrY] at this

theorem rp2_quad (H : rp2_H S X Y s x idx)
    (hsurj : ∀ r', Surjective ((rp2_S S X Y s x idx).a r')) (r' : Option (Option ρ)) (v : σ) :
    (rp2_S S X Y s x idx).mate ((rp2_S S X Y s x idx).mate r' v)
        ((rp2_S S X Y s x idx).a ((rp2_S S X Y s x idx).mate r' v) v) = r' ∧
      (rp2_S S X Y s x idx).a r' ((rp2_S S X Y s x idx).a ((rp2_S S X Y s x idx).mate r' v) v)
        = v := by
  obtain ⟨u, rfl⟩ := hsurj r' v
  obtain ⟨p1, p2⟩ := rp2_P H r' u
  rw [p1]
  exact ⟨p2, rfl⟩

end quad

/-! ## The cycle of rows around each symbol -/

section cyc
variable {ρ σ : Type} [DecidableEq ρ]
variable {S : Sys ρ σ} {X Y : ρ} {s : ℕ} {x : ℕ → σ} {idx : σ → ℕ}

theorem rp2_tuple (H : rp2_H S X Y s x idx) (v : σ) (gX gY : ρ)
    (hg : (idx v = 1 ∧ gX = S.mate Y v ∧ gY = S.mate X v) ∨
      (idx v ≠ 1 ∧ gX = S.mate X v ∧ gY = S.mate Y v)) :
    let F := fun o => (rp2_S S X Y s x idx).mate o v
    let e := fun t => rp2_nu X Y idx t v
    let φ := fun t => S.mate t v
    (∀ r, r ≠ X → r ≠ Y → ∃ i, F^[i] (e r) = e (φ r)) ∧ (∃ i, F^[i] (e X) = e gX) ∧
    (∃ i, F^[i] (e Y) = e gY) ∧ (∀ o, ∃ r i, F^[i] (e r) = o) ∧
    (∀ o, ∃ r i, F^[i] o = e r) := by
  intro F e φ
  have hs := H.hs
  have hs7 := H.hs7
  have hother : ∀ r, r ≠ X → r ≠ Y → e r = some (some r) ∧ F (some (some r)) = e (φ r) :=
    fun r h1 h2 => ⟨rp2_nu_r h1 h2 v, rp2_sm_r h1 h2 v⟩
  have hother' : ∀ r, r ≠ Y → r ≠ X → e r = some (some r) ∧ F (some (some r)) = e (φ r) :=
    fun r h1 h2 => hother r h2 h1
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ v = x j := ⟨idx v, H.hidx v, (H.hxi v).symm⟩
  have hjj : idx (x j) = j := H.hix j hj
  have fZ : F none = rp2_mZ X j (e (φ X)) := by
    show (rp2_S S X Y s x idx).mate none (x j) = _; rw [rp2_sm_Z, hjj]
  have fW : F (some none) = rp2_mW X j (e (φ X)) (e (φ Y)) := by
    show (rp2_S S X Y s x idx).mate (some none) (x j) = _; rw [rp2_sm_W, hjj]
  have fX : F (some (some X)) = rp2_mX Y s j (e (φ X)) := by
    show (rp2_S S X Y s x idx).mate (some (some X)) (x j) = _; rw [rp2_sm_X, hjj]
  have fY : F (some (some Y)) = rp2_mY X j (e (φ X)) (e (φ Y)) := by
    show (rp2_S S X Y s x idx).mate (some (some Y)) (x j) = _; rw [rp2_sm_Y H.hXY, hjj]
  have eX : e X = rp2_nX X Y j := by
    show rp2_nu X Y idx X (x j) = _; rw [rp2_nu_X, hjj]
  have eY : e Y = rp2_nY Y j := by
    show rp2_nu X Y idx Y (x j) = _; rw [rp2_nu_Y H.hXY, hjj]
  rw [hjj] at hg
  have swap5 : ∀ {P1 P2 P3 P4 P5 : Prop}, (P1' : Prop) → (P1' → P1) →
      P1' ∧ P3 ∧ P2 ∧ P4 ∧ P5 → P1 ∧ P2 ∧ P3 ∧ P4 ∧ P5 :=
    fun _ h ⟨a, b, c, d, f⟩ => ⟨h a, c, b, d, f⟩
  have flip : (∀ r, r ≠ Y → r ≠ X → ∃ i, F^[i] (e r) = e (φ r)) →
      (∀ r, r ≠ X → r ≠ Y → ∃ i, F^[i] (e r) = e (φ r)) := fun h r h1 h2 => h r h2 h1
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ (j % 2 = 1 ∧ 5 ≤ j ∧ j ≤ s - 2) ∨
    (j % 2 = 0 ∧ 6 ≤ j) by omega) with h | h | h | h | h | h | h
  · -- X: Z; Y: Y', X', W
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact swap5 _ flip (rp2_shape31 Y X F e φ _ _ hother'
      (some (some Y)) (some (some X)) (some none) none
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nY])
      (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mY])
      (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mX])
      (by rw [fW]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mW]; try rfl)
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nX])
      (by rw [fZ]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mZ]; try rfl)
      (by rintro o (rfl | rfl | rfl | rfl) <;> simp))
  · -- split: X: X', Y'; Y: W, Z
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_right (by omega)
    exact rp2_shape22 X Y F e φ _ _ hother
      (some (some X)) (some (some Y)) (some none) none
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nX])
      (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mX])
      (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mY]; try rfl)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nY])
      (by rw [fW]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mW])
      (by rw [fZ]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mZ]; try rfl)
      (by rintro o (rfl | rfl | rfl | rfl) <;> simp)
  · -- X: Z, W, X'; Y: Y'
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact rp2_shape31 X Y F e φ _ _ hother none (some none) (some (some X)) (some (some Y))
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nX])
      (by rw [fZ]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mZ])
      (by rw [fW]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mW])
      (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mX]; try rfl)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nY])
      (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mY]; try rfl)
      (by rintro o (rfl | rfl | rfl | rfl) <;> simp)
  · -- X: Y', X', Z; Y: W
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact rp2_shape31 X Y F e φ _ _ hother (some (some Y)) (some (some X)) none (some none)
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nX])
      (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mY])
      (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mX])
      (by rw [fZ]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mZ]; try rfl)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nY])
      (by rw [fW]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mW]; try rfl)
      (by rintro o (rfl | rfl | rfl | rfl) <;> simp)
  · -- X: Z, X', Y'; Y: W
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact rp2_shape31 X Y F e φ _ _ hother none (some (some X)) (some (some Y)) (some none)
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nX])
      (by rw [fZ]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mZ])
      (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mX])
      (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mY]; try rfl)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nY])
      (by rw [fW]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mW]; try rfl)
      (by rintro o (rfl | rfl | rfl | rfl) <;> simp)
  · -- odd: X: W, X', Z; Y: Y'
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact rp2_shape31 X Y F e φ _ _ hother (some none) (some (some X)) none (some (some Y))
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nX])
      (by rw [fW]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mW])
      (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mX])
      (by rw [fZ]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mZ]; try rfl)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nY])
      (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mY]; try rfl)
      (by rintro o (rfl | rfl | rfl | rfl) <;> simp)
  · -- even: X: Z, X', W; Y: Y'
    obtain ⟨-, rfl, rfl⟩ := hg.resolve_left (by omega)
    exact rp2_shape31 X Y F e φ _ _ hother none (some (some X)) (some none) (some (some Y))
      (by rw [eX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nX])
      (by rw [fZ]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mZ])
      (by rw [fX]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mX])
      (by rw [fW]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mW]; try rfl)
      (by rw [eY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, rp2_nY])
      (by rw [fY]; simp (disch := omega) only [rep_ite_t, rep_ite_f, true_or, or_true, ↓reduceIte, ite_self, rp2_mY]; try rfl)
      (by rintro o (rfl | rfl | rfl | rfl) <;> simp)

theorem rp2_msurj (H : rp2_H S X Y s x idx) (v : σ) (t : ρ) : ∃ r, S.mate r v = t := by
  obtain ⟨q1, q2⟩ := H.hsplit.quad t (S.a t v)
  have hw := H.hinj t q2
  rw [hw] at q1
  exact ⟨_, q1⟩

theorem rp2_mcyc (H : rp2_H S X Y s x idx) (v : σ) (o o' : Option (Option ρ)) :
    ∃ i, (fun o => (rp2_S S X Y s x idx).mate o v)^[i] o = o' := by
  by_cases h1 : idx v = 1
  · obtain ⟨t1, t2, t3, t4, t5⟩ := rp2_tuple H v (S.mate Y v) (S.mate X v) (Or.inl ⟨h1, rfl, rfl⟩)
    have hv : v = x 1 := by rw [← H.hxi v, h1]
    subst hv
    refine rep_glue _ _ ?_ t4 t5 o o'
    have hcov := H.hsplit.mcyc₀
    have hsep := H.hsplit.sep
    obtain ⟨pX, pY⟩ := rep_periodic (fun r => S.mate r (x 1)) X Y (rp2_msurj H (x 1)) hcov hsep
    refine rep_split_trans (fun a b => ∃ i, (fun o => (rp2_S S X Y s x idx).mate o (x 1))^[i]
      (rp2_nu X Y idx a (x 1)) = rp2_nu X Y idx b (x 1)) (fun a => ⟨0, rfl⟩) ?_
      (fun r => S.mate r (x 1)) X Y t1 t2 t3 hcov hsep pX pY
    rintro a b c ⟨i, hi⟩ ⟨k, hk⟩
    exact ⟨k + i, by rw [iterate_add_apply, hi, hk]⟩
  · obtain ⟨t1, t2, t3, t4, t5⟩ := rp2_tuple H v (S.mate X v) (S.mate Y v) (Or.inr ⟨h1, rfl, rfl⟩)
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

/-! ## Each new row is one cycle -/

theorem rp2_iterA (H : rp2_H S X Y s x idx) : ∀ n i, i < s →
    ((rp2_S S X Y s x idx).a (some (some X)))^[n] (x i) = x ((rp2_A s)^[n] i) := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    rw [iterate_succ_apply, iterate_succ_apply, rp2_sa_X, H.hix i hi]
    exact ih _ (rp2_A_lt H.hs7 hi)

theorem rp2_iterB (H : rp2_H S X Y s x idx) : ∀ n i, i < s →
    ((rp2_S S X Y s x idx).a (some none))^[n] (x i) = x ((rp2_B s)^[n] i) := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    rw [iterate_succ_apply, iterate_succ_apply, rp2_sa_W, H.hix i hi]
    exact ih _ (rp2_B_lt H.hs7 hi)

theorem rp2_xne (H : rp2_H S X Y s x idx) {a b : ℕ} (ha : a < s) (hb : b < s) (hab : a ≠ b) :
    x a ≠ x b := by
  intro h
  have := congrArg idx h
  rw [H.hix a ha, H.hix b hb] at this
  exact hab this

theorem rp2_acyc (H : rp2_H S X Y s x idx) (r' : Option (Option ρ)) (u v : σ) :
    ∃ i, ((rp2_S S X Y s x idx).a r')^[i] u = v := by
  classical
  have hs7 := H.hs7
  rcases r' with _ | _ | r
  · rw [show (rp2_S S X Y s x idx).a none = S.a X from funext rp2_sa_Z]
    exact H.hsplit.acyc X u v
  · obtain ⟨n, hn⟩ := rp2_B_cyc hs7 (idx u) (idx v) (H.hidx u) (H.hidx v)
    refine ⟨n, ?_⟩
    rw [← H.hxi u, rp2_iterB H n _ (H.hidx u), hn, H.hxi]
  by_cases hrX : r = X
  · rw [hrX]
    obtain ⟨n, hn⟩ := rp2_A_cyc hs7 (idx u) (idx v) (H.hidx u) (H.hidx v)
    refine ⟨n, ?_⟩
    rw [← H.hxi u, rp2_iterA H n _ (H.hidx u), hn, H.hxi]
  by_cases hrY : r = Y
  · rw [hrY]
    set τ := Equiv.swap (x 3) (x 4) with hτ
    have hconj : ∀ w, (rp2_S S X Y s x idx).a (some (some Y)) w = τ (S.a Y (τ w)) := by
      intro w
      obtain ⟨j, hj, rfl⟩ : ∃ j, j < s ∧ w = x j := ⟨idx w, H.hidx w, (H.hxi w).symm⟩
      rw [rp2_sa_Y H.hXY, rp2_aY, H.hix j hj]
      by_cases ha : j = 1
      · rw [rep_ite_t ha, ha, hτ, Equiv.swap_apply_of_ne_of_ne (rp2_xne H (by omega) (by omega)
          (by omega)) (rp2_xne H (by omega) (by omega) (by omega)), H.h1, Equiv.swap_apply_right]
      rw [rep_ite_f ha]
      by_cases hb : j = 3
      · rw [rep_ite_t hb, hb, hτ, Equiv.swap_apply_left, H.h2, Equiv.swap_apply_left]
      rw [rep_ite_f hb]
      by_cases hc : j = 4
      · rw [rep_ite_t hc, hc, hτ, Equiv.swap_apply_right, H.h3,
          Equiv.swap_apply_of_ne_of_ne (rp2_xne H (by omega) (by omega) (by omega))
          (rp2_xne H (by omega) (by omega) (by omega))]
      rw [rep_ite_f hc, hτ, Equiv.swap_apply_of_ne_of_ne (rp2_xne H hj (by omega) hb)
          (rp2_xne H hj (by omega) hc)]
      have n3 : S.a Y (x j) ≠ x 3 := by
        rw [← H.h2]; intro h; exact rp2_xne H hj (by omega) hc (H.hinj Y h)
      have n4 : S.a Y (x j) ≠ x 4 := by
        rw [← H.h1]; intro h; exact rp2_xne H hj (by omega) ha (H.hinj Y h)
      rw [Equiv.swap_apply_of_ne_of_ne n3 n4]
    have hit : ∀ n w, ((rp2_S S X Y s x idx).a (some (some Y)))^[n] w = τ ((S.a Y)^[n] (τ w)) := by
      intro n
      induction n with
      | zero => intro w; show w = τ (τ w); rw [hτ, Equiv.swap_apply_self]
      | succ n ih =>
        intro w
        rw [iterate_succ_apply, iterate_succ_apply, hconj, ih, Equiv.swap_apply_self]
    obtain ⟨n, hn⟩ := H.hsplit.acyc Y (τ u) (τ v)
    exact ⟨n, by rw [hit, hn, Equiv.swap_apply_self]⟩
  · rw [show (rp2_S S X Y s x idx).a (some (some r)) = S.a r from funext (rp2_sa_r hrX hrY)]
    exact H.hsplit.acyc r u v

theorem rp2_good (H : rp2_H S X Y s x idx) : (rp2_S S X Y s x idx).Good where
  acyc := rp2_acyc H
  mcyc v := rp2_mcyc H v
  quad := rp2_quad H (fun r' => diag_surj _ (rp2_acyc H r'))

end cyc

theorem rp2_period {σ : Type} [Fintype σ] (f : σ → σ) (e₀ : σ)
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

theorem rp2_main {ρ σ : Type} [Fintype σ] (S : Sys ρ σ) (X Y : ρ) (x₀ : σ)
    (hS : S.Split (S.a X x₀) X Y)
    (hs : Fintype.card σ % 2 = 1) (hs7 : 7 ≤ Fintype.card σ)
    (h1 : S.a Y (S.a X x₀) = (S.a X)^[4] x₀)
    (h2 : S.a Y ((S.a X)^[4] x₀) = (S.a X)^[3] x₀)
    (h3 : S.a Y ((S.a X)^[3] x₀) = x₀) :
    ∃ S' : Sys (Option (Option ρ)) σ, S'.Good ∧
      (∀ (r : ρ) (u : σ), ∃ r' : Option (Option ρ), S'.a r' u = S.a r u) := by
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
  have H : rp2_H S X Y s x idx :=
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
  exact ⟨rp2_S S X Y s x idx, rp2_good H, fun r u => ⟨_, rp2_surv H r u⟩⟩

/-- Two more rows for a row system that is split at one symbol, with the local pattern of
PROOF.md, section 8: the result is a good system in which every old step survives. -/
theorem Sys.repair2 {ρ σ : Type} [Fintype σ] (S : Sys ρ σ) (X Y : ρ) (x₀ : σ)
    (hS : S.Split (S.a X x₀) X Y)
    (hs : Fintype.card σ % 2 = 1) (hs7 : 7 ≤ Fintype.card σ)
    (h1 : S.a Y (S.a X x₀) = (S.a X)^[4] x₀)
    (h2 : S.a Y ((S.a X)^[4] x₀) = (S.a X)^[3] x₀)
    (h3 : S.a Y ((S.a X)^[3] x₀) = x₀) :
    ∃ S' : Sys (Option (Option ρ)) σ, S'.Good ∧
      (∀ (r : ρ) (u : σ), ∃ r' : Option (Option ρ), S'.a r' u = S.a r u) := by
  exact rp2_main S X Y x₀ hS hs hs7 h1 h2 h3

end WhiteGenus
