import conjectures.white_genus.SysAdd
import conjectures.white_genus.Trans
import conjectures.white_genus.AddRow

/-!
# The case `n = 1`, `m ≡ 1 (mod 4)`

For `m = 1` the graph `K_{1,1,1}` is a triangle (two faces). For `m ≥ 5` put `h = (m - 1) / 2`
(even, `h ≥ 2`) and `M = m - 1 = 2 h`.

## The translated system on `ZMod (2 h)` with two marks (`TransData (2 * h) 2`)

* the list `P = (0, 1, …, h - 1, 2h - 1, 2h - 2, …, h)`: `P i = i` for `i < h` and
  `P i = 3h - 1 - i` for `h ≤ i ≤ 2h - 1`; the inverse `pos` is given by the same formula;
* step sizes `P (i + 1) - P i`: `+1` at the positions `0, …, h - 2`; `h` at the position
  `h - 1` (from `h - 1` to `2h - 1`); `-1` at the positions `h, …, 2h - 2`; `h` at the
  position `2h - 1` (from `h` to `0`; `-h = h` modulo `2h`);
* marks: the mark `0` at the position `h - 2` and the mark `1` at the position `h`
  (`mpos 0 = h - 2`, `mpos 1 = h`); their steps have sizes `+1` and `-1`, units;
* `μ` swaps `j` and `h + 1 + j` for `0 ≤ j ≤ h - 3` (sizes `+1` and `-1`) and fixes the four
  other positions `h - 2`, `h - 1`, `h`, `2h - 1` (the two marked ones and the two steps of
  size `h`, which is its own opposite);
* `cy = cyinv = τ`, the involution that swaps `t` and `h + 1 + t` for the *odd* `t` with
  `1 ≤ t ≤ h - 3` and fixes the rest; then `μ (τ j) + 1 = τ (j + 1)` for every `j`.

In natural numbers `x < 2h` (as in `Even.lean`):
`Pn x = if x < h then x else 3 * h - 1 - x`,
`Mun x = if x + 3 ≤ h then h + 1 + x else if h + 1 ≤ x ∧ x + 2 ≤ 2 * h then x - h - 1 else x`,
`Taun x = if x % 2 = 1 ∧ x + 3 ≤ h then h + 1 + x
          else if h + 1 ≤ x ∧ x + 2 ≤ 2 * h ∧ (x - h - 1) % 2 = 1 then x - h - 1 else x`.
(These formulas were tested for all even `h < 60`: `P`, `μ`, `τ` are involutions, the step
sizes are as stated, `μ` pairs opposite bare steps, and `μ (τ j) + 1 ≡ τ (j + 1)`.)

## From the system to `K_{m,m,1}`

Let `S` be the row system of this data (`TransData.sys`): rows `ZMod (2h)`, symbols
`ZMod (2h) ⊕ Fin 2`, good by `TransData.good`. Write `p = inr 0` and `z = inr 1`.

* In the row `0`: `S.a 0 p = inl (h - 1)`, `S.a 0 (inl (h - 1)) = inl (2h - 1)` (the position
  `h - 1` is not marked, and `P h = 2h - 1`), `S.a 0 (inl (2h - 1)) = z` (the position `h` has
  the mark `1`). So `(S.a 0)^[3] p = z`.
* The number of symbols is `2h + 2 ≡ 2 (mod 4)`. `Sys.addRow S _ _ 0 p` gives a good system
  `S'` on the `2h + 1 = m` rows `Option (ZMod (2h))` in which every old step survives and
  some row has the step `z → p`.
* Every residue `b` is followed by `p` in the row `b - P (mpos 0)` of `S`
  (`TransData.diag`), hence in some row of `S'`. So every symbol other than `p` is followed
  by `p` in some row of `S'`.
* `diagonals` with `l = m`, the parts `B` = all symbols except `p` (`m` of them) and
  `C = {p}` (any equivalence `e : σ ≃ Fin m ⊕ Fin 1` with `e p = inr 0`), and `D b c` a row
  with the step `b → p`, gives a rotation system of `K_{m,m,1}` with
  `2 F = m (m + 1) + 2 m`.

`m + 1 ≡ 2 (mod 4)`, so this is White's genus (`isMin_of_tight`), and `isMin_add_rows` gives
every `l ≥ m`. (The whole chain was tested by machine for `m = 5, 9, …, 29`.)
-/

namespace WhiteGenus

private def n1Pn (h x : ℕ) : ℕ := if x < h then x else 3 * h - 1 - x

private def n1Mun (h x : ℕ) : ℕ :=
  if x + 3 ≤ h then h + 1 + x else if h + 1 ≤ x ∧ x + 2 ≤ 2 * h then x - h - 1 else x

private def n1Taun (h x : ℕ) : ℕ :=
  if x % 2 = 1 ∧ x + 3 ≤ h then h + 1 + x
  else if h + 1 ≤ x ∧ x + 2 ≤ 2 * h ∧ (x - h - 1) % 2 = 1 then x - h - 1 else x

private def n1L (h : ℕ) (f : ℕ → ℕ) (i : ZMod (2 * h)) : ZMod (2 * h) :=
  ((f i.val : ℕ) : ZMod (2 * h))

private lemma n1_val_cast {h y : ℕ} (hy : y < 2 * h) :
    ((y : ℕ) : ZMod (2 * h)).val = y := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]

private lemma n1_succ {h : ℕ} [NeZero (2 * h)] (i : ZMod (2 * h)) :
    i + 1 = ((i.val + 1 : ℕ) : ZMod (2 * h)) := by
  push_cast; rw [ZMod.natCast_zmod_val]

private lemma n1_self (h : ℕ) : ((2 * h : ℕ) : ZMod (2 * h)) = 0 :=
  ZMod.natCast_self _

private lemma n1L_val {h : ℕ} {f : ℕ → ℕ} (hf : ∀ x < 2 * h, f x < 2 * h) [NeZero (2 * h)]
    (i : ZMod (2 * h)) : (n1L h f i).val = f i.val :=
  n1_val_cast (hf _ (ZMod.val_lt i))

private lemma n1L_invol {h : ℕ} [NeZero (2 * h)] {f : ℕ → ℕ} (hf : ∀ x < 2 * h, f x < 2 * h)
    (hi : ∀ x < 2 * h, f (f x) = x) (i : ZMod (2 * h)) : n1L h f (n1L h f i) = i := by
  unfold n1L
  rw [n1_val_cast (hf _ (ZMod.val_lt i)), hi _ (ZMod.val_lt i), ZMod.natCast_zmod_val]

private lemma n1Pn_lt (h : ℕ) : ∀ x < 2 * h, n1Pn h x < 2 * h := by
  intro x hx; unfold n1Pn; split_ifs <;> omega

private lemma n1Pn_inv (h : ℕ) : ∀ x < 2 * h, n1Pn h (n1Pn h x) = x := by
  intro x hx; unfold n1Pn; split_ifs <;> omega

private lemma n1Mun_lt (h : ℕ) : ∀ x < 2 * h, n1Mun h x < 2 * h := by
  intro x hx; unfold n1Mun; split_ifs <;> omega

private lemma n1Mun_inv (h : ℕ) : ∀ x < 2 * h, n1Mun h (n1Mun h x) = x := by
  intro x hx; unfold n1Mun; split_ifs <;> omega

private lemma n1Taun_lt (h : ℕ) : ∀ x < 2 * h, n1Taun h x < 2 * h := by
  intro x hx; unfold n1Taun; split_ifs <;> omega

private lemma n1Taun_inv (h : ℕ) : ∀ x < 2 * h, n1Taun h (n1Taun h x) = x := by
  intro x hx; unfold n1Taun; split_ifs <;> omega

private lemma n1Taun_succ (h : ℕ) (he : h % 2 = 0) :
    ∀ x, x + 1 < 2 * h → n1Mun h (n1Taun h x) + 1 = n1Taun h (x + 1) := by
  intro x hx; unfold n1Mun n1Taun; split_ifs <;> omega

/-- The step size at a position, as a residue. -/
private def n1Step (h x : ℕ) : ZMod (2 * h) :=
  if x + 1 < h then 1 else if x + 1 = h then (h : ZMod (2 * h)) else if x + 1 < 2 * h then -1
  else (h : ZMod (2 * h))

private lemma n1_step (h : ℕ) [NeZero (2 * h)] (hh : 2 ≤ h) (i : ZMod (2 * h)) :
    n1L h (n1Pn h) (i + 1) - n1L h (n1Pn h) i = n1Step h i.val := by
  have hx := ZMod.val_lt i
  have hs := n1_self h
  push_cast at hs
  unfold n1L
  rw [n1_succ i]
  generalize i.val = x at hx ⊢
  rcases Nat.lt_or_ge (x + 1) (2 * h) with h1 | h1
  · rw [n1_val_cast h1]
    unfold n1Step
    split_ifs with c1 c2
    · rw [show n1Pn h (x + 1) = x + 1 by unfold n1Pn; split_ifs <;> omega,
        show n1Pn h x = x by unfold n1Pn; split_ifs <;> omega]
      push_cast <;> ring
    · rw [show n1Pn h (x + 1) = (h - 1) + h by unfold n1Pn; split_ifs <;> omega,
        show n1Pn h x = h - 1 by unfold n1Pn; split_ifs <;> omega]
      push_cast <;> ring
    · rw [show n1Pn h x = n1Pn h (x + 1) + 1 by unfold n1Pn; split_ifs <;> omega]
      push_cast <;> ring
  · have hx2 : x + 1 = 2 * h := by omega
    rw [hx2, show ((2 * h : ℕ) : ZMod (2 * h)).val = 0 by rw [ZMod.val_natCast, Nat.mod_self]]
    unfold n1Step
    split_ifs <;> try omega
    rw [show n1Pn h 0 = 0 by unfold n1Pn; split_ifs <;> omega,
      show n1Pn h x = h by unfold n1Pn; split_ifs <;> omega]
    push_cast
    linear_combination (-1 : ZMod (2 * h)) * hs

private lemma n1_hh (h : ℕ) : (h : ZMod (2 * h)) + h = 0 := by
  have hs := n1_self h
  push_cast at hs
  linear_combination hs


private def n1Mark (h : ℕ) (i : ZMod (2 * h)) : Option (Fin 2) :=
  if i.val = h - 2 then some 0 else if i.val = h then some 1 else none

private lemma n1Mark_none {h : ℕ} (hh : 2 ≤ h) {i : ZMod (2 * h)} :
    n1Mark h i = none ↔ (i.val ≠ h - 2 ∧ i.val ≠ h) := by
  unfold n1Mark; split_ifs <;> simp_all <;> omega

private lemma n1Mark_some {h : ℕ} (hh : 2 ≤ h) {i : ZMod (2 * h)} {c : Fin 2}
    (hc : n1Mark h i = some c) : i.val = h - 2 ∨ i.val = h := by
  unfold n1Mark at hc; split_ifs at hc <;> simp_all

private def n1Mposn (h c : ℕ) : ℕ := if c = 0 then h - 2 else h

private def n1Mpos (h : ℕ) (c : Fin 2) : ZMod (2 * h) := ((n1Mposn h c.val : ℕ) : ZMod (2 * h))

private lemma n1Mpos_val (h : ℕ) (hh : 2 ≤ h) (c : Fin 2) :
    (n1Mpos h c).val = n1Mposn h c.val := by
  apply n1_val_cast; unfold n1Mposn; split_ifs <;> omega

private def n1Data (h : ℕ) [NeZero (2 * h)] (hh : 2 ≤ h) (he : h % 2 = 0) : TransData (2 * h) 2 where
  P := n1L h (n1Pn h)
  pos := n1L h (n1Pn h)
  mark := n1Mark h
  mpos := n1Mpos h
  μ := n1L h (n1Mun h)
  cy := n1L h (n1Taun h)
  cyinv := n1L h (n1Taun h)
  P_pos b := n1L_invol (n1Pn_lt h) (n1Pn_inv h) b
  pos_P i := n1L_invol (n1Pn_lt h) (n1Pn_inv h) i
  mark_mpos c := by
    unfold n1Mark
    rw [n1Mpos_val h hh]
    fin_cases c <;> simp [n1Mposn] <;> omega
  mpos_mark i c hc := by
    have hv : (n1Mpos h c).val = i.val := by
      rw [n1Mpos_val h hh]
      unfold n1Mark at hc
      split_ifs at hc with h1 h2 <;> cases hc <;> simp [n1Mposn] <;> omega
    exact ZMod.val_injective _ hv
  μ_μ i := n1L_invol (n1Mun_lt h) (n1Mun_inv h) i
  μ_mark i c hc := by
    have hb := n1Mark_some hh hc
    apply ZMod.val_injective
    rw [n1L_val (n1Mun_lt h)]
    unfold n1Mun; split_ifs <;> omega
  μ_bare i hi := by
    rw [n1Mark_none hh] at hi
    have hx := ZMod.val_lt i
    refine ⟨?_, ?_⟩
    · rw [n1Mark_none hh, n1L_val (n1Mun_lt h)]
      unfold n1Mun; split_ifs <;> omega
    · rw [n1_step h hh, n1_step h hh, n1L_val (n1Mun_lt h)]
      unfold n1Step n1Mun
      split_ifs <;> first | omega | simp | exact n1_hh h
  cy_cyinv i := n1L_invol (n1Taun_lt h) (n1Taun_inv h) i
  cy_succ j := by
    have hx := ZMod.val_lt j
    unfold n1L
    rw [n1_val_cast (n1Taun_lt h _ hx), n1_succ j]
    rw [n1_succ (((n1Mun h (n1Taun h j.val)) : ℕ) : ZMod (2 * h)),
      n1_val_cast (n1Mun_lt h _ (n1Taun_lt h _ hx))]
    generalize j.val = x at hx ⊢
    rcases Nat.lt_or_ge (x + 1) (2 * h) with h1 | h1
    · rw [n1_val_cast h1, n1Taun_succ h he x h1]
    · have hx2 : x + 1 = 2 * h := by omega
      rw [hx2, show ((2 * h : ℕ) : ZMod (2 * h)).val = 0 by
          rw [ZMod.val_natCast, Nat.mod_self],
        show n1Mun h (n1Taun h x) + 1 = 2 * h by
          unfold n1Mun n1Taun; split_ifs <;> omega,
        show n1Taun h 0 = 0 by simp [n1Taun], n1_self]
      simp
  unit c := by
    rw [n1_step h hh, n1Mpos_val h hh]
    fin_cases c
    · show IsUnit (n1Step h (n1Mposn h 0))
      rw [show n1Mposn h 0 = h - 2 from rfl]
      unfold n1Step
      rw [if_pos (by omega)]; exact isUnit_one
    · show IsUnit (n1Step h (n1Mposn h 1))
      rw [show n1Mposn h 1 = h from rfl]
      unfold n1Step
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact isUnit_one.neg

private lemma n1_Pc (h : ℕ) {x : ℕ} (hx : x < 2 * h) :
    n1L h (n1Pn h) (x : ZMod (2 * h)) = (n1Pn h x : ZMod (2 * h)) := by
  unfold n1L; rw [n1_val_cast hx]

private lemma n1_three (h : ℕ) [NeZero (2 * h)] (hh : 2 ≤ h) (he : h % 2 = 0) :
    ((n1Data h hh he).sys.a 0)^[3] (Sum.inr 0) = Sum.inr 1 := by
  set T := n1Data h hh he with hT
  have e1 : T.sys.a 0 (Sum.inr 0) = Sum.inl ((h - 1 : ℕ) : ZMod (2 * h)) := by
    show Sum.inl (n1L h (n1Pn h) (n1Mpos h 0 + 1) + 0) = _
    rw [add_zero, show n1Mpos h 0 + 1 = ((h - 1 : ℕ) : ZMod (2 * h)) by
      unfold n1Mpos
      rw [show n1Mposn h ((0 : Fin 2).val) = h - 2 from rfl, show h - 1 = (h - 2) + 1 by omega]
      push_cast; ring, n1_Pc h (by omega)]
    congr 2; unfold n1Pn; rw [if_pos (by omega)]
  have e2 : T.sys.a 0 (Sum.inl ((h - 1 : ℕ) : ZMod (2 * h))) =
      Sum.inl ((2 * h - 1 : ℕ) : ZMod (2 * h)) := by
    have hp : T.pos (((h - 1 : ℕ) : ZMod (2 * h)) - 0) = ((h - 1 : ℕ) : ZMod (2 * h)) := by
      show n1L h (n1Pn h) _ = _
      rw [sub_zero, n1_Pc h (by omega)]
      congr 1; unfold n1Pn; rw [if_pos (by omega)]
    have hm : T.mark (T.pos (((h - 1 : ℕ) : ZMod (2 * h)) - 0)) = none := by
      rw [hp]; show n1Mark h _ = none
      rw [n1Mark_none hh, n1_val_cast (by omega)]; omega
    simp only [TransData.sys, hm]
    rw [hp, add_zero]
    show Sum.inl (n1L h (n1Pn h) _) = _
    rw [show ((h - 1 : ℕ) : ZMod (2 * h)) + 1 = ((h : ℕ) : ZMod (2 * h)) by
      rw [← Nat.cast_succ]; congr 1; omega, n1_Pc h (by omega)]
    congr 2; unfold n1Pn; rw [if_neg (by omega)]; omega
  have e3 : T.sys.a 0 (Sum.inl ((2 * h - 1 : ℕ) : ZMod (2 * h))) = Sum.inr 1 := by
    have hp : T.pos (((2 * h - 1 : ℕ) : ZMod (2 * h)) - 0) = ((h : ℕ) : ZMod (2 * h)) := by
      show n1L h (n1Pn h) _ = _
      rw [sub_zero, n1_Pc h (by omega)]
      congr 1; unfold n1Pn; rw [if_neg (by omega)]; omega
    have hm : T.mark (T.pos (((2 * h - 1 : ℕ) : ZMod (2 * h)) - 0)) = some 1 := by
      rw [hp]; show n1Mark h _ = some 1
      unfold n1Mark
      rw [n1_val_cast (by omega), if_neg (by omega), if_pos rfl]
    simp only [TransData.sys, hm]
  show T.sys.a 0 (T.sys.a 0 (T.sys.a 0 (Sum.inr 0))) = _
  rw [e1, e2, e3]

private lemma n1_main (h : ℕ) [NeZero (2 * h)] (hh : 2 ≤ h) (he : h % 2 = 0) :
    ∃ R : Rot (2 * h + 1) (2 * h + 1) 1,
      2 * R.faces = (2 * h + 1) * ((2 * h + 1) + 1) + 2 * ((2 * h + 1) * 1) := by
  classical
  set T := n1Data h hh he with hT
  have hcard : Fintype.card (ZMod (2 * h) ⊕ Fin 2) % 4 = 2 := by
    rw [Fintype.card_sum, ZMod.card, Fintype.card_fin]; omega
  obtain ⟨S', hS', hold, hnew⟩ := Sys.addRow T.sys T.good hcard 0 (Sum.inr 0)
  rw [n1_three h hh he] at hnew
  have hreach : ∀ u : ZMod (2 * h) ⊕ Fin 2, u ≠ Sum.inr 0 → ∃ r', S'.a r' u = Sum.inr 0 := by
    intro u hu
    rcases u with b | c
    · obtain ⟨r', hr'⟩ := hold (b - T.P (T.mpos 0)) (Sum.inl b)
      exact ⟨r', hr'.trans (T.diag b 0)⟩
    · have hc : c = 1 := by
        fin_cases c
        · exact absurd rfl hu
        · rfl
      subst hc
      exact hnew
  have hc1 : Fintype.card (ZMod (2 * h) ⊕ Fin 2) = Fintype.card (Fin (2 * h + 1) ⊕ Fin 1) := by
    simp only [Fintype.card_sum, ZMod.card, Fintype.card_fin]
  let e1 := Fintype.equivOfCardEq hc1
  let e := e1.trans (Equiv.swap (e1 (Sum.inr 0)) (Sum.inr 0))
  have he0 : e (Sum.inr 0) = Sum.inr 0 := by simp [e]
  have hne : ∀ b, e.symm (Sum.inl b) ≠ Sum.inr 0 := by
    intro b hb
    have := congrArg e hb
    rw [Equiv.apply_symm_apply, he0] at this
    cases this
  have hC : ∀ c : Fin 1, e.symm (Sum.inr c) = Sum.inr 0 := by
    intro c; rw [Subsingleton.elim c 0, ← he0, Equiv.symm_apply_apply]
  refine diagonals (by omega) (by omega) (by omega)
    (by simp only [Fintype.card_option, ZMod.card]) S' hS' e
    (fun b _ => Classical.choose (hreach _ (hne b))) ?_
  intro b c
  rw [hC]
  exact Classical.choose_spec (hreach _ (hne b))

private def n1Tri : Sys Unit (Fin (1 + 1)) where
  a _ u := u + 1
  mate _ _ := ()

private lemma n1Tri_good : n1Tri.Good := by
  refine ⟨fun _ u v => ?_, fun _ _ _ => ⟨0, rfl⟩, fun _ v => ⟨rfl, ?_⟩⟩
  · by_cases huv : u = v
    · exact ⟨0, huv⟩
    · refine ⟨1, ?_⟩
      show u + 1 = v
      revert u v; decide
  · show v + 1 + 1 = v
    revert v; decide


/-- `K_{m,m,1}` for `m ≡ 1 (mod 4)`, `m ≥ 5`: a rotation system with `m (m + 1) / 2 + m`
faces. -/
theorem n1_base (m : ℕ) (hm : m % 4 = 1) (hm5 : 5 ≤ m) :
    ∃ R : Rot m m 1, 2 * R.faces = m * (m + 1) + 2 * (m * 1) := by
  obtain ⟨h, rfl⟩ : ∃ h, m = 2 * h + 1 := ⟨m / 2, by omega⟩
  have hh : 2 ≤ h := by omega
  have he : h % 2 = 0 := by omega
  haveI : NeZero (2 * h) := ⟨by omega⟩
  exact n1_main h hh he

/-- The triangle `K_{1,1,1}` has two faces. (For instance by `diagonals` applied to the row
system with one row and two symbols, or directly.) -/
theorem n1_one : ∃ R : Rot 1 1 1, 2 * R.faces = 1 * (1 + 1) + 2 * (1 * 1) := by
  refine diagonals (l := 1) (m := 1) (n := 1) le_rfl le_rfl le_rfl rfl n1Tri n1Tri_good
    finSumFinEquiv.symm (fun _ _ => ()) ?_
  decide

/-- White's value is reached for `l ≥ m`, `n = 1`, `m ≡ 1 (mod 4)`. -/
theorem isMin_n1 (l m : ℕ) (hml : m ≤ l) (hm : m % 4 = 1) : ∃ R : Rot l m 1, IsMin R := by
  have hbase : ∃ R : Rot m m 1, 2 * R.faces = m * (m + 1) + 2 * (m * 1) := by
    rcases Nat.lt_or_ge m 5 with h | h
    · obtain rfl : m = 1 := by omega
      exact n1_one
    · exact n1_base m hm h
  obtain ⟨R, hR⟩ := hbase
  have hs : (m + 1) % 4 = 2 := by omega
  have h4 : ((m - 2) * (m + 1 - 2)) % 4 = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, m + 1 - 2 = 4 * a := ⟨(m + 1 - 2) / 4, by omega⟩
    rw [ha, Nat.mul_left_comm, Nat.mul_mod_right]
  have hmin : IsMin R := isMin_of_tight le_rfl (by omega) le_rfl R h4 hR
  obtain ⟨j, rfl⟩ : ∃ j, l = m + j := ⟨l - m, by omega⟩
  exact isMin_add_rows le_rfl (by omega) le_rfl hs R hmin j

end WhiteGenus
