import Mathlib.Data.ZMod.Basic
import conjectures.white_genus.Diag

/-!
# Translated row systems with movable marks (PROOF.md, section 3)

A variant of `TransData` (`Trans.lean`) and `TransPre` (`TransPre.lean`). Rows and residues
are `ZMod M`; `P i` is the residue at position `i` of the base list, `pos` the inverse map,
row `r` is the list `P + r`, and the step at position `i` goes from `P i + r` to
`P (i + 1) + r`.

New: the *kind* of the step at position `i` depends also on the residue `x` at which the step
starts: it is the *effective position* `eff x i`. For every `x`, `eff x` is a permutation of
the positions (`effinv x` its inverse) that preserves the step sizes (`eff_step`). The marks
and the pairing live on the effective positions: `mark e = some c` means that a step of kind
`e` carries the mark `c` (the symbol `c` of the third part is inserted in it), `mpos c` is
the kind of the mark `c`, the other kinds are bare, and the involution `μ` pairs each bare
kind with a bare kind of the opposite step size and fixes the marked kinds.

For the rows to be lists in which every mark occurs once, the map
`i ↦ eff (P i + r) i` (the kinds of the steps of row `r`) must be a bijection for every row
`r`; `rowinv r` is its inverse (`rowinv_eff`, `eff_rowinv`).

So in row `r`, with `i = pos (b - r)` the position of the residue `b` and `e = eff b i`:

* `a r b = c` if `mark e = some c`, and `P (i + 1) + r` if `e` is bare;
  `a r c = P (i + 1) + r` for `i = rowinv r (mpos c)`;
* a bare step `u → u + d` of kind `e` is paired with the reverse step `u + d → u` of kind
  `μ e` (it has the step size `- d`), which lies in the row where `u + d` has the position
  `effinv (u + d) (μ e)`. Hence, with `u = P (i - 1) + r` the residue before `b` in row `r`:
  `mate r b = b - P (effinv b (μ (eff u (i - 1))))`
  (if the kind `eff u (i - 1)` is marked, `μ` fixes it and the formula gives the row where
  `b` is immediately followed by the same mark);
* a marked step `u → c → u + d` of row `r` (`d = P (mpos c + 1) - P (mpos c)`, the same for
  all rows by `eff_step`) is followed around `c` by the step `u - d → c → u`: with
  `w = u - d`, `mate r c = w - P (effinv w (mpos c))`.

## Proofs (all checked by hand; the system was tested by machine on the instance of
`GapData.lean` for `m = 11, …, 41`)

Write `d i = P (i + 1) - P i`.

`acyc`: from the residue at position `i` of row `r` one reaches the residue at position
`i + 1` in one step (bare kind) or two (through the mark; `a r c` uses
`rowinv r (eff (P i + r) i) = i`). The mark `c` is reached from the residue at position
`rowinv r (mpos c)` (`eff_rowinv`). As in `TransPre.acyc`.

`quad` at a residue `b` in row `r`: `i = pos (b - r)`, `u = P (i - 1) + r`, `e = eff u (i-1)`,
`j = effinv b (μ e)`, `t = mate r b = b - P j`; the position of `b` in row `t` is `j` and its
kind there is `eff b j = μ e`. Note `d (i - 1) = d e` (`eff_step`), so `u = b - d e`.
- `e` marked by `c`: `μ e = e`, so `a t b = c`. `rowinv t (mpos c) = j` (as
  `eff (P j + t) j = eff b j = e = mpos c`, `rowinv_eff`), so
  `mate t c = w - P (effinv w e)` with `w = P j + t - d e = b - d e = u`, and
  `effinv u e = i - 1`, so `mate t c = u - P (i - 1) = r`. And `a r c = P (i' + 1) + r` with
  `i' = rowinv r e = i - 1`: it is `P i + r = b`.
- `e` bare: `μ e` is bare, `a t b = P (j + 1) + t = b + d j = b + d (μ e) = b - d e = u`.
  The position of `u` in row `t` is `j + 1`, the residue before it is `b` at position `j`
  with kind `μ e`, so `mate t u = u - P (effinv u (μ (μ e))) = u - P (effinv u e) =
  u - P (i - 1) = r`. And `a r u`: position `i - 1`, kind `e` bare, so it is `P i + r = b`.

`quad` at a mark `c` in row `r`: `i = rowinv r (mpos c)`, `u = P i + r` (so `eff u i =
mpos c`), `d = d (mpos c) = d i`, `w = u - d`, `j = effinv w (mpos c)`, `t = mate r c =
w - P j`. `rowinv t (mpos c) = j` (as `eff (P j + t) j = eff w j = mpos c`), so
`a t c = P (j + 1) + t = w + d j = w + d (mpos c) = u`. The position of `u` in row `t` is
`j + 1`, the residue before it is `w` at position `j` with the marked kind `mpos c`, so
`mate t u = u - P (effinv u (μ (mpos c))) = u - P (effinv u (mpos c)) = u - P i = r`. And
`a r u`: position `i`, kind `eff u i = mpos c`, so it is `c`.

`mcyc_inr`: let `φ x = x - P (effinv x (mpos c))` (the row in which the mark `c` comes
immediately after the residue `x`). Every row is `φ u` with `u = P (rowinv r (mpos c)) + r`,
and `mate (φ u) c = φ (u - d)`, `d = d (mpos c)` a unit; so `mate^[k] (φ u) = φ (u - k d)`
and every row is reached.

`diag`: in the row `b - P (effinv b (mpos c))` the position of `b` is `effinv b (mpos c)`,
its kind is `mpos c`.

Around a residue `b`: the rows are `b - P i` (`i` the position of `b`), and
`mate (b - P i) b = b - P (G b i)` (`mate_pos`; `pos (b - (b - P i)) = i` and
`P (i - 1) + (b - P i) = b - (P i - P (i - 1))`), hence `mate_iter`. The map
`fun x => mate x (inl b)` is injective by `quad` (if `mate r v = mate r' v = t` then
`r = mate t (a t v) = r'`), so on the finite set of rows every row is periodic: if `r`
reaches `r₀` then `r₀` reaches `r`. This gives `mcyc_inl` (every position reaches `i₀` under
`G b`, so every row reaches the row `b - P i₀`, which reaches every row) and `split_inl`
(two classes of positions, `A` and its complement, each preserved by `G b`).

`pred_inl`: the bare case of `quad`.
-/

open Function

namespace WhiteGenus

/-- The data of a translated row system on `ZMod M` with `n` movable marks. -/
structure TransVar (M n : ℕ) where
  P : ZMod M → ZMod M
  pos : ZMod M → ZMod M
  mark : ZMod M → Option (Fin n)
  mpos : Fin n → ZMod M
  μ : ZMod M → ZMod M
  eff : ZMod M → ZMod M → ZMod M
  effinv : ZMod M → ZMod M → ZMod M
  rowinv : ZMod M → ZMod M → ZMod M
  P_pos : ∀ b, P (pos b) = b
  pos_P : ∀ i, pos (P i) = i
  mark_mpos : ∀ c, mark (mpos c) = some c
  mpos_mark : ∀ i c, mark i = some c → mpos c = i
  μ_μ : ∀ i, μ (μ i) = i
  μ_mark : ∀ i c, mark i = some c → μ i = i
  μ_bare : ∀ i, mark i = none →
    mark (μ i) = none ∧ (P (μ i + 1) - P (μ i)) + (P (i + 1) - P i) = 0
  eff_effinv : ∀ x e, eff x (effinv x e) = e
  effinv_eff : ∀ x i, effinv x (eff x i) = i
  eff_step : ∀ x i, P (eff x i + 1) - P (eff x i) = P (i + 1) - P i
  rowinv_eff : ∀ r i, rowinv r (eff (P i + r) i) = i
  eff_rowinv : ∀ r e, eff (P (rowinv r e) + r) (rowinv r e) = e
  unit : ∀ c, IsUnit (P (mpos c + 1) - P (mpos c))

/-- The row system: rows `ZMod M`, symbols the residues and the marks. -/
def TransVar.sys {M n : ℕ} (T : TransVar M n) : Sys (ZMod M) (ZMod M ⊕ Fin n) where
  a r v :=
    match v with
    | Sum.inl b =>
        (match T.mark (T.eff b (T.pos (b - r))) with
          | some c => Sum.inr c
          | none => Sum.inl (T.P (T.pos (b - r) + 1) + r))
    | Sum.inr c => Sum.inl (T.P (T.rowinv r (T.mpos c) + 1) + r)
  mate r v :=
    match v with
    | Sum.inl b =>
        b - T.P (T.effinv b (T.μ (T.eff (T.P (T.pos (b - r) - 1) + r) (T.pos (b - r) - 1))))
    | Sum.inr c =>
        (T.P (T.rowinv r (T.mpos c)) + r - (T.P (T.mpos c + 1) - T.P (T.mpos c))) -
          T.P (T.effinv
            (T.P (T.rowinv r (T.mpos c)) + r - (T.P (T.mpos c + 1) - T.P (T.mpos c)))
            (T.mpos c))

/-- The rows around a residue `b`, in positions: the row in which `b` has position `i` is
followed by the row in which `b` has position `G b i`. -/
def TransVar.G {M n : ℕ} (T : TransVar M n) (b i : ZMod M) : ZMod M :=
  T.effinv b (T.μ (T.eff (b - (T.P i - T.P (i - 1))) (i - 1)))

variable {M n : ℕ} (T : TransVar M n)

theorem TransVar.a_some {r b : ZMod M} {c : Fin n}
    (h : T.mark (T.eff b (T.pos (b - r))) = some c) :
    T.sys.a r (Sum.inl b) = Sum.inr c := by
  simp only [TransVar.sys, h]

theorem TransVar.a_none {r b : ZMod M} (h : T.mark (T.eff b (T.pos (b - r))) = none) :
    T.sys.a r (Sum.inl b) = Sum.inl (T.P (T.pos (b - r) + 1) + r) := by
  simp only [TransVar.sys, h]

theorem TransVar.a_inr (r : ZMod M) (c : Fin n) :
    T.sys.a r (Sum.inr c) = Sum.inl (T.P (T.rowinv r (T.mpos c) + 1) + r) := by
  rfl

/-- If the step at position `i` of row `r` has the kind of the mark `c`, the symbol after `c`
in row `r` is the residue at position `i + 1`. -/
theorem TransVar.a_inr' {r i : ZMod M} {c : Fin n} (h : T.eff (T.P i + r) i = T.mpos c) :
    T.sys.a r (Sum.inr c) = Sum.inl (T.P (i + 1) + r) := by
  rw [T.a_inr, ← h, T.rowinv_eff]

theorem TransVar.mate_inl (r b : ZMod M) :
    T.sys.mate r (Sum.inl b) =
      b - T.P (T.effinv b (T.μ (T.eff (T.P (T.pos (b - r) - 1) + r) (T.pos (b - r) - 1)))) := by
  rfl

private theorem tv_mate_inr (r : ZMod M) (c : Fin n) :
    T.sys.mate r (Sum.inr c) =
        (T.P (T.rowinv r (T.mpos c)) + r - (T.P (T.mpos c + 1) - T.P (T.mpos c))) -
          T.P (T.effinv
            (T.P (T.rowinv r (T.mpos c)) + r - (T.P (T.mpos c + 1) - T.P (T.mpos c)))
            (T.mpos c)) := rfl

private theorem tv_reach_trans {α : Type} {f : α → α} {x y z : α}
    (h1 : ∃ i : ℕ, f^[i] x = y) (h2 : ∃ i : ℕ, f^[i] y = z) : ∃ i : ℕ, f^[i] x = z := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

/-- For an injective map on a finite type, reachability is symmetric. -/
private theorem tv_back {α : Type} [Finite α] {f : α → α} (hf : Injective f) {x y : α}
    (h : ∃ k : ℕ, f^[k] x = y) : ∃ k : ℕ, f^[k] y = x := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨p, hp0, hpx⟩ := Function.mem_periodicPts.mp (hf.mem_periodicPts x)
  refine ⟨p * k - k, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hp0)]
  exact (hpx.mul_const k).eq

private theorem tv_res (x r : ZMod M) : T.P (T.pos (x - r)) + r = x := by
  rw [T.P_pos, sub_add_cancel]

private theorem tv_step (r i : ZMod M) :
    ∃ k : ℕ, (T.sys.a r)^[k] (Sum.inl (T.P i + r)) = Sum.inl (T.P (i + 1) + r) := by
  have hp : T.pos (T.P i + r - r) = i := by rw [add_sub_cancel_right, T.pos_P]
  cases hm : T.mark (T.eff (T.P i + r) i) with
  | none =>
    refine ⟨1, ?_⟩
    rw [Function.iterate_one, T.a_none (by rw [hp]; exact hm), hp]
  | some c =>
    refine ⟨2, ?_⟩
    have hc := T.mpos_mark _ c hm
    show T.sys.a r (T.sys.a r _) = _
    rw [T.a_some (by rw [hp]; exact hm), T.a_inr' hc.symm]

private theorem tv_steps (r i : ZMod M) (k : ℕ) :
    ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl (T.P i + r)) = Sum.inl (T.P (i + k) + r) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    refine tv_reach_trans ih ?_
    have := tv_step T r (i + k)
    rw [Nat.cast_succ, ← add_assoc]
    exact this

private theorem tv_inl_inl [NeZero M] (r x y : ZMod M) :
    ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl x) = Sum.inl y := by
  have h := tv_steps T r (T.pos (x - r)) (T.pos (y - r) - T.pos (x - r)).val
  rw [ZMod.natCast_zmod_val,
    show T.pos (x - r) + (T.pos (y - r) - T.pos (x - r)) = T.pos (y - r) by ring,
    tv_res, tv_res] at h
  exact h

theorem TransVar.acyc [NeZero M] (r : ZMod M) (u v : ZMod M ⊕ Fin n) :
    ∃ i : ℕ, (T.sys.a r)^[i] u = v := by
  have toL : ∃ x, ∃ s : ℕ, (T.sys.a r)^[s] u = Sum.inl x := by
    cases u with
    | inl x => exact ⟨x, 0, rfl⟩
    | inr c => exact ⟨_, 1, by rw [Function.iterate_one, T.a_inr]⟩
  have fromL : ∃ y, ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl y) = v := by
    cases v with
    | inl y => exact ⟨y, 0, rfl⟩
    | inr c =>
      refine ⟨T.P (T.rowinv r (T.mpos c)) + r, 1, ?_⟩
      rw [Function.iterate_one]
      apply T.a_some
      rw [add_sub_cancel_right, T.pos_P, T.eff_rowinv, T.mark_mpos]
  obtain ⟨x, hx⟩ := toL
  obtain ⟨y, hy⟩ := fromL
  exact tv_reach_trans hx (tv_reach_trans (tv_inl_inl T r x y) hy)

/-- The row in which the mark `c` comes immediately after `x` is `x - P (effinv x (mpos c))`;
the next row around `c` is the one for `x - d`. -/
private theorem tv_phi (c : Fin n) (x : ZMod M) :
    T.sys.mate (x - T.P (T.effinv x (T.mpos c))) (Sum.inr c) =
      (x - (T.P (T.mpos c + 1) - T.P (T.mpos c))) -
        T.P (T.effinv (x - (T.P (T.mpos c + 1) - T.P (T.mpos c))) (T.mpos c)) := by
  have hrow : T.rowinv (x - T.P (T.effinv x (T.mpos c))) (T.mpos c) = T.effinv x (T.mpos c) := by
    have := T.rowinv_eff (x - T.P (T.effinv x (T.mpos c))) (T.effinv x (T.mpos c))
    rw [add_sub_cancel, T.eff_effinv] at this
    exact this
  rw [tv_mate_inr, hrow, add_sub_cancel]

private theorem tv_phi_surj (c : Fin n) (r : ZMod M) :
    ∃ x, x - T.P (T.effinv x (T.mpos c)) = r := by
  refine ⟨T.P (T.rowinv r (T.mpos c)) + r, ?_⟩
  have h := T.eff_rowinv r (T.mpos c)
  generalize T.rowinv r (T.mpos c) = i at h ⊢
  rw [← h, T.effinv_eff, add_sub_cancel_left]

theorem TransVar.mcyc_inr [NeZero M] (c : Fin n) (r t : ZMod M) :
    ∃ i : ℕ, (fun x => T.sys.mate x (Sum.inr c))^[i] r = t := by
  have hit : ∀ (k : ℕ) x, (fun x => T.sys.mate x (Sum.inr c))^[k]
      (x - T.P (T.effinv x (T.mpos c))) =
      (x - k * (T.P (T.mpos c + 1) - T.P (T.mpos c))) -
        T.P (T.effinv (x - k * (T.P (T.mpos c + 1) - T.P (T.mpos c))) (T.mpos c)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      show T.sys.mate _ _ = _
      rw [tv_phi, show x - (k : ZMod M) * (T.P (T.mpos c + 1) - T.P (T.mpos c)) -
        (T.P (T.mpos c + 1) - T.P (T.mpos c)) =
        x - ((k + 1 : ℕ) : ZMod M) * (T.P (T.mpos c + 1) - T.P (T.mpos c)) by push_cast; ring]
  obtain ⟨x, rfl⟩ := tv_phi_surj T c r
  obtain ⟨y, rfl⟩ := tv_phi_surj T c t
  obtain ⟨u, hu⟩ := T.unit c
  refine ⟨((x - y) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)).val, ?_⟩
  rw [hit, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one, sub_sub_cancel]

private theorem tv_quad_inl (r b : ZMod M) :
    T.sys.mate (T.sys.mate r (Sum.inl b)) (T.sys.a (T.sys.mate r (Sum.inl b)) (Sum.inl b)) = r ∧
    T.sys.a r (T.sys.a (T.sys.mate r (Sum.inl b)) (Sum.inl b)) = Sum.inl b := by
  rw [TransVar.mate_inl]
  obtain ⟨i, rfl⟩ : ∃ i, b = T.P i + r := ⟨T.pos (b - r), (tv_res T b r).symm⟩
  have hi : T.pos (T.P i + r - r) = i := by rw [add_sub_cancel_right, T.pos_P]
  rw [hi]
  have hstep := T.eff_step (T.P (i - 1) + r) (i - 1)
  rw [sub_add_cancel] at hstep
  have hinv := T.effinv_eff (T.P (i - 1) + r) (i - 1)
  generalize he : T.eff (T.P (i - 1) + r) (i - 1) = e at hstep hinv ⊢
  have hj := T.eff_effinv (T.P i + r) (T.μ e)
  generalize T.effinv (T.P i + r) (T.μ e) = j at hj ⊢
  have hpj : T.pos (T.P i + r - (T.P i + r - T.P j)) = j := by rw [sub_sub_cancel, T.pos_P]
  have hbj : T.P j + (T.P i + r - T.P j) = T.P i + r := by ring
  have hdj := T.eff_step (T.P i + r) j
  rw [hj] at hdj
  cases hm : T.mark e with
  | some c =>
    have hμ : T.μ e = e := T.μ_mark e c hm
    rw [hμ] at hj hdj
    have hc : T.mpos c = e := T.mpos_mark e c hm
    rw [T.a_some (by rw [hpj, hj]; exact hm)]
    constructor
    · have hrow : T.rowinv (T.P i + r - T.P j) (T.mpos c) = j := by
        have := T.rowinv_eff (T.P i + r - T.P j) j
        rw [hbj, hj, ← hc] at this
        exact this
      rw [tv_mate_inr, hrow, hbj, hc, hstep,
        show T.P i + r - (T.P i - T.P (i - 1)) = T.P (i - 1) + r by ring, hinv,
        add_sub_cancel_left]
    · rw [T.a_inr' (he.trans hc.symm), sub_add_cancel]
  | none =>
    have hb := T.μ_bare e hm
    have hμμ := T.μ_μ e
    rw [T.a_none (by rw [hpj, hj]; exact hb.1), hpj]
    have hw : T.P (j + 1) + (T.P i + r - T.P j) = T.P (i - 1) + r := by
      linear_combination hb.2 - hdj - hstep
    rw [hw]
    constructor
    · have hpw : T.pos (T.P (i - 1) + r - (T.P i + r - T.P j)) = j + 1 := by
        rw [← hw, add_sub_cancel_right, T.pos_P]
      rw [TransVar.mate_inl, hpw, add_sub_cancel_right, hbj, hj, hμμ, hinv, add_sub_cancel_left]
    · rw [T.a_none (by rw [add_sub_cancel_right, T.pos_P, he]; exact hm),
        add_sub_cancel_right, T.pos_P, sub_add_cancel]

private theorem tv_quad_inr (r : ZMod M) (c : Fin n) :
    T.sys.mate (T.sys.mate r (Sum.inr c)) (T.sys.a (T.sys.mate r (Sum.inr c)) (Sum.inr c)) = r ∧
    T.sys.a r (T.sys.a (T.sys.mate r (Sum.inr c)) (Sum.inr c)) = Sum.inr c := by
  obtain ⟨x, rfl⟩ := tv_phi_surj T c r
  rw [tv_phi]
  generalize hD : T.P (T.mpos c + 1) - T.P (T.mpos c) = D
  have hk := T.eff_effinv (x - D) (T.mpos c)
  have hdk := T.eff_step (x - D) (T.effinv (x - D) (T.mpos c))
  generalize T.effinv (x - D) (T.mpos c) = k at hk hdk ⊢
  rw [hk, hD] at hdk
  have hkt : T.P k + (x - D - T.P k) = x - D := by ring
  have hat : T.sys.a (x - D - T.P k) (Sum.inr c) = Sum.inl x := by
    rw [T.a_inr' (by rw [hkt, hk])]
    congr 1
    linear_combination -hdk
  rw [hat]
  have hx := T.eff_effinv x (T.mpos c)
  constructor
  · have hpx : T.pos (x - (x - D - T.P k)) = k + 1 := by
      rw [show x - (x - D - T.P k) = T.P (k + 1) by linear_combination hdk, T.pos_P]
    rw [TransVar.mate_inl, hpx, add_sub_cancel_right, hkt, hk,
      T.μ_mark _ c (T.mark_mpos c)]
  · apply T.a_some
    rw [sub_sub_cancel, T.pos_P, hx, T.mark_mpos]

theorem TransVar.quad (r : ZMod M) (v : ZMod M ⊕ Fin n) :
    T.sys.mate (T.sys.mate r v) (T.sys.a (T.sys.mate r v) v) = r ∧
      T.sys.a r (T.sys.a (T.sys.mate r v) v) = v := by
  cases v with
  | inl b => exact tv_quad_inl T r b
  | inr c => exact tv_quad_inr T r c

/-- In the row `b - P (effinv b (mpos c))` the mark `c` comes immediately after `b`. -/
theorem TransVar.diag (b : ZMod M) (c : Fin n) :
    T.sys.a (b - T.P (T.effinv b (T.mpos c))) (Sum.inl b) = Sum.inr c := by
  apply T.a_some
  rw [sub_sub_cancel, T.pos_P, T.eff_effinv, T.mark_mpos]

theorem TransVar.mate_pos (b i : ZMod M) :
    T.sys.mate (b - T.P i) (Sum.inl b) = b - T.P (T.G b i) := by
  rw [TransVar.mate_inl, sub_sub_cancel, T.pos_P,
    show T.P (i - 1) + (b - T.P i) = b - (T.P i - T.P (i - 1)) by ring]
  rfl

theorem TransVar.mate_iter (b i : ZMod M) (k : ℕ) :
    (fun x => T.sys.mate x (Sum.inl b))^[k] (b - T.P i) = b - T.P ((T.G b)^[k] i) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact T.mate_pos b _

private theorem tv_inj (v : ZMod M ⊕ Fin n) : Injective (fun x => T.sys.mate x v) := by
  intro r r' h
  have h1 := (T.quad r v).1
  have h2 := (T.quad r' v).1
  simp only at h
  rw [h] at h1
  exact h1.symm.trans h2

private theorem tv_row_reach (b s i : ZMod M) (k : ℕ) (hk : (T.G b)^[k] (T.pos (b - s)) = i) :
    (fun x => T.sys.mate x (Sum.inl b))^[k] s = b - T.P i := by
  have := T.mate_iter b (T.pos (b - s)) k
  rw [T.P_pos, sub_sub_cancel, hk] at this
  exact this

/-- If every position reaches the position `i₀` under `G b`, the rows around the residue `b`
form one cycle. -/
theorem TransVar.mcyc_inl [NeZero M] (b i₀ : ZMod M)
    (h : ∀ i, ∃ k : ℕ, (T.G b)^[k] i = i₀) (r t : ZMod M) :
    ∃ k : ℕ, (fun x => T.sys.mate x (Sum.inl b))^[k] r = t := by
  have hreach : ∀ s, ∃ k : ℕ, (fun x => T.sys.mate x (Sum.inl b))^[k] s = b - T.P i₀ :=
    fun s => by
      obtain ⟨k, hk⟩ := h (T.pos (b - s))
      exact ⟨k, tv_row_reach T b s i₀ k hk⟩
  exact tv_reach_trans (hreach r) (tv_back (tv_inj T _) (hreach t))

/-- If the positions fall into two classes (`A` and its complement), each preserved by `G b`,
with every position of `A` reaching `i₁` and every other position reaching `i₂`, then the
rows around the residue `b` form two cycles: the one of the row `b - P i₁` and the one of the
row `b - P i₂`. -/
theorem TransVar.split_inl [NeZero M] (b i₁ i₂ : ZMod M) (A : ZMod M → Prop)
    (h1 : A i₁) (h2 : ¬ A i₂) (hA : ∀ i, A (T.G b i) ↔ A i)
    (hr1 : ∀ i, A i → ∃ k : ℕ, (T.G b)^[k] i = i₁)
    (hr2 : ∀ i, ¬ A i → ∃ k : ℕ, (T.G b)^[k] i = i₂) :
    (∀ r, (∃ k : ℕ, (fun x => T.sys.mate x (Sum.inl b))^[k] (b - T.P i₁) = r) ∨
      (∃ k : ℕ, (fun x => T.sys.mate x (Sum.inl b))^[k] (b - T.P i₂) = r)) ∧
    (∀ k : ℕ, (fun x => T.sys.mate x (Sum.inl b))^[k] (b - T.P i₁) ≠ b - T.P i₂) ∧
    (∀ i, ¬ A i →
      ∃ k : ℕ, (fun x => T.sys.mate x (Sum.inl b))^[k] (b - T.P i₂) = b - T.P i) := by
  have hAit : ∀ (k : ℕ) i, A ((T.G b)^[k] i) ↔ A i := by
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih => intro i; rw [Function.iterate_succ_apply', hA, ih]
  refine ⟨fun r => ?_, fun k hk => ?_, fun i hi => ?_⟩
  · by_cases hAr : A (T.pos (b - r))
    · left
      obtain ⟨k, hk⟩ := hr1 _ hAr
      exact tv_back (tv_inj T _) ⟨k, tv_row_reach T b r i₁ k hk⟩
    · right
      obtain ⟨k, hk⟩ := hr2 _ hAr
      exact tv_back (tv_inj T _) ⟨k, tv_row_reach T b r i₂ k hk⟩
  · rw [T.mate_iter] at hk
    have he := congrArg T.pos (sub_right_injective hk)
    rw [T.pos_P, T.pos_P] at he
    have h' := (hAit k i₁).2 h1
    rw [he] at h'
    exact h2 h'
  · obtain ⟨k, hk⟩ := hr2 i hi
    refine tv_back (tv_inj T _) ⟨k, ?_⟩
    rw [T.mate_iter, hk]

/-- If the step before `b` in row `r` is bare, then the symbol before `b` in row `r` is the
residue at the previous position, and this is the symbol after `b` in the row `mate r b`. -/
theorem TransVar.pred_inl (r b : ZMod M)
    (h : T.mark (T.eff (T.P (T.pos (b - r) - 1) + r) (T.pos (b - r) - 1)) = none) :
    T.sys.a (T.sys.mate r (Sum.inl b)) (Sum.inl b) =
      Sum.inl (T.P (T.pos (b - r) - 1) + r) := by
  rw [TransVar.mate_inl]
  obtain ⟨i, rfl⟩ : ∃ i, b = T.P i + r := ⟨T.pos (b - r), (tv_res T b r).symm⟩
  have hi : T.pos (T.P i + r - r) = i := by rw [add_sub_cancel_right, T.pos_P]
  rw [hi] at h ⊢
  have hstep := T.eff_step (T.P (i - 1) + r) (i - 1)
  rw [sub_add_cancel] at hstep
  generalize T.eff (T.P (i - 1) + r) (i - 1) = e at hstep h ⊢
  have hb := T.μ_bare e h
  have hj := T.eff_effinv (T.P i + r) (T.μ e)
  generalize T.effinv (T.P i + r) (T.μ e) = j at hj ⊢
  have hpj : T.pos (T.P i + r - (T.P i + r - T.P j)) = j := by rw [sub_sub_cancel, T.pos_P]
  have hdj := T.eff_step (T.P i + r) j
  rw [hj] at hdj
  rw [T.a_none (by rw [hpj, hj]; exact hb.1), hpj]
  congr 1
  linear_combination hb.2 - hdj - hstep

end WhiteGenus
