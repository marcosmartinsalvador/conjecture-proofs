import Mathlib.Data.ZMod.Basic
import conjectures.white_genus.Diag

/-!
# Translated row systems with a pairing that depends on the residue (PROOF.md, section 2, odd `k`)

This is `Trans.lean` with one change: the pairing of the bare steps is allowed to depend on the
residue at which the step starts, and no cycle certificate is part of the data.

Rows and residues are `ZMod M`; `P`, `pos`, `mark`, `mpos` are as in `Trans.lean`: row `r` is
the cyclic list `P + r`, with the mark `c` inserted in the step at the position `mpos c`.
The step at position `i` of row `r` goes from the residue `P i + r` to `P (i + 1) + r`.

Pairing. `μ x i` is the position of the partner of the bare step at position `i` *that starts
at the residue `x`* (so it is the step of the row `r = x - P i`). The partner is the reverse
step; it is at the position `μ x i` of its row and starts at the residue `x + (P (i+1) - P i)`.
The conditions: marked positions are fixed (`μ_mark`); a bare step is paired with a bare step
of the opposite size (`μ_bare`); the pairing is symmetric (`μ_μ`).

In formulas, with `i = pos (b - r)` the position of the residue `b` in row `r`:

* `a` is as in `Trans.lean`: `a r b = c` if `mark i = some c`, and `P (i + 1) + r` if `i` is
  bare; `a r c = P (mpos c + 1) + r`;
* `mate r b = b - P (μ (P (i - 1) + r) (i - 1))` (the step into `b` in row `r` is at the
  position `i - 1` and starts at the residue `P (i - 1) + r`); `mate r c` is as in `Trans.lean`.

Check of `quad` at a residue `b` in row `r` (it is the proof of `tr_quad_inl` in `Trans.lean`
with the extra argument of `μ` carried along). Put `x = P (i - 1) + r`, `j = μ x (i - 1)`,
`t = mate r b = b - P j`; the position of `b` in row `t` is `j`.
If `j` is marked then `i - 1` is marked (by `μ_bare`, a bare position goes to a bare one), so
`j = i - 1` by `μ_mark`, and the rest is as in `Trans.lean`.
If `j` is bare then `i - 1` is bare (`μ_mark`), `w = a t b = P (j + 1) + t = b + (P (j+1) - P j)
= b - (P i - P (i - 1)) = x` by `μ_bare`; the position of `w` in row `t` is `j + 1`, the step
into `w` in row `t` is at position `j` and starts at `P j + t = b = x + (P i - P (i - 1))`, so
`mate t w = w - P (μ (x + (P i - P (i-1))) j) = w - P (i - 1) = r` by `μ_μ`; and the position
of `w = P (i - 1) + r` in row `r` is `i - 1`, bare, so `a r w = P i + r = b`.
At a mark `c` nothing changes (`μ_mark` at `mpos c`).

Around a residue `b` (`mate_pos`): the row in which `b` has position `μ b i + 1` is sent to
the row in which `b` has position `i`. (If `i` is marked, `μ b i = i`; the row is
`r = b - P (i + 1)`, the step into `b` is at position `i`, marked, so `mate r b = b - P i`.
If `i` is bare, put `j = μ b i`, `r = b - P (j + 1)`; the step into `b` in row `r` is at
position `j` and starts at `x = P j + r = b - (P (j+1) - P j) = b + (P (i+1) - P i)`, and
`μ (b + (P (i+1) - P i)) j = i` by `μ_μ`, so `mate r b = b - P i`.)
So when the map `i ↦ μ b i + 1` is one cycle (certificate `cy`, as in `Trans.lean`), the rows
around `b` form one cycle (`mcyc_inl`; adapt `tr_mcyc_inl`).

`pred_inl`: the symbol before `b` in row `r`, when the position `i - 1` is bare, is the
residue `P (i - 1) + r`, and it is `a (mate r b) b` (see the `quad` check: `w = x`).

(The formulas were tested by machine on 90 systems.)
-/

open Function

namespace WhiteGenus

/-- The data of a translated row system on `ZMod M` with `n` marks whose pairing `μ` may depend
on the residue at which a step starts. -/
structure TransPre (M n : ℕ) where
  P : ZMod M → ZMod M
  pos : ZMod M → ZMod M
  mark : ZMod M → Option (Fin n)
  mpos : Fin n → ZMod M
  μ : ZMod M → ZMod M → ZMod M
  P_pos : ∀ b, P (pos b) = b
  pos_P : ∀ i, pos (P i) = i
  mark_mpos : ∀ c, mark (mpos c) = some c
  mpos_mark : ∀ i c, mark i = some c → mpos c = i
  μ_mark : ∀ x i c, mark i = some c → μ x i = i
  μ_bare : ∀ x i, mark i = none →
    mark (μ x i) = none ∧ (P (μ x i + 1) - P (μ x i)) + (P (i + 1) - P i) = 0
  μ_μ : ∀ x i, mark i = none → μ (x + (P (i + 1) - P i)) (μ x i) = i
  unit : ∀ c, IsUnit (P (mpos c + 1) - P (mpos c))

/-- The row system: rows `ZMod M`, symbols the residues and the marks. -/
def TransPre.sys {M n : ℕ} (T : TransPre M n) : Sys (ZMod M) (ZMod M ⊕ Fin n) where
  a r v :=
    match v with
    | Sum.inl b =>
        (match T.mark (T.pos (b - r)) with
          | some c => Sum.inr c
          | none => Sum.inl (T.P (T.pos (b - r) + 1) + r))
    | Sum.inr c => Sum.inl (T.P (T.mpos c + 1) + r)
  mate r v :=
    match v with
    | Sum.inl b => b - T.P (T.μ (T.P (T.pos (b - r) - 1) + r) (T.pos (b - r) - 1))
    | Sum.inr c => r - (T.P (T.mpos c + 1) - T.P (T.mpos c))

section TransPreSec
variable {M n : ℕ} (T : TransPre M n)

theorem TransPre.a_some {r b : ZMod M} {c : Fin n} (h : T.mark (T.pos (b - r)) = some c) :
    T.sys.a r (Sum.inl b) = Sum.inr c := by
  simp only [TransPre.sys, h]

theorem TransPre.a_none {r b : ZMod M} (h : T.mark (T.pos (b - r)) = none) :
    T.sys.a r (Sum.inl b) = Sum.inl (T.P (T.pos (b - r) + 1) + r) := by
  simp only [TransPre.sys, h]

theorem TransPre.a_inr (r : ZMod M) (c : Fin n) :
    T.sys.a r (Sum.inr c) = Sum.inl (T.P (T.mpos c + 1) + r) := rfl

theorem TransPre.mate_inl (r b : ZMod M) :
    T.sys.mate r (Sum.inl b) =
      b - T.P (T.μ (T.P (T.pos (b - r) - 1) + r) (T.pos (b - r) - 1)) := rfl

theorem TransPre.mate_inr (r : ZMod M) (c : Fin n) :
    T.sys.mate r (Sum.inr c) = r - (T.P (T.mpos c + 1) - T.P (T.mpos c)) := rfl

private theorem tp_reach_trans {α : Type} {f : α → α} {x y z : α}
    (h1 : ∃ i : ℕ, f^[i] x = y) (h2 : ∃ i : ℕ, f^[i] y = z) : ∃ i : ℕ, f^[i] x = z := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

private theorem tp_res (x r : ZMod M) : T.P (T.pos (x - r)) + r = x := by
  rw [T.P_pos, sub_add_cancel]

private theorem tp_step (r i : ZMod M) :
    ∃ k : ℕ, (T.sys.a r)^[k] (Sum.inl (T.P i + r)) = Sum.inl (T.P (i + 1) + r) := by
  have hp : T.pos (T.P i + r - r) = i := by rw [add_sub_cancel_right, T.pos_P]
  cases hm : T.mark i with
  | none =>
    refine ⟨1, ?_⟩
    rw [Function.iterate_one, T.a_none (by rw [hp]; exact hm), hp]
  | some c =>
    refine ⟨2, ?_⟩
    have hc := T.mpos_mark i c hm
    show T.sys.a r (T.sys.a r _) = _
    rw [T.a_some (by rw [hp]; exact hm), T.a_inr, hc]

private theorem tp_steps (r i : ZMod M) (k : ℕ) :
    ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl (T.P i + r)) = Sum.inl (T.P (i + k) + r) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    refine tp_reach_trans ih ?_
    have := tp_step T r (i + k)
    rw [Nat.cast_succ, ← add_assoc]
    exact this

private theorem tp_inl_inl [NeZero M] (r x y : ZMod M) :
    ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl x) = Sum.inl y := by
  have h := tp_steps T r (T.pos (x - r)) (T.pos (y - r) - T.pos (x - r)).val
  rw [ZMod.natCast_zmod_val,
    show T.pos (x - r) + (T.pos (y - r) - T.pos (x - r)) = T.pos (y - r) by ring,
    tp_res, tp_res] at h
  exact h

/-- Every row is one cycle through all the symbols. -/
theorem TransPre.acyc [NeZero M] (r : ZMod M) (u v : ZMod M ⊕ Fin n) :
    ∃ i : ℕ, (T.sys.a r)^[i] u = v := by
  have toL : ∃ x, ∃ s : ℕ, (T.sys.a r)^[s] u = Sum.inl x := by
    cases u with
    | inl x => exact ⟨x, 0, rfl⟩
    | inr c => exact ⟨_, 1, by rw [Function.iterate_one, T.a_inr]⟩
  have fromL : ∃ y, ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl y) = v := by
    cases v with
    | inl y => exact ⟨y, 0, rfl⟩
    | inr c =>
      refine ⟨T.P (T.mpos c) + r, 1, ?_⟩
      rw [Function.iterate_one]
      apply T.a_some
      rw [add_sub_cancel_right, T.pos_P, T.mark_mpos]
  obtain ⟨x, hx⟩ := toL
  obtain ⟨y, hy⟩ := fromL
  exact tp_reach_trans hx (tp_reach_trans (tp_inl_inl T r x y) hy)

/-- The rows around a mark form one cycle. -/
theorem TransPre.mcyc_inr [NeZero M] (c : Fin n) (r t : ZMod M) :
    ∃ i : ℕ, (fun x => T.sys.mate x (Sum.inr c))^[i] r = t := by
  have hit : ∀ (k : ℕ) x, (fun x => T.sys.mate x (Sum.inr c))^[k] x =
      x - k * (T.P (T.mpos c + 1) - T.P (T.mpos c)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      simp only [TransPre.mate_inr]
      push_cast
      ring
  obtain ⟨u, hu⟩ := T.unit c
  refine ⟨((r - t) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)).val, ?_⟩
  rw [hit, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one, sub_sub_cancel]

private theorem tp_quad_inl (r b : ZMod M) :
    T.sys.mate (T.sys.mate r (Sum.inl b)) (T.sys.a (T.sys.mate r (Sum.inl b)) (Sum.inl b)) = r ∧
    T.sys.a r (T.sys.a (T.sys.mate r (Sum.inl b)) (Sum.inl b)) = Sum.inl b := by
  rw [TransPre.mate_inl]
  obtain ⟨i, rfl⟩ : ∃ i, b = T.P i + r := ⟨T.pos (b - r), (tp_res T b r).symm⟩
  have hi : T.pos (T.P i + r - r) = i := by rw [add_sub_cancel_right, T.pos_P]
  rw [hi]
  cases hm0 : T.mark (i - 1) with
  | some c =>
    rw [T.μ_mark _ _ c hm0]
    have hpj : T.pos (T.P i + r - (T.P i + r - T.P (i - 1))) = i - 1 := by
      rw [sub_sub_cancel, T.pos_P]
    have hc : T.mpos c = i - 1 := T.mpos_mark _ c hm0
    rw [T.a_some (by rw [hpj]; exact hm0), T.mate_inr, T.a_inr, hc, sub_add_cancel]
    exact ⟨by ring, rfl⟩
  | none =>
    have hb := T.μ_bare (T.P (i - 1) + r) (i - 1) hm0
    have hμμ := T.μ_μ (T.P (i - 1) + r) (i - 1) hm0
    rw [sub_add_cancel] at hb hμμ
    generalize T.μ (T.P (i - 1) + r) (i - 1) = j at hb hμμ ⊢
    have hpj : T.pos (T.P i + r - (T.P i + r - T.P j)) = j := by rw [sub_sub_cancel, T.pos_P]
    rw [T.a_none (by rw [hpj]; exact hb.1), hpj]
    have hw : T.P (j + 1) + (T.P i + r - T.P j) - r = T.P (i - 1) := by
      linear_combination hb.2
    constructor
    · rw [TransPre.mate_inl, add_sub_cancel_right, T.pos_P, add_sub_cancel_right,
        show T.P j + (T.P i + r - T.P j) = T.P (i - 1) + r + (T.P i - T.P (i - 1)) by ring, hμμ]
      linear_combination hb.2
    · rw [T.a_none (by rw [hw, T.pos_P]; exact hm0), hw, T.pos_P, sub_add_cancel]

private theorem tp_quad_inr (r : ZMod M) (c : Fin n) :
    T.sys.mate (T.sys.mate r (Sum.inr c)) (T.sys.a (T.sys.mate r (Sum.inr c)) (Sum.inr c)) = r ∧
    T.sys.a r (T.sys.a (T.sys.mate r (Sum.inr c)) (Sum.inr c)) = Sum.inr c := by
  rw [TransPre.mate_inr, TransPre.a_inr]
  constructor
  · rw [TransPre.mate_inl, add_sub_cancel_right, T.pos_P, add_sub_cancel_right,
      T.μ_mark _ _ c (T.mark_mpos c)]
    ring
  · apply T.a_some
    rw [show T.P (T.mpos c + 1) + (r - (T.P (T.mpos c + 1) - T.P (T.mpos c))) - r =
      T.P (T.mpos c) by ring, T.pos_P, T.mark_mpos]

/-- The quadrangle rule. -/
theorem TransPre.quad (r : ZMod M) (v : ZMod M ⊕ Fin n) :
    T.sys.mate (T.sys.mate r v) (T.sys.a (T.sys.mate r v) v) = r ∧
    T.sys.a r (T.sys.a (T.sys.mate r v) v) = v := by
  cases v with
  | inl b => exact tp_quad_inl T r b
  | inr c => exact tp_quad_inr T r c

/-- In row `b - P (mpos c)` the mark `c` comes immediately after the residue `b`. -/
theorem TransPre.diag (b : ZMod M) (c : Fin n) :
    T.sys.a (b - T.P (T.mpos c)) (Sum.inl b) = Sum.inr c := by
  apply T.a_some
  rw [sub_sub_cancel, T.pos_P, T.mark_mpos]

/-- Around the residue `b`: the row where `b` has position `μ b i + 1` is followed by the row
where `b` has position `i`. -/
theorem TransPre.mate_pos (b i : ZMod M) :
    T.sys.mate (b - T.P (T.μ b i + 1)) (Sum.inl b) = b - T.P i := by
  rw [TransPre.mate_inl, sub_sub_cancel, T.pos_P, add_sub_cancel_right]
  cases hm : T.mark i with
  | some c =>
    rw [T.μ_mark b i c hm, T.μ_mark _ i c hm]
  | none =>
    have hb := T.μ_bare b i hm
    have hμμ := T.μ_μ b i hm
    generalize T.μ b i = j at hb hμμ ⊢
    rw [show T.P j + (b - T.P (j + 1)) = b + (T.P (i + 1) - T.P i) by
      linear_combination -hb.2, hμμ]

/-- If `i ↦ μ b i + 1` is one cycle (certificate `cy`, `cyinv`), the rows around the residue
`b` form one cycle. -/
theorem TransPre.mcyc_inl [NeZero M] (b : ZMod M) (cy cyinv : ZMod M → ZMod M)
    (h1 : ∀ i, cy (cyinv i) = i) (h2 : ∀ j, T.μ b (cy j) + 1 = cy (j + 1)) (r t : ZMod M) :
    ∃ i : ℕ, (fun x => T.sys.mate x (Sum.inl b))^[i] r = t := by
  have hstep : ∀ j, T.sys.mate (b - T.P (cy (j + 1))) (Sum.inl b) = b - T.P (cy j) := by
    intro j
    rw [← h2]
    exact T.mate_pos b (cy j)
  have hit : ∀ (k : ℕ) j, (fun x => T.sys.mate x (Sum.inl b))^[k] (b - T.P (cy j)) =
      b - T.P (cy (j - k)) := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [Function.iterate_succ_apply]
      have e := hstep (j - 1)
      rw [sub_add_cancel] at e
      rw [e, ih, show j - 1 - (k : ZMod M) = j - ((k + 1 : ℕ) : ZMod M) by push_cast; ring]
  have hr : ∀ s : ZMod M, ∃ j, b - T.P (cy j) = s := fun s =>
    ⟨cyinv (T.pos (b - s)), by rw [h1, T.P_pos, sub_sub_cancel]⟩
  obtain ⟨j₁, rfl⟩ := hr r
  obtain ⟨j₂, rfl⟩ := hr t
  refine ⟨(j₁ - j₂).val, ?_⟩
  rw [hit, ZMod.natCast_zmod_val, sub_sub_cancel]

/-- The symbol before the residue `b` in row `r`, when the step into `b` is bare. -/
theorem TransPre.pred_inl (r b : ZMod M) (h : T.mark (T.pos (b - r) - 1) = none) :
    T.sys.a (T.sys.mate r (Sum.inl b)) (Sum.inl b) =
      Sum.inl (T.P (T.pos (b - r) - 1) + r) := by
  rw [TransPre.mate_inl]
  obtain ⟨i, rfl⟩ : ∃ i, b = T.P i + r := ⟨T.pos (b - r), (tp_res T b r).symm⟩
  have hi : T.pos (T.P i + r - r) = i := by rw [add_sub_cancel_right, T.pos_P]
  rw [hi] at h ⊢
  have hb := T.μ_bare (T.P (i - 1) + r) (i - 1) h
  rw [sub_add_cancel] at hb
  generalize T.μ (T.P (i - 1) + r) (i - 1) = j at hb ⊢
  have hpj : T.pos (T.P i + r - (T.P i + r - T.P j)) = j := by rw [sub_sub_cancel, T.pos_P]
  rw [T.a_none (by rw [hpj]; exact hb.1), hpj]
  congr 1
  linear_combination hb.2

end TransPreSec

end WhiteGenus
