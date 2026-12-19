import Mathlib.Data.ZMod.Basic
import conjectures.white_genus.Diag

/-!
# Translated row systems (PROOF.md, section 2)

Rows and residues are `ZMod M`. One cyclic list `P` of all residues is given by *positions*:
`P i` is the residue at position `i`, and `pos` is the inverse map. The step at position `i`
goes from `P i` to `P (i + 1)`. Some positions are *marked*: `mark i = some c` means that the
mark `c` (a symbol of the third part) is inserted in the step at position `i`; `mpos c` is
the position of the mark `c`. The other positions are *bare*. Row `r` is the list `P + r`
with the same marks in the same steps.

Pairing of the steps:

* a marked step `b → c → b + d` (`d = P (i + 1) - P i`, the same in all rows): the path
  through `c` in row `r` is followed around `c` by the one in row `r - d`. So `d` must be a
  unit, to get one cycle around `c`.
* a bare step at position `i` is paired with the reverse step at position `μ i` (in another
  row), so the two steps have opposite sizes; `μ` is an involution on the positions that
  fixes the marked ones.

Around a residue `b` the rows correspond to the positions (`r ↦ pos (b - r)`), and the row
after the one with position `i` has position `μ (i - 1)`. This is one cycle when the map
`i ↦ μ i + 1` is one cycle; the certificate is `cy` with `μ (cy j) + 1 = cy (j + 1)` and
`cy` onto.

In formulas (`i = pos (b - r)` is the position of the residue `b` in row `r`):

* `a r b = c` if `mark i = some c`, and `P (i + 1) + r` if `i` is bare;
  `a r c = P (mpos c + 1) + r`;
* `mate r b = b - P (μ (i - 1))`; `mate r c = r - (P (mpos c + 1) - P (mpos c))`;
* the row with `b` immediately before the mark `c` is `b - P (mpos c)`.

Check of `quad` at a residue `b` in row `r` (with `i = pos (b - r)`, `t = mate r b`,
`j = μ (i - 1)` the position of `b` in row `t`): if `j` is marked then `j = i - 1`, `a t b`
is that mark `c`, `mate t c = t - (P i - P (i - 1)) = r` and `a r c = P i + r = b`. If `j` is
bare then `w = a t b = b + (P (j + 1) - P j) = b - (P i - P (i - 1))`, whose position in row
`t` is `j + 1` and in row `r` is `i - 1` (bare), so `mate t w = w - P (μ j) = w - P (i - 1)
= r` and `a r w = P i + r = b`. At a mark `c` in row `r`: `t = r - d`, `w = a t c =
P (mpos c) + r`, `mate t w = w - P (mpos c) = r` (`μ` fixes `mpos c`), `a r w = c`.
(Tested on 100 systems.)
-/

open Function

namespace WhiteGenus

/-- The data of a translated row system on `ZMod M` with `n` marks. -/
structure TransData (M n : ℕ) where
  P : ZMod M → ZMod M
  pos : ZMod M → ZMod M
  mark : ZMod M → Option (Fin n)
  mpos : Fin n → ZMod M
  μ : ZMod M → ZMod M
  cy : ZMod M → ZMod M
  cyinv : ZMod M → ZMod M
  P_pos : ∀ b, P (pos b) = b
  pos_P : ∀ i, pos (P i) = i
  mark_mpos : ∀ c, mark (mpos c) = some c
  mpos_mark : ∀ i c, mark i = some c → mpos c = i
  μ_μ : ∀ i, μ (μ i) = i
  μ_mark : ∀ i c, mark i = some c → μ i = i
  μ_bare : ∀ i, mark i = none →
    mark (μ i) = none ∧ (P (μ i + 1) - P (μ i)) + (P (i + 1) - P i) = 0
  cy_cyinv : ∀ i, cy (cyinv i) = i
  cy_succ : ∀ j, μ (cy j) + 1 = cy (j + 1)
  unit : ∀ c, IsUnit (P (mpos c + 1) - P (mpos c))

/-- The row system of a translated system: rows `ZMod M`, symbols the residues and the marks. -/
def TransData.sys {M n : ℕ} (T : TransData M n) : Sys (ZMod M) (ZMod M ⊕ Fin n) where
  a r v :=
    match v with
    | Sum.inl b =>
        (match T.mark (T.pos (b - r)) with
          | some c => Sum.inr c
          | none => Sum.inl (T.P (T.pos (b - r) + 1) + r))
    | Sum.inr c => Sum.inl (T.P (T.mpos c + 1) + r)
  mate r v :=
    match v with
    | Sum.inl b => b - T.P (T.μ (T.pos (b - r) - 1))
    | Sum.inr c => r - (T.P (T.mpos c + 1) - T.P (T.mpos c))

section TransHelpers
variable {M n : ℕ} (T : TransData M n)

private theorem tr_a_some {r b : ZMod M} {c : Fin n} (h : T.mark (T.pos (b - r)) = some c) :
    T.sys.a r (Sum.inl b) = Sum.inr c := by
  simp only [TransData.sys, h]

private theorem tr_a_none {r b : ZMod M} (h : T.mark (T.pos (b - r)) = none) :
    T.sys.a r (Sum.inl b) = Sum.inl (T.P (T.pos (b - r) + 1) + r) := by
  simp only [TransData.sys, h]

private theorem tr_a_inr (r : ZMod M) (c : Fin n) :
    T.sys.a r (Sum.inr c) = Sum.inl (T.P (T.mpos c + 1) + r) := rfl

private theorem tr_mate_inl (r b : ZMod M) :
    T.sys.mate r (Sum.inl b) = b - T.P (T.μ (T.pos (b - r) - 1)) := rfl

private theorem tr_mate_inr (r : ZMod M) (c : Fin n) :
    T.sys.mate r (Sum.inr c) = r - (T.P (T.mpos c + 1) - T.P (T.mpos c)) := rfl

private theorem tr_reach_trans {α : Type} {f : α → α} {x y z : α}
    (h1 : ∃ i : ℕ, f^[i] x = y) (h2 : ∃ i : ℕ, f^[i] y = z) : ∃ i : ℕ, f^[i] x = z := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

private theorem tr_res (x r : ZMod M) : T.P (T.pos (x - r)) + r = x := by
  rw [T.P_pos, sub_add_cancel]

private theorem tr_step (r i : ZMod M) :
    ∃ k : ℕ, (T.sys.a r)^[k] (Sum.inl (T.P i + r)) = Sum.inl (T.P (i + 1) + r) := by
  have hp : T.pos (T.P i + r - r) = i := by rw [add_sub_cancel_right, T.pos_P]
  cases hm : T.mark i with
  | none =>
    refine ⟨1, ?_⟩
    rw [Function.iterate_one, tr_a_none T (by rw [hp]; exact hm), hp]
  | some c =>
    refine ⟨2, ?_⟩
    have hc := T.mpos_mark i c hm
    show T.sys.a r (T.sys.a r _) = _
    rw [tr_a_some T (by rw [hp]; exact hm), tr_a_inr, hc]

private theorem tr_steps (r i : ZMod M) (k : ℕ) :
    ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl (T.P i + r)) = Sum.inl (T.P (i + k) + r) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    refine tr_reach_trans ih ?_
    have := tr_step T r (i + k)
    rw [Nat.cast_succ, ← add_assoc]
    exact this

private theorem tr_inl_inl [NeZero M] (r x y : ZMod M) :
    ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl x) = Sum.inl y := by
  have h := tr_steps T r (T.pos (x - r)) (T.pos (y - r) - T.pos (x - r)).val
  rw [ZMod.natCast_zmod_val,
    show T.pos (x - r) + (T.pos (y - r) - T.pos (x - r)) = T.pos (y - r) by ring,
    tr_res, tr_res] at h
  exact h

private theorem tr_acyc [NeZero M] (r : ZMod M) (u v : ZMod M ⊕ Fin n) :
    ∃ i : ℕ, (T.sys.a r)^[i] u = v := by
  have toL : ∃ x, ∃ s : ℕ, (T.sys.a r)^[s] u = Sum.inl x := by
    cases u with
    | inl x => exact ⟨x, 0, rfl⟩
    | inr c => exact ⟨_, 1, by rw [Function.iterate_one, tr_a_inr]⟩
  have fromL : ∃ y, ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl y) = v := by
    cases v with
    | inl y => exact ⟨y, 0, rfl⟩
    | inr c =>
      refine ⟨T.P (T.mpos c) + r, 1, ?_⟩
      rw [Function.iterate_one]
      apply tr_a_some
      rw [add_sub_cancel_right, T.pos_P, T.mark_mpos]
  obtain ⟨x, hx⟩ := toL
  obtain ⟨y, hy⟩ := fromL
  exact tr_reach_trans hx (tr_reach_trans (tr_inl_inl T r x y) hy)

private theorem tr_mcyc_inl [NeZero M] (b r t : ZMod M) :
    ∃ i : ℕ, (fun x => T.sys.mate x (Sum.inl b))^[i] r = t := by
  have hstep : ∀ j, T.sys.mate (b - T.P (T.cy (j + 1))) (Sum.inl b) = b - T.P (T.cy j) := by
    intro j
    rw [tr_mate_inl, sub_sub_cancel, T.pos_P, ← T.cy_succ, add_sub_cancel_right, T.μ_μ]
  have hit : ∀ (k : ℕ) j, (fun x => T.sys.mate x (Sum.inl b))^[k] (b - T.P (T.cy j)) =
      b - T.P (T.cy (j - k)) := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [Function.iterate_succ_apply]
      have e := hstep (j - 1)
      rw [sub_add_cancel] at e
      rw [e, ih, show j - 1 - (k : ZMod M) = j - ((k + 1 : ℕ) : ZMod M) by push_cast; ring]
  have hr : ∀ s : ZMod M, ∃ j, b - T.P (T.cy j) = s := fun s =>
    ⟨T.cyinv (T.pos (b - s)), by rw [T.cy_cyinv, T.P_pos, sub_sub_cancel]⟩
  obtain ⟨j₁, rfl⟩ := hr r
  obtain ⟨j₂, rfl⟩ := hr t
  refine ⟨(j₁ - j₂).val, ?_⟩
  rw [hit, ZMod.natCast_zmod_val, sub_sub_cancel]

private theorem tr_mcyc_inr [NeZero M] (c : Fin n) (r t : ZMod M) :
    ∃ i : ℕ, (fun x => T.sys.mate x (Sum.inr c))^[i] r = t := by
  have hit : ∀ (k : ℕ) x, (fun x => T.sys.mate x (Sum.inr c))^[k] x =
      x - k * (T.P (T.mpos c + 1) - T.P (T.mpos c)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      simp only [tr_mate_inr]
      push_cast
      ring
  obtain ⟨u, hu⟩ := T.unit c
  refine ⟨((r - t) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)).val, ?_⟩
  rw [hit, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one, sub_sub_cancel]

private theorem tr_quad_inl (r b : ZMod M) :
    T.sys.mate (T.sys.mate r (Sum.inl b)) (T.sys.a (T.sys.mate r (Sum.inl b)) (Sum.inl b)) = r ∧
    T.sys.a r (T.sys.a (T.sys.mate r (Sum.inl b)) (Sum.inl b)) = Sum.inl b := by
  rw [tr_mate_inl]
  obtain ⟨i, rfl⟩ : ∃ i, b = T.P i + r := ⟨T.pos (b - r), (tr_res T b r).symm⟩
  have hi : T.pos (T.P i + r - r) = i := by rw [add_sub_cancel_right, T.pos_P]
  rw [hi]
  have hjj : T.μ (T.μ (i - 1)) = i - 1 := T.μ_μ _
  generalize T.μ (i - 1) = j at hjj ⊢
  have hpj : T.pos (T.P i + r - (T.P i + r - T.P j)) = j := by rw [sub_sub_cancel, T.pos_P]
  cases hm : T.mark j with
  | some c =>
    have hj1 : j = i - 1 := by rw [← hjj, T.μ_mark j c hm]
    have hc : T.mpos c = i - 1 := by rw [T.mpos_mark j c hm, hj1]
    rw [tr_a_some T (by rw [hpj]; exact hm), tr_mate_inr, tr_a_inr, hc, sub_add_cancel, hj1]
    exact ⟨by ring, rfl⟩
  | none =>
    have hb := T.μ_bare j hm
    rw [hjj, sub_add_cancel] at hb
    rw [tr_a_none T (by rw [hpj]; exact hm), hpj]
    have hw : T.P (j + 1) + (T.P i + r - T.P j) - r = T.P (i - 1) := by
      linear_combination hb.2
    constructor
    · rw [tr_mate_inl, add_sub_cancel_right, T.pos_P, add_sub_cancel_right, hjj]
      linear_combination hb.2
    · rw [tr_a_none T (by rw [hw, T.pos_P]; exact hb.1), hw, T.pos_P, sub_add_cancel]

private theorem tr_quad_inr (r : ZMod M) (c : Fin n) :
    T.sys.mate (T.sys.mate r (Sum.inr c)) (T.sys.a (T.sys.mate r (Sum.inr c)) (Sum.inr c)) = r ∧
    T.sys.a r (T.sys.a (T.sys.mate r (Sum.inr c)) (Sum.inr c)) = Sum.inr c := by
  rw [tr_mate_inr, tr_a_inr]
  constructor
  · rw [tr_mate_inl, add_sub_cancel_right, T.pos_P, add_sub_cancel_right,
      T.μ_mark _ c (T.mark_mpos c)]
    ring
  · apply tr_a_some
    rw [show T.P (T.mpos c + 1) + (r - (T.P (T.mpos c + 1) - T.P (T.mpos c))) - r =
      T.P (T.mpos c) by ring, T.pos_P, T.mark_mpos]

end TransHelpers

/-- A translated system is a good row system. -/
theorem TransData.good {M n : ℕ} [NeZero M] (T : TransData M n) : T.sys.Good := by
  refine ⟨fun r u v => tr_acyc T r u v, fun v r t => ?_, fun r v => ?_⟩
  · cases v with
    | inl b => exact tr_mcyc_inl T b r t
    | inr c => exact tr_mcyc_inr T c r t
  · cases v with
    | inl b => exact tr_quad_inl T r b
    | inr c => exact tr_quad_inr T r c

/-- In row `b - P (mpos c)` the mark `c` comes immediately after the residue `b`. -/
theorem TransData.diag {M n : ℕ} [NeZero M] (T : TransData M n) (b : ZMod M) (c : Fin n) :
    T.sys.a (b - T.P (T.mpos c)) (Sum.inl b) = Sum.inr c := by
  apply tr_a_some
  rw [sub_sub_cancel, T.pos_P, T.mark_mpos]

/-- A translated system on `ZMod M` with `n` marks gives a rotation system of `K_{M,M,n}`
with `M (M + n) / 2 + M n` faces (all triangles and quadrangles of the right kinds). -/
theorem TransData.tight {M n : ℕ} [NeZero M] (hn : 1 ≤ n) (T : TransData M n) :
    ∃ R : Rot M M n, 2 * R.faces = M * (M + n) + 2 * (M * n) := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  let e0 : ZMod M ≃ Fin M := Fintype.equivFinOfCardEq (ZMod.card M)
  let e : ZMod M ⊕ Fin n ≃ Fin M ⊕ Fin n := Equiv.sumCongr e0 (Equiv.refl _)
  refine diagonals hn hM hM (ZMod.card M) T.sys T.good e
    (fun b c => e0.symm b - T.P (T.mpos c)) ?_
  intro b c
  exact T.diag _ _

end WhiteGenus
