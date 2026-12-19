import Mathlib.Data.ZMod.Basic
import conjectures.white_genus.Split

/-!
# Translated row systems with one split mark (PROOF.md, section 8, "A split at a mark")

When `4 ∣ M` and the number `n` of marks is odd, a translated system on `ZMod M` (`Trans.lean`)
cannot have all its marked steps units: the steps of a cyclic list add up to `0`, the bare
steps cancel in pairs (or are equal to `M / 2`, an even number), so the marked steps add up to
an even number, and an odd number of odd numbers is odd. So one mark `c₀` gets a step that is
not a unit. Here that step is `-2`: around `c₀` the row after `r` is `r + 2`, and the rows form
exactly two cycles, the even rows and the odd rows. Everything else is as in `Trans.lean`.

* `TransData0 M n` is `TransData M n` without the field `unit`; `TransData0.sys` is the same
  row system, and the proofs of `acyc`, `quad` and of the cycle around a residue are those of
  `Trans.lean` (they never use `unit`).
* `TransData0.split`: if `M` is even, the step of `c₀` is `-2` and the steps of the other marks
  are units, the system is split at `c₀` (`Sys.Split`, `Split.lean`) with the rows `0` and `1`
  in the two cycles.
* `TransData0.diag`: in the row `b - P (mpos c)` the mark `c` comes immediately after `b`.
* `TransData0.pattern`: if the list ends with the residue `2` followed by the mark `c₀` and
  starts with `0`, the mark `c₁`, `1` (so around the wrap it reads `2, c₀, 0, c₁, 1`), then in
  the row `0`, starting from `x₀ = 2`, the next symbols are `c₀, 0, c₁, 1`, and in the row `1`
  the mark `c₀` is followed by `1, c₁, 2`. This is the local pattern used by the repair tables
  of section 8 ("Relabel the symbols locally so that `X = (0, 1, 2, 3, 4, …)`,
  `Y = (1, 4, 3, 0, …)`").
-/

open Function

namespace WhiteGenus

/-- The data of a translated row system on `ZMod M` with `n` marks, as `TransData` but without
the condition that the steps of the marks are units. -/
structure TransData0 (M n : ℕ) where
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

/-- The row system of a translated system: rows `ZMod M`, symbols the residues and the marks. -/
def TransData0.sys {M n : ℕ} (T : TransData0 M n) : Sys (ZMod M) (ZMod M ⊕ Fin n) where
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

section TransSplitHelpers
variable {M n : ℕ} (T : TransData0 M n)

private theorem ts_a_some {r b : ZMod M} {c : Fin n} (h : T.mark (T.pos (b - r)) = some c) :
    T.sys.a r (Sum.inl b) = Sum.inr c := by
  simp only [TransData0.sys, h]

private theorem ts_a_none {r b : ZMod M} (h : T.mark (T.pos (b - r)) = none) :
    T.sys.a r (Sum.inl b) = Sum.inl (T.P (T.pos (b - r) + 1) + r) := by
  simp only [TransData0.sys, h]

private theorem ts_a_inr (r : ZMod M) (c : Fin n) :
    T.sys.a r (Sum.inr c) = Sum.inl (T.P (T.mpos c + 1) + r) := rfl

private theorem ts_mate_inl (r b : ZMod M) :
    T.sys.mate r (Sum.inl b) = b - T.P (T.μ (T.pos (b - r) - 1)) := rfl

private theorem ts_mate_inr (r : ZMod M) (c : Fin n) :
    T.sys.mate r (Sum.inr c) = r - (T.P (T.mpos c + 1) - T.P (T.mpos c)) := rfl

private theorem ts_reach_trans {α : Type} {f : α → α} {x y z : α}
    (h1 : ∃ i : ℕ, f^[i] x = y) (h2 : ∃ i : ℕ, f^[i] y = z) : ∃ i : ℕ, f^[i] x = z := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

private theorem ts_res (x r : ZMod M) : T.P (T.pos (x - r)) + r = x := by
  rw [T.P_pos, sub_add_cancel]

private theorem ts_step (r i : ZMod M) :
    ∃ k : ℕ, (T.sys.a r)^[k] (Sum.inl (T.P i + r)) = Sum.inl (T.P (i + 1) + r) := by
  have hp : T.pos (T.P i + r - r) = i := by rw [add_sub_cancel_right, T.pos_P]
  cases hm : T.mark i with
  | none =>
    refine ⟨1, ?_⟩
    rw [Function.iterate_one, ts_a_none T (by rw [hp]; exact hm), hp]
  | some c =>
    refine ⟨2, ?_⟩
    have hc := T.mpos_mark i c hm
    show T.sys.a r (T.sys.a r _) = _
    rw [ts_a_some T (by rw [hp]; exact hm), ts_a_inr, hc]

private theorem ts_steps (r i : ZMod M) (k : ℕ) :
    ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl (T.P i + r)) = Sum.inl (T.P (i + k) + r) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    refine ts_reach_trans ih ?_
    have := ts_step T r (i + k)
    rw [Nat.cast_succ, ← add_assoc]
    exact this

private theorem ts_inl_inl [NeZero M] (r x y : ZMod M) :
    ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl x) = Sum.inl y := by
  have h := ts_steps T r (T.pos (x - r)) (T.pos (y - r) - T.pos (x - r)).val
  rw [ZMod.natCast_zmod_val,
    show T.pos (x - r) + (T.pos (y - r) - T.pos (x - r)) = T.pos (y - r) by ring,
    ts_res, ts_res] at h
  exact h

private theorem ts_acyc [NeZero M] (r : ZMod M) (u v : ZMod M ⊕ Fin n) :
    ∃ i : ℕ, (T.sys.a r)^[i] u = v := by
  have toL : ∃ x, ∃ s : ℕ, (T.sys.a r)^[s] u = Sum.inl x := by
    cases u with
    | inl x => exact ⟨x, 0, rfl⟩
    | inr c => exact ⟨_, 1, by rw [Function.iterate_one, ts_a_inr]⟩
  have fromL : ∃ y, ∃ s : ℕ, (T.sys.a r)^[s] (Sum.inl y) = v := by
    cases v with
    | inl y => exact ⟨y, 0, rfl⟩
    | inr c =>
      refine ⟨T.P (T.mpos c) + r, 1, ?_⟩
      rw [Function.iterate_one]
      apply ts_a_some
      rw [add_sub_cancel_right, T.pos_P, T.mark_mpos]
  obtain ⟨x, hx⟩ := toL
  obtain ⟨y, hy⟩ := fromL
  exact ts_reach_trans hx (ts_reach_trans (ts_inl_inl T r x y) hy)

private theorem ts_mcyc_inl [NeZero M] (b r t : ZMod M) :
    ∃ i : ℕ, (fun x => T.sys.mate x (Sum.inl b))^[i] r = t := by
  have hstep : ∀ j, T.sys.mate (b - T.P (T.cy (j + 1))) (Sum.inl b) = b - T.P (T.cy j) := by
    intro j
    rw [ts_mate_inl, sub_sub_cancel, T.pos_P, ← T.cy_succ, add_sub_cancel_right, T.μ_μ]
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

private theorem ts_mcyc_inr [NeZero M] (c : Fin n)
    (hunit : IsUnit (T.P (T.mpos c + 1) - T.P (T.mpos c))) (r t : ZMod M) :
    ∃ i : ℕ, (fun x => T.sys.mate x (Sum.inr c))^[i] r = t := by
  have hit : ∀ (k : ℕ) x, (fun x => T.sys.mate x (Sum.inr c))^[k] x =
      x - k * (T.P (T.mpos c + 1) - T.P (T.mpos c)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply', ih]
      simp only [ts_mate_inr]
      push_cast
      ring
  obtain ⟨u, hu⟩ := hunit
  refine ⟨((r - t) * ((u⁻¹ : (ZMod M)ˣ) : ZMod M)).val, ?_⟩
  rw [hit, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one, sub_sub_cancel]

private theorem ts_quad_inl (r b : ZMod M) :
    T.sys.mate (T.sys.mate r (Sum.inl b)) (T.sys.a (T.sys.mate r (Sum.inl b)) (Sum.inl b)) = r ∧
    T.sys.a r (T.sys.a (T.sys.mate r (Sum.inl b)) (Sum.inl b)) = Sum.inl b := by
  rw [ts_mate_inl]
  obtain ⟨i, rfl⟩ : ∃ i, b = T.P i + r := ⟨T.pos (b - r), (ts_res T b r).symm⟩
  have hi : T.pos (T.P i + r - r) = i := by rw [add_sub_cancel_right, T.pos_P]
  rw [hi]
  have hjj : T.μ (T.μ (i - 1)) = i - 1 := T.μ_μ _
  generalize T.μ (i - 1) = j at hjj ⊢
  have hpj : T.pos (T.P i + r - (T.P i + r - T.P j)) = j := by rw [sub_sub_cancel, T.pos_P]
  cases hm : T.mark j with
  | some c =>
    have hj1 : j = i - 1 := by rw [← hjj, T.μ_mark j c hm]
    have hc : T.mpos c = i - 1 := by rw [T.mpos_mark j c hm, hj1]
    rw [ts_a_some T (by rw [hpj]; exact hm), ts_mate_inr, ts_a_inr, hc, sub_add_cancel, hj1]
    exact ⟨by ring, rfl⟩
  | none =>
    have hb := T.μ_bare j hm
    rw [hjj, sub_add_cancel] at hb
    rw [ts_a_none T (by rw [hpj]; exact hm), hpj]
    have hw : T.P (j + 1) + (T.P i + r - T.P j) - r = T.P (i - 1) := by
      linear_combination hb.2
    constructor
    · rw [ts_mate_inl, add_sub_cancel_right, T.pos_P, add_sub_cancel_right, hjj]
      linear_combination hb.2
    · rw [ts_a_none T (by rw [hw, T.pos_P]; exact hb.1), hw, T.pos_P, sub_add_cancel]

private theorem ts_quad_inr (r : ZMod M) (c : Fin n) :
    T.sys.mate (T.sys.mate r (Sum.inr c)) (T.sys.a (T.sys.mate r (Sum.inr c)) (Sum.inr c)) = r ∧
    T.sys.a r (T.sys.a (T.sys.mate r (Sum.inr c)) (Sum.inr c)) = Sum.inr c := by
  rw [ts_mate_inr, ts_a_inr]
  constructor
  · rw [ts_mate_inl, add_sub_cancel_right, T.pos_P, add_sub_cancel_right,
      T.μ_mark _ c (T.mark_mpos c)]
    ring
  · apply ts_a_some
    rw [show T.P (T.mpos c + 1) + (r - (T.P (T.mpos c + 1) - T.P (T.mpos c))) - r =
      T.P (T.mpos c) by ring, T.pos_P, T.mark_mpos]

end TransSplitHelpers


namespace TransData0

variable {M n : ℕ} (T : TransData0 M n)

theorem acyc [NeZero M] (r : ZMod M) (u v : ZMod M ⊕ Fin n) :
    ∃ i : ℕ, (T.sys.a r)^[i] u = v := ts_acyc T r u v

theorem quad (r : ZMod M) (v : ZMod M ⊕ Fin n) :
    T.sys.mate (T.sys.mate r v) (T.sys.a (T.sys.mate r v) v) = r ∧
    T.sys.a r (T.sys.a (T.sys.mate r v) v) = v := by
  cases v with
  | inl b => exact ts_quad_inl T r b
  | inr c => exact ts_quad_inr T r c

theorem mcyc_inl [NeZero M] (b r t : ZMod M) :
    ∃ i : ℕ, (fun x => T.sys.mate x (Sum.inl b))^[i] r = t := ts_mcyc_inl T b r t

theorem mcyc_inr [NeZero M] (c : Fin n)
    (hunit : IsUnit (T.P (T.mpos c + 1) - T.P (T.mpos c))) (r t : ZMod M) :
    ∃ i : ℕ, (fun x => T.sys.mate x (Sum.inr c))^[i] r = t := ts_mcyc_inr T c hunit r t

theorem a_inr (r : ZMod M) (c : Fin n) :
    T.sys.a r (Sum.inr c) = Sum.inl (T.P (T.mpos c + 1) + r) := rfl

theorem a_some {r b : ZMod M} {c : Fin n} (h : T.mark (T.pos (b - r)) = some c) :
    T.sys.a r (Sum.inl b) = Sum.inr c := ts_a_some T h

theorem mate_inr (r : ZMod M) (c : Fin n) :
    T.sys.mate r (Sum.inr c) = r - (T.P (T.mpos c + 1) - T.P (T.mpos c)) := rfl

/-- In row `b - P (mpos c)` the mark `c` comes immediately after the residue `b`. -/
theorem diag (b : ZMod M) (c : Fin n) :
    T.sys.a (b - T.P (T.mpos c)) (Sum.inl b) = Sum.inr c := by
  apply ts_a_some
  rw [sub_sub_cancel, T.pos_P, T.mark_mpos]

/-- Around a mark whose step is `-2` the rows move by `+2`. -/
theorem mate_iter (c₀ : Fin n) (h₀ : T.P (T.mpos c₀ + 1) - T.P (T.mpos c₀) = -2) (k : ℕ)
    (x : ZMod M) : (fun x => T.sys.mate x (Sum.inr c₀))^[k] x = x + 2 * (k : ZMod M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    show T.sys.mate _ (Sum.inr c₀) = _
    rw [mate_inr, h₀]
    push_cast
    ring

/-- A translated system with one mark of step `-2`, `M` even, is split at that mark; the rows
`0` and `1` lie in the two cycles. -/
theorem split [NeZero M] (c₀ : Fin n) (hM : 2 ∣ M)
    (hunit : ∀ c, c ≠ c₀ → IsUnit (T.P (T.mpos c + 1) - T.P (T.mpos c)))
    (h₀ : T.P (T.mpos c₀ + 1) - T.P (T.mpos c₀) = -2) :
    T.sys.Split (Sum.inr c₀) 0 1 where
  acyc := T.acyc
  mcyc := by
    intro v hv r t
    cases v with
    | inl b => exact T.mcyc_inl b r t
    | inr c => exact T.mcyc_inr c (hunit c (fun h => hv (by rw [h]))) r t
  mcyc₀ := by
    intro r
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' r.val
    · left
      refine ⟨k, ?_⟩
      rw [T.mate_iter c₀ h₀, zero_add, ← ZMod.natCast_zmod_val r, hk]
      push_cast; ring
    · right
      refine ⟨k, ?_⟩
      rw [T.mate_iter c₀ h₀]
      conv_rhs => rw [← ZMod.natCast_zmod_val r, hk]
      push_cast; ring
  sep := by
    intro i h
    rw [T.mate_iter c₀ h₀, zero_add] at h
    have h2 := congrArg (ZMod.castHom hM (ZMod 2)) h
    rw [map_mul, map_one, map_ofNat] at h2
    revert h2
    generalize (ZMod.castHom hM (ZMod 2)) (i : ZMod M) = y
    revert y
    decide
  quad := T.quad

/-- The local pattern `2, c₀, 0, c₁, 1` around the wrap of the list: what the rows `0` and `1`
look like there. -/
theorem pattern [NeZero M] (c₀ c₁ : Fin n) (hp0 : T.P 0 = 0) (hp1 : T.P 1 = 1) (hpl : T.P (-1) = 2)
    (hm0 : T.mark 0 = some c₁) (hml : T.mark (-1) = some c₀) :
    T.sys.a 0 (Sum.inl 2) = Sum.inr c₀ ∧
    (T.sys.a 0)^[4] (Sum.inl 2) = Sum.inl 1 ∧
    (T.sys.a 0)^[3] (Sum.inl 2) = Sum.inr c₁ ∧
    T.sys.a 1 (Sum.inr c₀) = Sum.inl 1 ∧
    T.sys.a 1 (Sum.inl 1) = Sum.inr c₁ ∧
    T.sys.a 1 (Sum.inr c₁) = Sum.inl 2 := by
  have hc0 : T.mpos c₀ = -1 := T.mpos_mark _ _ hml
  have hc1 : T.mpos c₁ = 0 := T.mpos_mark _ _ hm0
  have hpos2 : T.pos 2 = -1 := by rw [← hpl, T.pos_P]
  have hpos0 : T.pos 0 = 0 := by
    have h := T.pos_P 0
    rw [hp0] at h
    exact h
  have e1 : T.sys.a 0 (Sum.inl 2) = Sum.inr c₀ := by
    apply T.a_some; rw [sub_zero, hpos2]; exact hml
  have e2 : T.sys.a 0 (Sum.inr c₀) = Sum.inl 0 := by
    rw [T.a_inr, hc0, neg_add_cancel, hp0, add_zero]
  have e3 : T.sys.a 0 (Sum.inl 0) = Sum.inr c₁ := by
    apply T.a_some; rw [sub_zero, hpos0]; exact hm0
  have e4 : T.sys.a 0 (Sum.inr c₁) = Sum.inl 1 := by
    rw [T.a_inr, hc1, zero_add, hp1, add_zero]
  refine ⟨e1, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, e1, e2, e3, e4]
  · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, e1, e2, e3]
  · rw [T.a_inr, hc0, neg_add_cancel, hp0, zero_add]
  · apply T.a_some; rw [sub_self, hpos0]; exact hm0
  · rw [T.a_inr, hc1, zero_add, hp1]; norm_num

end TransData0

end WhiteGenus
