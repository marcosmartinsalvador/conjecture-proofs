import conjectures.white_genus.NatTrans
import conjectures.white_genus.Repair2

/-!
# Split translated systems from formulas, and the start `K_{m+2,m,n}` (PROOF.md, section 8)

`m = M` is divisible by four here and `n` is odd, `3 ≤ n < m`. The data are natural-number
formulas for a translated system on `ZMod M` (`NatTrans0 M n`, see `NatTrans.lean`) in which

* the list starts with `0, 1` and ends with `2` (`P0`, `P1`, `Plast`);
* the first step `0 → 1` and the closing step `2 → 0` are marked (`first_mark`, `last_mark`);
  the closing step has size `M - 2` (`last_step`), so the rows around its mark form two cycles;
* every other marked step is a unit (`unit`).

These conditions are collected in `NatTrans0.IsSplit`. Then (`NatTrans0.split_sys`) the row
system is split at the closing mark, with the rows `0` and `1` in the two cycles, and around
the wrap the rows `0` and `1` read `2, c₀, 0, c₁, 1` and `3, c₀, 1, c₁, 2`: the local pattern of
the repair table. `Sys.repair2` (`Repair2.lean`) adds two rows and gives a good system with
`M + 2` rows in which every old step survives, and `diagonals` gives a rotation system of
`K_{M+2,M,n}` whose faces are all triangles and quadrangles (`NatTrans0.tight2`).
-/

namespace WhiteGenus

namespace NatTrans0

open NatTrans (lift val_cast lift_val lift_lift succ_cast succ_val succ_wrap)

variable {M n : ℕ} [NeZero M]

/-- The conditions of section 8 on a list with one split mark (see the head of this file). -/
structure IsSplit (D : NatTrans0 M n) : Prop where
  even : M % 2 = 0
  four : 4 ≤ M
  unit : ∀ x, x + 1 < M → ¬ D.Bare x → Nat.Coprime (D.Stepn x) M
  last_mark : ¬ D.Bare (M - 1)
  last_step : D.Stepn (M - 1) + 2 = M
  first_mark : ¬ D.Bare 0
  P0 : D.Pn 0 = 0
  P1 : D.Pn 1 = 1
  Plast : D.Pn (M - 1) = 2

variable (D : NatTrans0 M n) (H : D.IsSplit)

/-- The closing mark. -/
def c0 : Fin n := ⟨D.Cn (M - 1), D.Cn_lt _ (by have := H.four; omega) H.last_mark⟩

/-- The first mark. -/
def c1 : Fin n := ⟨D.Cn 0, D.Cn_lt _ (by have := H.four; omega) H.first_mark⟩

omit [NeZero M] in
private theorem neg_one_cast (hM : 1 ≤ M) : (-1 : ZMod M) = ((M - 1 : ℕ) : ZMod M) := by
  rw [Nat.cast_sub hM, ZMod.natCast_self]; simp

omit [NeZero M] in
private theorem neg_one_val (hM : 1 ≤ M) : (-1 : ZMod M).val = M - 1 := by
  rw [neg_one_cast hM, val_cast (by omega)]

omit [NeZero M] in
private theorem one_val (hM : 2 ≤ M) : (1 : ZMod M).val = 1 := by
  have h1 : (1 : ZMod M) = ((1 : ℕ) : ZMod M) := by simp
  rw [h1, val_cast (by omega)]

theorem mpos_c0 : D.mpos (c0 D H) = -1 := by
  have h4 := H.four
  apply ZMod.val_injective
  rw [D.mpos_val, neg_one_val (by omega)]
  exact D.Mposn_Cn _ (by omega) H.last_mark

/-- The list ends with `2`: the value at the closing mark. -/
theorem P_c0 : D.toTransData0.P (D.toTransData0.mpos (c0 D H)) = 2 := by
  have h4 := H.four
  show lift D.Pn (D.mpos (c0 D H)) = 2
  rw [mpos_c0 D H]
  unfold lift
  rw [neg_one_val (by omega), H.Plast, Nat.cast_ofNat]

theorem step_c0 :
    D.toTransData0.P (D.toTransData0.mpos (c0 D H) + 1) -
      D.toTransData0.P (D.toTransData0.mpos (c0 D H)) = -2 := by
  have h4 := H.four
  show lift D.Pn (D.mpos (c0 D H) + 1) - lift D.Pn (D.mpos (c0 D H)) = -2
  rw [D.step_eq, mpos_c0 D H, neg_one_val (by omega)]
  have h := congrArg (Nat.cast : ℕ → ZMod M) H.last_step
  push_cast at h
  rw [ZMod.natCast_self] at h
  linear_combination h

theorem unit_ne (c : Fin n) (hc : c ≠ c0 D H) :
    IsUnit (D.toTransData0.P (D.toTransData0.mpos c + 1) -
      D.toTransData0.P (D.toTransData0.mpos c)) := by
  have h4 := H.four
  show IsUnit (lift D.Pn (D.mpos c + 1) - lift D.Pn (D.mpos c))
  rw [D.step_eq, D.mpos_val]
  refine (ZMod.isUnit_iff_coprime _ _).mpr (H.unit _ ?_ (D.Mposn_mark _ c.isLt))
  have h1 := D.Mposn_lt _ c.isLt
  have h2 : D.Mposn c.val ≠ M - 1 := by
    intro h
    apply hc
    apply Fin.ext
    show c.val = D.Cn (M - 1)
    rw [← h, D.Cn_Mposn _ c.isLt]
  omega

/-- The system of a list with the conditions `IsSplit` is split at the closing mark. -/
theorem split_sys : D.toTransData0.sys.Split (Sum.inr (c0 D H)) 0 1 :=
  TransData0.split _ _ (Nat.dvd_of_mod_eq_zero H.even) (unit_ne D H) (step_c0 D H)

/-- The local pattern around the wrap of the list. -/
theorem pattern_sys :
    D.toTransData0.sys.a 0 (Sum.inl 2) = Sum.inr (c0 D H) ∧
    (D.toTransData0.sys.a 0)^[4] (Sum.inl 2) = Sum.inl 1 ∧
    (D.toTransData0.sys.a 0)^[3] (Sum.inl 2) = Sum.inr (c1 D H) ∧
    D.toTransData0.sys.a 1 (Sum.inr (c0 D H)) = Sum.inl 1 ∧
    D.toTransData0.sys.a 1 (Sum.inl 1) = Sum.inr (c1 D H) ∧
    D.toTransData0.sys.a 1 (Sum.inr (c1 D H)) = Sum.inl 2 := by
  have h4 := H.four
  apply TransData0.pattern
  · show lift D.Pn 0 = 0
    unfold lift
    rw [ZMod.val_zero, H.P0, Nat.cast_zero]
  · show lift D.Pn 1 = 1
    unfold lift
    rw [one_val (by omega), H.P1, Nat.cast_one]
  · show lift D.Pn (-1) = 2
    unfold lift
    rw [neg_one_val (by omega), H.Plast, Nat.cast_ofNat]
  · show D.mark 0 = some (c1 D H)
    rw [D.mark_some, ZMod.val_zero]
    exact ⟨H.first_mark, rfl⟩
  · show D.mark (-1) = some (c0 D H)
    rw [D.mark_some, neg_one_val (by omega)]
    exact ⟨H.last_mark, rfl⟩

/-- A list with the conditions `IsSplit`, `n` odd and at least `3`: a rotation system of
`K_{M+2,M,n}` with `(M + 2)(M + n) / 2 + M n` faces. -/
theorem tight2 (D : NatTrans0 M n) (H : D.IsSplit) (hn : n % 2 = 1) (hn3 : 3 ≤ n) :
    ∃ R : Rot (M + 2) M n, 2 * R.faces = (M + 2) * (M + n) + 2 * (M * n) := by
  classical
  have h4 := H.four
  have heven := H.even
  obtain ⟨e1, e4, e3, f1, f2, f3⟩ := pattern_sys D H
  have hcard : Fintype.card (ZMod M ⊕ Fin n) = M + n := by
    rw [Fintype.card_sum, ZMod.card, Fintype.card_fin]
  obtain ⟨S', hS', hsurv⟩ := Sys.repair2 D.toTransData0.sys 0 1 (Sum.inl 2)
    (by rw [e1]; exact split_sys D H)
    (by rw [hcard]; omega) (by rw [hcard]; omega)
    (by rw [e1, e4]; exact f1) (by rw [e4, e3]; exact f2) (by rw [e3]; exact f3)
  let e0 : ZMod M ≃ Fin M := Fintype.equivFinOfCardEq (ZMod.card M)
  let e : ZMod M ⊕ Fin n ≃ Fin M ⊕ Fin n := Equiv.sumCongr e0 (Equiv.refl _)
  have hD : ∀ (b : Fin M) (c : Fin n),
      ∃ r', S'.a r' (e.symm (Sum.inl b)) = e.symm (Sum.inr c) := by
    intro b c
    obtain ⟨r', hr'⟩ := hsurv (e0.symm b - D.toTransData0.P (D.toTransData0.mpos c))
      (Sum.inl (e0.symm b))
    refine ⟨r', ?_⟩
    show S'.a r' (Sum.inl (e0.symm b)) = Sum.inr c
    rw [hr']
    exact D.toTransData0.diag _ _
  choose Dd hDd using hD
  have hl : Fintype.card (Option (Option (ZMod M))) = M + 2 := by
    rw [Fintype.card_option, Fintype.card_option, ZMod.card]
  exact diagonals (by omega) (by omega) (by omega) hl S' hS' e Dd hDd

end NatTrans0

/-- There is a list on `ZMod M` with `n` marks that satisfies the conditions of section 8. -/
def HasSplit (M n : ℕ) : Prop := ∃ (_ : NeZero M) (D : NatTrans0 M n), D.IsSplit

theorem HasSplit.tight2 {M n : ℕ} (h : HasSplit M n) (hn : n % 2 = 1) (hn3 : 3 ≤ n) :
    ∃ R : Rot (M + 2) M n, 2 * R.faces = (M + 2) * (M + n) + 2 * (M * n) := by
  obtain ⟨_, D, H⟩ := h
  exact NatTrans0.tight2 D H hn hn3

end WhiteGenus
