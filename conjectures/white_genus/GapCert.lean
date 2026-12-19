import conjectures.white_genus.GapCyc
import conjectures.white_genus.Split

/-!
# The system of the narrow gap is a split system (PROOF.md, section 3)

Setting of `GapData.lean`: `m = 2 h + 3`, `h ≥ 4`, `T = gapData h hh`, `S = gapSys h hh =
T.sys`. All the facts of `gap_system` are about this `S`.

* `S.Split (inl 2) 0 1`: `acyc` is `TransVar.acyc`, `quad` is `TransVar.quad`; `mcyc` at a
  mark is `TransVar.mcyc_inr`, at a residue `b ≠ 2` it is `gap_mcyc`; `mcyc₀` and `sep` are
  the first two parts of `gap_split`.
* the row `7` is in the cycle of the row `1` around the residue `2`: third part of
  `gap_split`.
* every pair (residue `b`, mark `c`) is consecutive in some row: `TransVar.diag`.
* the pattern: with `c₀ = inr 0` (the mark of the kind `0`) and `z = inr (2 h)` (the mark of
  the kind `2 h + 2`, the closing position): row `0` is `…, z, 0, c₀, 1, 2, …` and row `1`
  is `…, z, 1, c₀, 2, …`. The positions `0`, `1`, `2`, `2 h + 2` are outside the window, so
  their kinds are the positions; `0` and `2 h + 2` are marked, `1` is bare. Use
  `TransVar.a_some` (row `0`: the residue `0` at position `0`; row `1`: the residue `1` at
  position `0`), `TransVar.a_inr'` (with `i = 0` for `c₀`, `i = 2 h + 2` for `z`;
  `T.P (2 h + 2 + 1) = T.P 0 = 0`), `TransVar.a_none` (row `0`: the residue `1` at position
  `1`, followed by `P 2 = 2`).
* the symbol before `2` in row `0` is the residue `1` (position `1`, kind `1`, bare), and the
  symbol before `2` in row `7` is the residue `3`: `2 - 7 = 2 h - 2 = P (h + 5)`, so `2` has
  the position `h + 5` in row `7`; the position `h + 4` holds the residue
  `P (h + 4) + 7 = 2 h - 1 + 7 = 3`, whose word is `T_0` (`gapWn h 3 = 0`), with the digit
  `0` at the place `3 = (h + 4) - (h + 1)`: the kind is `h + 1`, bare. `TransVar.pred_inl`.
  (All tested by machine for `h = 4, …, 15`.)
-/

open Function

namespace WhiteGenus

private lemma gapt_eff_out (h x i : ℕ) (hi : i < h + 1 ∨ h + 5 < i) : gapEffn h x i = i := by
  unfold gapEffn; split_ifs with hc
  · omega
  · rfl

private lemma gapt_P0 (h : ℕ) : gapPn h 0 = 0 := by unfold gapPn; simp

theorem gap_system (h : ℕ) (hh : 4 ≤ h) :
    ∃ S : Sys (ZMod (2 * h + 3)) (ZMod (2 * h + 3) ⊕ Fin (2 * h + 1)),
      S.Split (Sum.inl 2) 0 1 ∧
      (∃ i : ℕ, (fun x => S.mate x (Sum.inl 2))^[i] 1 = 7) ∧
      (∀ b c, ∃ r, S.a r (Sum.inl b) = Sum.inr c) ∧
      (∃ z c₀, S.a 0 z = Sum.inl 0 ∧ S.a 0 (Sum.inl 0) = c₀ ∧ S.a 0 c₀ = Sum.inl 1 ∧
        S.a 0 (Sum.inl 1) = Sum.inl 2 ∧ S.a 1 z = Sum.inl 1 ∧ S.a 1 (Sum.inl 1) = c₀ ∧
        S.a 1 c₀ = Sum.inl 2) ∧
      (∃ b, S.a (S.mate 0 (Sum.inl 2)) (Sum.inl 2) = Sum.inl b) ∧
      (∃ b, S.a (S.mate 7 (Sum.inl 2)) (Sum.inl 2) = Sum.inl b) := by
  set T := gapData h hh with hT
  have hPv : ∀ i, (T.P i).val = gapPn h i.val := fun i => gapP_val h i
  have hposv : ∀ i, (T.pos i).val = gapPn h i.val := fun i => gapP_val h i
  have heffv : ∀ x i, (T.eff x i).val = gapEffn h x.val i.val := fun x i => gapEff_val h hh x i
  have hmposv : ∀ c, (T.mpos c).val = gapMposn h c.val := fun c => gapMpos_val h (by omega) c
  have hmn : ∀ i, T.mark i = none ↔ gapBare h i.val := fun i => gapMark_none
  have hms : ∀ i c, T.mark i = some c ↔ ¬ gapBare h i.val ∧ c.val = gapCn h i.val :=
    fun i c => gapMark_some
  have v0 : (0 : ZMod (2 * h + 3)).val = 0 := ZMod.val_zero
  have v1 : (1 : ZMod (2 * h + 3)).val = 1 := by
    rw [show (1 : ZMod (2 * h + 3)) = ((1 : ℕ) : ZMod (2 * h + 3)) by norm_cast,
      gap_val_cast (by omega)]
  have v2 : (2 : ZMod (2 * h + 3)).val = 2 := by
    rw [show (2 : ZMod (2 * h + 3)) = ((2 : ℕ) : ZMod (2 * h + 3)) by norm_cast,
      gap_val_cast (by omega)]
  have v7 : (7 : ZMod (2 * h + 3)).val = 7 := by
    rw [show (7 : ZMod (2 * h + 3)) = ((7 : ℕ) : ZMod (2 * h + 3)) by norm_cast,
      gap_val_cast (by omega)]
  have vz : ((2 * h + 2 : ℕ) : ZMod (2 * h + 3)).val = 2 * h + 2 := gap_val_cast (by omega)
  have v27 : ((2 : ZMod (2 * h + 3)) - 7).val = 2 * h - 2 := by
    have e : (2 : ZMod (2 * h + 3)) - 7 = ((2 * h - 2 : ℕ) : ZMod (2 * h + 3)) := by
      rw [eq_comm, eq_sub_iff_add_eq]
      have e1 : ((2 * h - 2 : ℕ) : ZMod (2 * h + 3)) + 7 = ((2 * h + 3 : ℕ) : ZMod (2 * h + 3)) + 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e1, ZMod.natCast_self, zero_add]
    rw [e, gap_val_cast (by omega)]
  have hzlt : 2 * h < 2 * h + 1 := by omega
  have h0lt : 0 < 2 * h + 1 := by omega
  refine ⟨T.sys, ⟨T.acyc, ?_, (gap_split h hh).1, (gap_split h hh).2.1, T.quad⟩,
    (gap_split h hh).2.2, fun b c => ⟨_, T.diag b c⟩, ?_, ?_, ?_⟩
  · intro v hv r t
    rcases v with b | c
    · exact gap_mcyc h hh b (fun e => hv (by rw [e])) r t
    · exact T.mcyc_inr c r t
  · refine ⟨Sum.inr ⟨2 * h, hzlt⟩, Sum.inr ⟨0, h0lt⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [T.a_inr' (i := ((2 * h + 2 : ℕ) : ZMod (2 * h + 3)))]
      · congr 1; apply ZMod.val_injective
        rw [add_zero, hPv, gap_val_add_one, vz, v0]
        simp only [lt_irrefl, ite_false]
        unfold gapPn; split_ifs <;> omega
      · apply ZMod.val_injective
        rw [add_zero, heffv, hPv, vz, hmposv]
        simp only
        unfold gapEffn gapPn gapMposn; split_ifs <;> omega
    · apply T.a_some
      rw [hms, sub_zero, heffv, hposv, v0]
      rw [gapt_P0, gapt_eff_out h _ 0 (by omega)]
      unfold gapBare gapCn; simp
    · rw [T.a_inr' (i := 0)]
      · congr 1; apply ZMod.val_injective
        rw [add_zero, hPv, zero_add, v1]
        unfold gapPn; split_ifs <;> omega
      · apply ZMod.val_injective
        rw [add_zero, heffv, hPv, v0, hmposv]
        unfold gapEffn gapPn gapMposn; simp only
        split_ifs <;> omega
    · rw [T.a_none]
      · congr 1; apply ZMod.val_injective
        rw [add_zero, hPv, sub_zero, gap_val_add_one, hposv, v1, v2]
        unfold gapPn; split_ifs <;> omega
      · rw [hmn, sub_zero, heffv, hposv, v1]
        unfold gapBare gapEffn gapPn; split_ifs <;> omega
    · rw [T.a_inr' (i := ((2 * h + 2 : ℕ) : ZMod (2 * h + 3)))]
      · congr 1; apply ZMod.val_injective
        rw [gap_val_add_one, hPv, gap_val_add_one, vz, v1]
        simp only [lt_irrefl, ite_false]
        unfold gapPn; split_ifs <;> omega
      · apply ZMod.val_injective
        rw [heffv, gap_val_add_one, hPv, vz, hmposv]
        simp only
        unfold gapEffn gapPn gapMposn; split_ifs <;> omega
    · apply T.a_some
      rw [hms, sub_self, heffv, hposv, v0, v1]
      rw [gapt_P0, gapt_eff_out h _ 0 (by omega)]
      unfold gapBare gapCn; simp
    · rw [T.a_inr' (i := 0)]
      · congr 1; apply ZMod.val_injective
        rw [gap_val_add_one, hPv, zero_add, v1, v2]
        unfold gapPn; split_ifs <;> omega
      · apply ZMod.val_injective
        rw [heffv, hmposv, v0]
        unfold gapEffn gapMposn; simp only; split_ifs <;> omega
  · refine ⟨_, T.pred_inl 0 2 ?_⟩
    rw [hmn, sub_zero, heffv, add_zero, hPv, gap_val_sub_one, hposv, v2]
    unfold gapBare gapEffn gapPn; split_ifs <;> omega
  · refine ⟨_, T.pred_inl 7 2 ?_⟩
    have hx : (T.pos (2 - 7) - 1).val = h + 4 := by
      rw [gap_val_sub_one, hposv, v27]; unfold gapPn; split_ifs <;> omega
    have hy : (T.P (T.pos (2 - 7) - 1) + 7).val = 3 := by
      rw [ZMod.val_add, hPv, hx, v7]
      rw [show gapPn h (h + 4) + 7 = 3 + (2 * h + 3) * 1 by unfold gapPn; split_ifs <;> omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmn, heffv, hx, hy]
    have hw : gapWn h 3 = 0 := by unfold gapWn; simp
    unfold gapEffn
    split_ifs with hc
    · rw [hw, show h + 4 - (h + 1) = 3 by omega]
      unfold gapBare; simp [gapD]
    · omega

end WhiteGenus
