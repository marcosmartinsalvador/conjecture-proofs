import conjectures.white_genus.OddKCyc
import conjectures.white_genus.Split

/-!
# The switched translated system is a split system (PROOF.md, section 2 with `k` odd)

Setting of `OddKData.lean`: `m = 2 h + 1`, `k` odd, `3 ≤ k ≤ h - 1`, `T = okData h k _ _`,
`S = okSys h k _ _ = T.sys`. All the facts of `ok_system` are about this `S`.

## `S.Split (inl 2) 0 1`

* `acyc`: `TransPre.acyc`. `quad`: `TransPre.quad`.
* `mcyc` at a mark: `TransPre.mcyc_inr`; at a residue `b ≠ 2`: `ok_mcyc` (`OddKCyc.lean`).
* Around the residue `2` (neither a head nor a tail, so `okMun h k 2 i = okMu0 h k i`).
  Write `row i = 2 - T.P i` for the row in which `2` has position `i`, `f = fun x => S.mate x
  (inl 2)`, and `Tn x = (okMu0 h k x + 1) % m`. `TransPre.mate_pos`: `f (row (μ 2 i + 1)) =
  row i`, so in positions `f` is the inverse of `Tn`. The rows `X = 0 = row 2` and
  `Y = 1 = row 1` (`P 2 = 2`, `P 1 = 1`).
  The positions split into two sets, `A` (`okInA h k x`) and its complement:
  - `A = [k+1, h+1] ∪ {even x, 2 ≤ x ≤ k} ∪ {h + j : j odd, 3 ≤ j ≤ k}`; in the order of `f`
    from `2`: `2, h+1, h, …, k+1, h+k, k-1, h+k-2, k-3, …, 4, h+3` (then back to `2`);
  - the complement, in the order of `f` from `1`: `1, 0, m-1, m-2, …, h+k+1, k, h+k-1, k-2,
    …, 5, h+4, 3, h+2` (then back to `1`).
  Facts in natural numbers, `x < m` (tested by machine for all odd `m ≤ 43`):
  - `okInA h k (Tn x) ↔ okInA h k x`; also `okInA h k (okMu0 h k ((x + 2 * h) % m)) ↔
    okInA h k x` (the map `x ↦ okMu0 (x - 1)` is the inverse of `Tn`, i.e. `f` in positions);
  - `okInA h k x → x ≠ 2 → okRkA h (Tn x) < okRkA h x`;
  - `¬ okInA h k x → x ≠ 1 → okRkB h (Tn x) < okRkB h x`;
  - `okInA h k 2`, `¬ okInA h k 1`, `¬ okInA h k 3`.
  (`Tn x` without the `%`: it is `okMu0 h k x + 1` for `x < 2 h`, and `Tn (2 h) = 0`.)
  `mcyc₀`: by strong induction on `okRkA` (resp. `okRkB`): every `row i` with `i` in `A` is
  `f^[j] X` for some `j` (if `i ≠ 2`: `row (Tn i)` is, and `f (row (Tn i)) = row i`); every
  `row i` with `i` outside `A` is `f^[j] Y`. Every row `r` is `row (T.pos (2 - r))`.
  `sep`: every `f^[j] X` is `row i` with `i` in `A` (induction on `j`; `f (row i) = row i'`
  with `Tn i' = i`, and `i'` is in `A` iff `i` is); `Y = row 1`, `1` is not in `A`, and `row`
  is injective.
* `∃ i, f^[i] 1 = -1`: `-1 = row 3` (`P 3 = 3`) and `3` is outside `A`.

## The other facts

* every pair (residue `b`, mark `c`) is consecutive in the row `b - T.P (T.mpos c)`
  (`TransPre.diag`);
* the pattern: with `c₀ = inr 0` (the mark at position `0`) and `z = inr (n - 1)` (the mark at
  position `m - 1 = 2 h`): row `0` is `…, z, 0, c₀, 1, 2, …` and row `1` is
  `…, z, 1, c₀, 2, …` (the positions `1`, `2` are bare; `T.P (2 h + 1) = T.P 0 = 0`);
  use `TransPre.a_some`, `TransPre.a_none`, `TransPre.a_inr`;
* the symbol before `2` in row `0` is the residue `1` (position `1`, bare) and the symbol
  before `2` in row `-1` is the residue `1` (position `2`, bare): `TransPre.pred_inl`.
-/

namespace WhiteGenus

def okInA (h k x : ℕ) : Prop :=
  (k + 1 ≤ x ∧ x ≤ h + 1) ∨ (2 ≤ x ∧ x ≤ k ∧ x % 2 = 0) ∨
    (h + 3 ≤ x ∧ x ≤ h + k ∧ (x - h) % 2 = 1)

instance (h k x : ℕ) : Decidable (okInA h k x) := by
  unfold okInA; infer_instance

def okRkA (h x : ℕ) : ℕ := if x = 2 then 0 else if x ≤ h + 1 then h + 2 - x else 2 * h + 2 - x

def okRkB (h x : ℕ) : ℕ :=
  if x = 1 then 0 else if x = 0 then 1 else if x ≤ h then h + 2 - x else 2 * h + 2 - x

private def oksTn (h k x : ℕ) : ℕ := if x = 2 * h then 0 else okMu0 h k x + 1

private def oksPre (h k x : ℕ) : ℕ := okMu0 h k (if x = 0 then 2 * h else x - 1)

private lemma oks_Tn_lt (h k x : ℕ) (hk : k + 1 ≤ h) (hx : x < 2 * h + 1) :
    oksTn h k x < 2 * h + 1 := by
  unfold oksTn okMu0; split_ifs <;> omega

private lemma oks_Pre_lt (h k x : ℕ) (hk : k + 1 ≤ h) (hx : x < 2 * h + 1) :
    oksPre h k x < 2 * h + 1 := by
  unfold oksPre okMu0; split_ifs <;> omega

private lemma oks_Tn_Pre (h k x : ℕ) (hk : k + 1 ≤ h) (hx : x < 2 * h + 1) :
    oksTn h k (oksPre h k x) = x := by
  unfold oksTn oksPre okMu0; split_ifs <;> omega

private lemma oks_inA_Tn (h k x : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1)
    (hx : x < 2 * h + 1) : okInA h k (oksTn h k x) ↔ okInA h k x := by
  unfold okInA oksTn okMu0; split_ifs <;> omega

private lemma oks_rkA (h k x : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1)
    (hx : x < 2 * h + 1) (hA : okInA h k x) (h2 : x ≠ 2) :
    okRkA h (oksTn h k x) < okRkA h x := by
  unfold okInA at hA; unfold okRkA oksTn okMu0; split_ifs <;> omega

private lemma oks_rkB (h k x : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1)
    (hx : x < 2 * h + 1) (hA : ¬ okInA h k x) (h1 : x ≠ 1) :
    okRkB h (oksTn h k x) < okRkB h x := by
  unfold okInA at hA; unfold okRkB oksTn okMu0; split_ifs <;> omega


section oksSec
variable (h k : ℕ)

private lemma oks_P (x : ℕ) (hx : x < 2 * h + 1) :
    okL h (okPn h) (x : ZMod (2 * h + 1)) = ((okPn h x : ℕ) : ZMod (2 * h + 1)) := by
  unfold okL; rw [ok_val_cast hx]

private lemma oks_cast_inj {x y : ℕ} (hx : x < 2 * h + 1) (hy : y < 2 * h + 1)
    (e : (x : ZMod (2 * h + 1)) = (y : ZMod (2 * h + 1))) : x = y := by
  rw [← ok_val_cast hx, ← ok_val_cast hy, e]

/-- `μ 2 x + 1` in natural numbers. -/
private lemma oks_mu2 (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (x : ℕ) (hx : x < 2 * h + 1) :
    okMu h k 2 (x : ZMod (2 * h + 1)) + 1 = ((oksTn h k x : ℕ) : ZMod (2 * h + 1)) := by
  have h2 : (2 : ZMod (2 * h + 1)).val = 2 := by
    rw [show (2 : ZMod (2 * h + 1)) = ((2 : ℕ) : ZMod (2 * h + 1)) by norm_cast,
      ok_val_cast (by omega)]
  unfold okMu
  rw [h2, ok_val_cast hx]
  have hm : okMun h k 2 x = okMu0 h k x := by
    have t2 : ¬ okTail 2 := by unfold okTail; omega
    have h2' : ¬ okHead 2 := by unfold okHead; omega
    unfold okMun; simp only [t2, h2', false_and, ite_false]
  rw [hm]
  unfold oksTn
  split_ifs with hx2
  · subst hx2
    have : okMu0 h k (2 * h) = 2 * h := by unfold okMu0; split_ifs <;> omega
    rw [this]; exact_mod_cast ok_self h
  · push_cast; rfl

end oksSec

/-- The switched translated system, with everything that is needed from it. -/
theorem ok_system (h k : ℕ) (hk : k + 1 ≤ h) (hk3 : 3 ≤ k) (hko : k % 2 = 1) :
    ∃ S : Sys (ZMod (2 * h + 1)) (ZMod (2 * h + 1) ⊕ Fin (2 * h + 1 - 2 * k)),
      S.Split (Sum.inl 2) 0 1 ∧
      (∃ i : ℕ, (fun x => S.mate x (Sum.inl 2))^[i] 1 = -1) ∧
      (∀ (b : ZMod (2 * h + 1)) (c : Fin (2 * h + 1 - 2 * k)),
        ∃ r, S.a r (Sum.inl b) = Sum.inr c) ∧
      (∃ z c₀ : ZMod (2 * h + 1) ⊕ Fin (2 * h + 1 - 2 * k),
        S.a 0 z = Sum.inl 0 ∧ S.a 0 (Sum.inl 0) = c₀ ∧ S.a 0 c₀ = Sum.inl 1 ∧
        S.a 0 (Sum.inl 1) = Sum.inl 2 ∧
        S.a 1 z = Sum.inl 1 ∧ S.a 1 (Sum.inl 1) = c₀ ∧ S.a 1 c₀ = Sum.inl 2) ∧
      (∃ b, S.a (S.mate 0 (Sum.inl 2)) (Sum.inl 2) = Sum.inl b) ∧
      (∃ b, S.a (S.mate (-1) (Sum.inl 2)) (Sum.inl 2) = Sum.inl b) := by
  have hk2 : 2 ≤ k := by omega
  set T := okData h k hk hk2 with hT
  have hP : ∀ x < 2 * h + 1, T.P (x : ZMod (2 * h + 1)) = ((okPn h x : ℕ) : ZMod (2 * h + 1)) := fun x hx => oks_P h x hx
  have hpos : ∀ x < 2 * h + 1, T.pos (x : ZMod (2 * h + 1)) = ((okPn h x : ℕ) : ZMod (2 * h + 1)) := fun x hx => oks_P h x hx
  let R : ℕ → ZMod (2 * h + 1) := fun x => 2 - T.P (x : ZMod (2 * h + 1))
  let f : ZMod (2 * h + 1) → ZMod (2 * h + 1) := fun x => T.sys.mate x (Sum.inl 2)
  -- the key step
  have hf : ∀ x < 2 * h + 1, f (R (oksTn h k x)) = R x := by
    intro x hx
    have := T.mate_pos 2 (x : ZMod (2 * h + 1))
    rw [show T.μ 2 (x : ZMod (2 * h + 1)) + 1 = ((oksTn h k x : ℕ) : ZMod (2 * h + 1)) from oks_mu2 h k hk hk3 x hx]
      at this
    exact this
  have hfP : ∀ x < 2 * h + 1, f (R x) = R (oksPre h k x) := by
    intro x hx
    have := hf _ (oks_Pre_lt h k x hk hx)
    rwa [oks_Tn_Pre h k x hk hx] at this
  have hRinj : ∀ x < 2 * h + 1, ∀ y < 2 * h + 1, R x = R y → x = y := by
    intro x hx y hy e
    have e2 : T.P (x : ZMod (2 * h + 1)) = T.P (y : ZMod (2 * h + 1)) := by
      have : (2 : ZMod (2 * h + 1)) - T.P x = 2 - T.P y := e
      linear_combination -this
    have e3 := congrArg T.pos e2
    rw [T.pos_P, T.pos_P] at e3
    exact oks_cast_inj h hx hy e3
  have hRall : ∀ r : ZMod (2 * h + 1), ∃ x < 2 * h + 1, R x = r := by
    intro r
    refine ⟨(T.pos (2 - r)).val, ZMod.val_lt _, ?_⟩
    show 2 - T.P _ = r
    rw [ZMod.natCast_zmod_val, T.P_pos]; ring
  have hR2 : R 2 = 0 := by
    show 2 - T.P ((2 : ℕ) : ZMod (2 * h + 1)) = 0
    rw [hP 2 (by omega), show okPn h 2 = 2 by unfold okPn; split_ifs <;> omega]
    push_cast; ring
  have hR1 : R 1 = 1 := by
    show 2 - T.P ((1 : ℕ) : ZMod (2 * h + 1)) = 1
    rw [hP 1 (by omega), show okPn h 1 = 1 by unfold okPn; split_ifs <;> omega]
    push_cast; ring
  have hR3 : R 3 = -1 := by
    show 2 - T.P ((3 : ℕ) : ZMod (2 * h + 1)) = -1
    rw [hP 3 (by omega), show okPn h 3 = 3 by unfold okPn; split_ifs <;> omega]
    push_cast; ring
  have hA : ∀ n, ∀ x < 2 * h + 1, okRkA h x = n → okInA h k x → ∃ j, f^[j] 0 = R x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hn hin
      by_cases h2 : x = 2
      · exact ⟨0, by rw [h2, hR2]; rfl⟩
      · have hlt := oks_rkA h k x hk hk3 hko hx hin h2
        obtain ⟨j, hj⟩ := ih _ (hn ▸ hlt) _ (oks_Tn_lt h k x hk hx) rfl
          ((oks_inA_Tn h k x hk hk3 hko hx).2 hin)
        exact ⟨j + 1, by rw [Function.iterate_succ_apply', hj, hf x hx]⟩
  have hB : ∀ n, ∀ x < 2 * h + 1, okRkB h x = n → ¬ okInA h k x → ∃ j, f^[j] 1 = R x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hn hin
      by_cases h1 : x = 1
      · exact ⟨0, by rw [h1, hR1]; rfl⟩
      · have hlt := oks_rkB h k x hk hk3 hko hx hin h1
        obtain ⟨j, hj⟩ := ih _ (hn ▸ hlt) _ (oks_Tn_lt h k x hk hx) rfl
          (fun h' => hin ((oks_inA_Tn h k x hk hk3 hko hx).1 h'))
        exact ⟨j + 1, by rw [Function.iterate_succ_apply', hj, hf x hx]⟩
  have hsep : ∀ j, ∃ x < 2 * h + 1, okInA h k x ∧ f^[j] 0 = R x := by
    intro j
    induction j with
    | zero => exact ⟨2, by omega, by unfold okInA; omega, by rw [hR2]; rfl⟩
    | succ j ih =>
      obtain ⟨x, hx, hin, hj⟩ := ih
      refine ⟨oksPre h k x, oks_Pre_lt h k x hk hx, ?_, ?_⟩
      · have := oks_inA_Tn h k (oksPre h k x) hk hk3 hko (oks_Pre_lt h k x hk hx)
        rw [oks_Tn_Pre h k x hk hx] at this
        exact this.1 hin
      · rw [Function.iterate_succ_apply', hj, hfP x hx]
  have hmark0 : ∀ x < 2 * h + 1, okBare h k x → T.mark (x : ZMod (2 * h + 1)) = none := by
    intro x hx hb
    show okMark h k hk _ = none
    rw [okMark_none, ok_val_cast hx]; exact hb
  have hn0 : 0 < 2 * h + 1 - 2 * k := by omega
  have hnz : 2 * h - 2 * k < 2 * h + 1 - 2 * k := by omega
  have hmk0 : T.mark (0 : ZMod (2 * h + 1)) = some ⟨0, hn0⟩ := by
    change okMark h k hk 0 = some ⟨0, hn0⟩
    rw [okMark_some, ZMod.val_zero]
    unfold okBare okCn; simp
  have hmpos0 : T.mpos ⟨0, hn0⟩ = 0 := by
    show ((okMposn h k 0 : ℕ) : ZMod (2 * h + 1)) = 0
    unfold okMposn; simp
  have hmposz : T.mpos ⟨2 * h - 2 * k, hnz⟩ + 1 = 0 := by
    show ((okMposn h k (2 * h - 2 * k) : ℕ) : ZMod (2 * h + 1)) + 1 = 0
    rw [show okMposn h k (2 * h - 2 * k) = 2 * h by unfold okMposn; split_ifs <;> omega]
    exact_mod_cast ok_self h
  have hP0 : T.P 0 = 0 := by
    have := hP 0 (by omega)
    rw [show okPn h 0 = 0 by unfold okPn; split_ifs <;> omega] at this
    simpa using this
  have hP1 : T.P 1 = 1 := by
    have := hP 1 (by omega)
    rw [show okPn h 1 = 1 by unfold okPn; split_ifs <;> omega] at this
    simpa using this
  have hP2 : T.P 2 = 2 := by
    have := hP 2 (by omega)
    rw [show okPn h 2 = 2 by unfold okPn; split_ifs <;> omega] at this
    exact_mod_cast this
  have hP3 : T.P 3 = 3 := by
    have := hP 3 (by omega)
    rw [show okPn h 3 = 3 by unfold okPn; split_ifs <;> omega] at this
    exact_mod_cast this
  have hpos0 : T.pos 0 = 0 := by have := T.pos_P 0; rwa [hP0] at this
  have hpos1 : T.pos 1 = 1 := by have := T.pos_P 1; rwa [hP1] at this
  have hpos2 : T.pos 2 = 2 := by have := T.pos_P 2; rwa [hP2] at this
  have hpos3 : T.pos 3 = 3 := by have := T.pos_P 3; rwa [hP3] at this
  have hm1 : T.mark 1 = none := by
    have := hmark0 1 (by omega) (by unfold okBare; omega)
    simpa using this
  have hm2 : T.mark 2 = none := by
    have := hmark0 2 (by omega) (by unfold okBare; omega)
    exact_mod_cast this
  refine ⟨T.sys, ⟨T.acyc, ?_, ?_, ?_, T.quad⟩, ?_, fun b c => ⟨_, T.diag b c⟩, ?_, ?_, ?_⟩
  · intro v hv r t
    rcases v with b | c
    · exact ok_mcyc h k hk hk3 hko b (fun e => hv (by rw [e])) r t
    · exact T.mcyc_inr c r t
  · intro r
    obtain ⟨x, hx, rfl⟩ := hRall r
    by_cases hin : okInA h k x
    · exact Or.inl (hA _ x hx rfl hin)
    · exact Or.inr (hB _ x hx rfl hin)
  · intro j e
    obtain ⟨x, hx, hin, hj⟩ := hsep j
    have e' : R x = R 1 := by rw [← hj, hR1]; exact e
    have := hRinj x hx 1 (by omega) e'
    subst this
    unfold okInA at hin; omega
  · obtain ⟨j, hj⟩ := hB _ 3 (by omega) rfl (by unfold okInA; omega)
    exact ⟨j, by rw [← hR3]; exact hj⟩
  · refine ⟨Sum.inr ⟨2 * h - 2 * k, hnz⟩, Sum.inr ⟨0, hn0⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [T.a_inr, hmposz, hP0, add_zero]
    · apply T.a_some; rw [sub_zero, hpos0, hmk0]
    · rw [T.a_inr, hmpos0, zero_add, hP1, add_zero]
    · rw [T.a_none (by rw [sub_zero, hpos1, hm1]), sub_zero, hpos1, add_zero]
      congr 1
      rw [show (1 : ZMod (2 * h + 1)) + 1 = 2 by norm_num, hP2]
    · rw [T.a_inr, hmposz, hP0, zero_add]
    · apply T.a_some; rw [sub_self, hpos0, hmk0]
    · rw [T.a_inr, hmpos0, zero_add, hP1]; norm_num
  · refine ⟨_, T.pred_inl 0 2 ?_⟩
    rw [sub_zero, hpos2, show (2 : ZMod (2 * h + 1)) - 1 = 1 by norm_num, hm1]
  · refine ⟨_, T.pred_inl (-1) 2 ?_⟩
    rw [show (2 : ZMod (2 * h + 1)) - -1 = 3 by norm_num, hpos3,
      show (3 : ZMod (2 * h + 1)) - 1 = 2 by norm_num, hm2]


end WhiteGenus
