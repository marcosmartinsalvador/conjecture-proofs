import conjectures.white_genus.NatTrans

/-!
# `m ≡ 2 (mod 4)`, `n ≡ 3 (mod 4)`: a translated system with three half-turns

Put `h = m / 2` (odd, `h ≥ 3`) and `j = (m - 3 - n) / 2` (even, `0 ≤ j ≤ h - 3`). The
translated system on `ZMod (2 h)` with `n = 2 h - 3 - 2 j` marks (`NatTrans (2 * h) n`):

* the list `P = (0, 1, …, h - 2, 2h - 2, 2h - 1, h - 1, 2h - 3, 2h - 4, …, h)`;
* step sizes: `+1` at the positions `0, …, h - 3`; `h` at `h - 2`; `+1` at `h - 1`; `h` at `h`;
  `h - 2` at `h + 1`; `-1` at `h + 2, …, 2h - 2`; `h` at `2h - 1` (the closing step);
* the three steps of size `h` are bare and paired with themselves (`h + h = 0`);
* `μ` swaps `x` and `x + h + 1` for `1 ≤ x ≤ j` (sizes `+1` and `-1`) and fixes the rest;
* all other positions are marked; their steps `+1`, `-1`, `h - 2` are coprime to `2 h`
  (`h` is odd);
* `cy = cyinv = τ`, the involution that swaps `x` and `x + h + 1` for the even `x` with
  `2 ≤ x ≤ j`; then `μ (τ x) + 1 = τ (x + 1)` for every `x` (`j` is even).

This replaces the switching step of PROOF.md, section 7: because the three half-turn steps
are their own partners, the number of other bare pairs is even and no switch is needed.
(The formulas were tested for all odd `h ≤ 45` and all `j`.)
For `h = 3`, `j = 0` this is a system of `K_{6,6,3}`.
-/

set_option linter.unusedVariables false

namespace WhiteGenus

private def h3Pn (h x : ℕ) : ℕ :=
  if x + 2 ≤ h then x else if x + 1 = h then 2 * h - 2 else if x = h then 2 * h - 1
  else if x = h + 1 then h - 1 else 3 * h - 1 - x

private def h3Posn (h v : ℕ) : ℕ :=
  if v + 2 ≤ h then v else if v + 1 = h then h + 1 else if v + 3 ≤ 2 * h then 3 * h - 1 - v
  else if v + 2 = 2 * h then h - 1 else h

private def h3Stepn (h x : ℕ) : ℕ :=
  if x + 3 ≤ h then 1 else if x + 2 = h then h else if x + 1 = h then 1 else if x = h then h
  else if x = h + 1 then h - 2 else if x + 2 ≤ 2 * h then 2 * h - 1 else h

private def h3Mun (h j x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ j then x + h + 1 else if h + 2 ≤ x ∧ x ≤ h + 1 + j then x - h - 1 else x

private def h3Taun (h j x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ j ∧ x % 2 = 0 then x + h + 1
  else if h + 2 ≤ x ∧ x ≤ h + 1 + j ∧ x % 2 = 0 then x - h - 1 else x

private def h3Bare (h j x : ℕ) : Prop :=
  (1 ≤ x ∧ x ≤ j) ∨ (h + 2 ≤ x ∧ x ≤ h + 1 + j) ∨ x + 2 = h ∨ x = h ∨ x + 1 = 2 * h

private def h3Cn (h j x : ℕ) : ℕ :=
  if x = 0 then 0 else if x + 3 ≤ h then x - j else if x + 1 = h then h - 2 - j
  else if x = h + 1 then h - 1 - j else x - 2 * j - 2

private def h3Mposn (h j c : ℕ) : ℕ :=
  if c = 0 then 0 else if c + 3 + j ≤ h then c + j else if c + 2 + j = h then h - 1
  else if c + 1 + j = h then h + 1 else c + 2 * j + 2

private lemma h3Stepn_plus {h x : ℕ} (hx : x + 3 ≤ h) : h3Stepn h x = 1 := by
  unfold h3Stepn; rw [if_pos hx]

private lemma h3Stepn_minus {h x : ℕ} (h1 : h + 2 ≤ x) (h2 : x + 2 ≤ 2 * h) :
    h3Stepn h x = 2 * h - 1 := by
  unfold h3Stepn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h2]

private lemma h3Stepn_half {h x : ℕ} (hh : 3 ≤ h) (hx : x + 2 = h ∨ x = h ∨ x + 1 = 2 * h) :
    h3Stepn h x = h := by
  unfold h3Stepn
  rcases hx with hx | hx | hx
  · rw [if_neg (by omega), if_pos hx]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hx]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]

private lemma h3Mun_plus {h j x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ j) : h3Mun h j x = x + h + 1 := by
  unfold h3Mun; rw [if_pos ⟨h1, h2⟩]

private lemma h3Mun_minus {h j x : ℕ} (h0 : j + 3 ≤ h) (h1 : h + 2 ≤ x) (h2 : x ≤ h + 1 + j) :
    h3Mun h j x = x - h - 1 := by
  unfold h3Mun; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]

private lemma h3Mun_fix {h j x : ℕ} (h1 : x < 1 ∨ j < x) (h2 : x < h + 2 ∨ h + 1 + j < x) :
    h3Mun h j x = x := by
  unfold h3Mun; rw [if_neg (by omega), if_neg (by omega)]

private lemma h3_Pn_lt (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h3Pn h x < 2 * h := by
  intro x hx; unfold h3Pn; split_ifs <;> first | omega | contradiction

private lemma h3_Posn_lt (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h3Posn h x < 2 * h := by
  intro x hx; unfold h3Posn; split_ifs <;> first | omega | contradiction

private lemma h3_Posn_Pn (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h3Posn h (h3Pn h x) = x := by
  intro x hx; unfold h3Posn h3Pn; split_ifs <;> first | omega | contradiction

private lemma h3_Pn_Posn (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h3Pn h (h3Posn h x) = x := by
  intro x hx; unfold h3Pn h3Posn; split_ifs <;> first | omega | contradiction

private lemma h3_step (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x + 1 < 2 * h →
      h3Pn h (x + 1) = h3Pn h x + h3Stepn h x ∨ h3Pn h (x + 1) + 2 * h = h3Pn h x + h3Stepn h x := by
  intro x hx; unfold h3Pn h3Stepn; split_ifs <;> first | omega | contradiction

private lemma h3_step_wrap (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    h3Pn h 0 = h3Pn h (2 * h - 1) + h3Stepn h (2 * h - 1) ∨
      h3Pn h 0 + 2 * h = h3Pn h (2 * h - 1) + h3Stepn h (2 * h - 1) := by
  unfold h3Pn h3Stepn; split_ifs <;> first | omega | contradiction

private lemma h3_Mun_lt (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h3Mun h j x < 2 * h := by
  intro x hx; unfold h3Mun; split_ifs <;> first | omega | contradiction

private lemma h3_Mun_inv (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h3Mun h j (h3Mun h j x) = x := by
  intro x hx; unfold h3Mun; split_ifs <;> first | omega | contradiction

private lemma h3_Mun_mark (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → ¬ h3Bare h j x → h3Mun h j x = x := by
  intro x hx hb; unfold h3Bare at hb; unfold h3Mun; split_ifs <;> first | omega | contradiction

private lemma h3_Mun_bare (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h3Bare h j x →
      h3Bare h j (h3Mun h j x) ∧ h3Stepn h (h3Mun h j x) + h3Stepn h x = 2 * h := by
  intro x hx hb
  unfold h3Bare at hb
  rcases hb with hb | hb | hb | hb | hb
  · rw [h3Mun_plus hb.1 hb.2, h3Stepn_minus (x := x + h + 1) (by omega) (by omega),
      h3Stepn_plus (x := x) (by omega)]
    unfold h3Bare; omega
  · rw [h3Mun_minus hj hb.1 hb.2, h3Stepn_plus (x := x - h - 1) (by omega),
      h3Stepn_minus (x := x) (by omega) (by omega)]
    unfold h3Bare; omega
  all_goals
    rw [h3Mun_fix (j := j) (x := x) (by omega) (by omega),
      h3Stepn_half (x := x) (by omega) (by omega)]
    unfold h3Bare; omega

private lemma h3_Cn_lt (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → ¬ h3Bare h j x → h3Cn h j x < 2 * h - 3 - 2 * j := by
  intro x hx hb; unfold h3Bare at hb; unfold h3Cn; split_ifs <;> first | omega | contradiction

private lemma h3_Mposn_Cn (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → ¬ h3Bare h j x → h3Mposn h j (h3Cn h j x) = x := by
  intro x hx hb; unfold h3Bare at hb; unfold h3Mposn h3Cn; split_ifs <;> first | omega | contradiction

private lemma h3_Mposn_lt (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ c, c < 2 * h - 3 - 2 * j → h3Mposn h j c < 2 * h := by
  intro c hc; unfold h3Mposn; split_ifs <;> first | omega | contradiction

private lemma h3_Mposn_mark (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ c, c < 2 * h - 3 - 2 * j → ¬ h3Bare h j (h3Mposn h j c) := by
  intro c hc; unfold h3Bare h3Mposn; split_ifs <;> first | omega | contradiction

private lemma h3_Cn_Mposn (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ c, c < 2 * h - 3 - 2 * j → h3Cn h j (h3Mposn h j c) = c := by
  intro c hc; unfold h3Cn h3Mposn; split_ifs <;> first | omega | contradiction

private lemma h3_unit (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → ¬ h3Bare h j x → Nat.Coprime (h3Stepn h x) (2 * h) := by
  intro x hx hb
  unfold h3Bare at hb
  unfold h3Stepn
  split_ifs <;> first
    | exact Nat.coprime_one_left _
    | exact coprime_half_sub_two h ho (by omega)
    | exact coprime_pred_double h (by omega)
    | (exfalso; omega)

private lemma h3_Taun_lt (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h3Taun h j x < 2 * h := by
  intro x hx; unfold h3Taun; split_ifs <;> first | omega | contradiction

private lemma h3_Taun_inv (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h3Taun h j (h3Taun h j x) = x := by
  intro x hx; unfold h3Taun; split_ifs <;> first | omega | contradiction

private lemma h3_cyc (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x + 1 < 2 * h → h3Mun h j (h3Taun h j x) + 1 = h3Taun h j (x + 1) := by
  intro x hx; unfold h3Mun h3Taun; split_ifs <;> first | omega | contradiction

private lemma h3_cyc_wrap (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    h3Mun h j (h3Taun h j (2 * h - 1)) + 1 = 2 * h := by
  unfold h3Mun h3Taun; split_ifs <;> first | omega | contradiction

private lemma h3_Taun_zero (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    h3Taun h j 0 = 0 := by
  unfold h3Taun; split_ifs <;> first | omega | contradiction

/-- The translated system with three half-turns. -/
private def h3Data (h j : ℕ) (ho : h % 2 = 1) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    NatTrans (2 * h) (2 * h - 3 - 2 * j) where
  Pn := h3Pn h
  Posn := h3Posn h
  Stepn := h3Stepn h
  Mun := h3Mun h j
  Taun := h3Taun h j
  Tinv := h3Taun h j
  Bare := h3Bare h j
  dec := fun x => by unfold h3Bare; infer_instance
  Cn := h3Cn h j
  Mposn := h3Mposn h j
  Pn_lt := h3_Pn_lt h j ho hj hje
  Posn_lt := h3_Posn_lt h j ho hj hje
  Posn_Pn := h3_Posn_Pn h j ho hj hje
  Pn_Posn := h3_Pn_Posn h j ho hj hje
  step := h3_step h j ho hj hje
  step_wrap := h3_step_wrap h j ho hj hje
  Mun_lt := h3_Mun_lt h j ho hj hje
  Mun_inv := h3_Mun_inv h j ho hj hje
  Mun_mark := h3_Mun_mark h j ho hj hje
  Mun_bare := h3_Mun_bare h j ho hj hje
  Cn_lt := h3_Cn_lt h j ho hj hje
  Mposn_Cn := h3_Mposn_Cn h j ho hj hje
  Mposn_lt := h3_Mposn_lt h j ho hj hje
  Mposn_mark := h3_Mposn_mark h j ho hj hje
  Cn_Mposn := h3_Cn_Mposn h j ho hj hje
  unit := h3_unit h j ho hj hje
  Taun_lt := h3_Taun_lt h j ho hj hje
  Tinv_lt := h3_Taun_lt h j ho hj hje
  Taun_Tinv := h3_Taun_inv h j ho hj hje
  cyc := h3_cyc h j ho hj hje
  cyc_wrap := h3_cyc_wrap h j ho hj hje
  Taun_zero := h3_Taun_zero h j ho hj hje

/-- `m ≡ 2 (mod 4)`, `n ≡ 3 (mod 4)`, `n ≤ m`: a rotation system of `K_{m,m,n}` with
`m (m + n) / 2 + m n` faces. -/
theorem half_three (m n : ℕ) (hm : m % 4 = 2) (hn : n % 4 = 3) (hnm : n ≤ m) :
    ∃ R : Rot m m n, 2 * R.faces = m * (m + n) + 2 * (m * n) := by
  obtain ⟨h, rfl⟩ : ∃ h, m = 2 * h := ⟨m / 2, by omega⟩
  obtain ⟨j, hjn⟩ : ∃ j, n = 2 * h - 3 - 2 * j := ⟨(2 * h - 3 - n) / 2, by omega⟩
  subst hjn
  have : NeZero (2 * h) := ⟨by omega⟩
  exact (h3Data h j (by omega) (by omega) (by omega)).tight (by omega)

end WhiteGenus
