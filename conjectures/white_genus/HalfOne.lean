import conjectures.white_genus.NatTrans

/-!
# `m ≡ 2 (mod 4)`, `m ≥ 10`, `n ≡ 1 (mod 4)`, `n ≥ 5`: a translated system with one half-turn

Put `h = m / 2` (odd, `h ≥ 5`) and `j = (m - 1 - n) / 2` (even, `0 ≤ j ≤ h - 3`). The
translated system on `ZMod (2 h)` with `n = 2 h - 1 - 2 j` marks (`NatTrans (2 * h) n`):

* the list `P = (0, h - 2, h - 1, 1, 2, …, h - 3, 2h - 1, 2h - 2, …, h)` (the list of
  PROOF.md, section 7, for `n = m - 1`);
* step sizes: `h - 2` at the position `0`; `+1` at `1`; `h + 2 = -(h - 2)` at `2`; `+1` at
  `3, …, h - 2`; `h + 2` at `h - 1`; `-1` at `h, …, 2h - 2`; `h` at `2h - 1` (the closing step);
* the closing step is bare and paired with itself (`h + h = 0`);
* for `j ≥ 2`, `μ` swaps `x` and `x + h - 1` for `x = 1` and for `3 ≤ x ≤ j + 1` (sizes `+1`
  and `-1`); it fixes the rest;
* all other positions are marked; their steps `+1`, `-1`, `h - 2`, `h + 2` are coprime to
  `2 h` (`h` is odd);
* `cy = cyinv = τ`, the involution that (for `j ≥ 2`) swaps `x` and `x + h - 1` for `x = 2`
  and for the odd `x` with `3 ≤ x ≤ j + 1`; then `μ (τ x) + 1 = τ (x + 1)` for every `x`
  (`j` is even).

As in `HalfThree.lean`, no switching step is needed: the half-turn step is its own partner
and the number of other bare pairs is even.
(The formulas were tested for all odd `h` with `5 ≤ h ≤ 45` and all `j`.)
-/

set_option linter.unusedVariables false

namespace WhiteGenus

private def h1Pn (h x : ℕ) : ℕ :=
  if x = 0 then 0 else if x = 1 then h - 2 else if x = 2 then h - 1 else if x < h then x - 2
  else 3 * h - 1 - x

private def h1Posn (h v : ℕ) : ℕ :=
  if v = 0 then 0 else if v + 3 ≤ h then v + 2 else if v + 2 = h then 1 else if v + 1 = h then 2
  else 3 * h - 1 - v

private def h1Stepn (h x : ℕ) : ℕ :=
  if x = 0 then h - 2 else if x = 1 then 1 else if x = 2 then h + 2 else if x + 2 ≤ h then 1
  else if x + 1 = h then h + 2 else if x + 2 ≤ 2 * h then 2 * h - 1 else h

private def h1Mun (h j x : ℕ) : ℕ :=
  if (x = 1 ∧ 2 ≤ j) ∨ (3 ≤ x ∧ x ≤ j + 1) then x + h - 1
  else if (x = h ∧ 2 ≤ j) ∨ (h + 2 ≤ x ∧ x ≤ h + j) then x + 1 - h else x

private def h1Taun (h j x : ℕ) : ℕ :=
  if (x = 2 ∧ 2 ≤ j) ∨ (3 ≤ x ∧ x ≤ j + 1 ∧ x % 2 = 1) then x + h - 1
  else if (x = h + 1 ∧ 2 ≤ j) ∨ (h + 2 ≤ x ∧ x ≤ h + j ∧ x % 2 = 1) then x + 1 - h else x

private def h1Bare (h j x : ℕ) : Prop :=
  (x = 1 ∧ 2 ≤ j) ∨ (3 ≤ x ∧ x ≤ j + 1) ∨ (x = h ∧ 2 ≤ j) ∨ (h + 2 ≤ x ∧ x ≤ h + j) ∨
    x + 1 = 2 * h

private def h1Cn (h j x : ℕ) : ℕ :=
  if j = 0 then x else if x = 0 then 0 else if x = 2 then 1 else if x + 1 ≤ h then x - j
  else if x = h + 1 then h - j else x - 2 * j

private def h1Mposn (h j c : ℕ) : ℕ :=
  if j = 0 then c else if c = 0 then 0 else if c = 1 then 2 else if c + 1 + j ≤ h then c + j
  else if c + j = h then h + 1 else c + 2 * j

private lemma h1Stepn_plus {h x : ℕ} (h1 : x = 1 ∨ 3 ≤ x) (h2 : x + 2 ≤ h) : h1Stepn h x = 1 := by
  unfold h1Stepn
  rcases h1 with h1 | h1
  · rw [if_neg (by omega), if_pos h1]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

private lemma h1Stepn_minus {h x : ℕ} (hh : 5 ≤ h) (h1 : h ≤ x) (h2 : x + 2 ≤ 2 * h) :
    h1Stepn h x = 2 * h - 1 := by
  unfold h1Stepn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h2]

private lemma h1Stepn_half {h x : ℕ} (hh : 5 ≤ h) (hx : x + 1 = 2 * h) : h1Stepn h x = h := by
  unfold h1Stepn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

private lemma h1Mun_plus {h j x : ℕ} (h1 : (x = 1 ∧ 2 ≤ j) ∨ (3 ≤ x ∧ x ≤ j + 1)) :
    h1Mun h j x = x + h - 1 := by
  unfold h1Mun; rw [if_pos h1]

private lemma h1Mun_minus {h j x : ℕ} (h0 : j + 3 ≤ h)
    (h1 : (x = h ∧ 2 ≤ j) ∨ (h + 2 ≤ x ∧ x ≤ h + j)) : h1Mun h j x = x + 1 - h := by
  unfold h1Mun; rw [if_neg (by omega), if_pos h1]

private lemma h1Mun_fix {h j x : ℕ} (h1 : ¬ ((x = 1 ∧ 2 ≤ j) ∨ (3 ≤ x ∧ x ≤ j + 1)))
    (h2 : ¬ ((x = h ∧ 2 ≤ j) ∨ (h + 2 ≤ x ∧ x ≤ h + j))) : h1Mun h j x = x := by
  unfold h1Mun; rw [if_neg h1, if_neg h2]

private lemma h1_Pn_lt (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h1Pn h x < 2 * h := by
  intro x hx; unfold h1Pn; split_ifs <;> first | omega | contradiction

private lemma h1_Posn_lt (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h1Posn h x < 2 * h := by
  intro x hx; unfold h1Posn; split_ifs <;> first | omega | contradiction

private lemma h1_Posn_Pn (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h1Posn h (h1Pn h x) = x := by
  intro x hx; unfold h1Posn h1Pn; split_ifs <;> first | omega | contradiction

private lemma h1_Pn_Posn (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h1Pn h (h1Posn h x) = x := by
  intro x hx; unfold h1Pn h1Posn; split_ifs <;> first | omega | contradiction

private lemma h1_step (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x + 1 < 2 * h →
      h1Pn h (x + 1) = h1Pn h x + h1Stepn h x ∨ h1Pn h (x + 1) + 2 * h = h1Pn h x + h1Stepn h x := by
  intro x hx; unfold h1Pn h1Stepn; split_ifs <;> first | omega | contradiction

private lemma h1_step_wrap (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    h1Pn h 0 = h1Pn h (2 * h - 1) + h1Stepn h (2 * h - 1) ∨
      h1Pn h 0 + 2 * h = h1Pn h (2 * h - 1) + h1Stepn h (2 * h - 1) := by
  unfold h1Pn h1Stepn; split_ifs <;> first | omega | contradiction

private lemma h1_Mun_lt (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h1Mun h j x < 2 * h := by
  intro x hx; unfold h1Mun; split_ifs <;> first | omega | contradiction

private lemma h1_Mun_inv (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h1Mun h j (h1Mun h j x) = x := by
  intro x hx; unfold h1Mun; split_ifs <;> first | omega | contradiction

private lemma h1_Mun_mark (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → ¬ h1Bare h j x → h1Mun h j x = x := by
  intro x hx hb; unfold h1Bare at hb; unfold h1Mun; split_ifs <;> first | omega | contradiction

private lemma h1_Mun_bare (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h1Bare h j x →
      h1Bare h j (h1Mun h j x) ∧ h1Stepn h (h1Mun h j x) + h1Stepn h x = 2 * h := by
  intro x hx hb
  unfold h1Bare at hb
  rcases hb with hb | hb | hb | hb | hb
  · rw [h1Mun_plus (j := j) (x := x) (by omega),
      h1Stepn_minus (x := x + h - 1) hh (by omega) (by omega),
      h1Stepn_plus (x := x) (by omega) (by omega)]
    unfold h1Bare; omega
  · rw [h1Mun_plus (j := j) (x := x) (by omega),
      h1Stepn_minus (x := x + h - 1) hh (by omega) (by omega),
      h1Stepn_plus (x := x) (by omega) (by omega)]
    unfold h1Bare; omega
  · rw [h1Mun_minus (j := j) (x := x) hj (by omega),
      h1Stepn_plus (x := x + 1 - h) (by omega) (by omega),
      h1Stepn_minus (x := x) hh (by omega) (by omega)]
    unfold h1Bare; omega
  · rw [h1Mun_minus (j := j) (x := x) hj (by omega),
      h1Stepn_plus (x := x + 1 - h) (by omega) (by omega),
      h1Stepn_minus (x := x) hh (by omega) (by omega)]
    unfold h1Bare; omega
  · rw [h1Mun_fix (j := j) (x := x) (by omega) (by omega), h1Stepn_half (x := x) hh hb]
    unfold h1Bare; omega

private lemma h1_Cn_lt (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → ¬ h1Bare h j x → h1Cn h j x < 2 * h - 1 - 2 * j := by
  intro x hx hb; unfold h1Bare at hb; unfold h1Cn; split_ifs <;> first | omega | contradiction

private lemma h1_Mposn_Cn (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → ¬ h1Bare h j x → h1Mposn h j (h1Cn h j x) = x := by
  intro x hx hb; unfold h1Bare at hb; unfold h1Mposn h1Cn; split_ifs <;> first | omega | contradiction

private lemma h1_Mposn_lt (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ c, c < 2 * h - 1 - 2 * j → h1Mposn h j c < 2 * h := by
  intro c hc; unfold h1Mposn; split_ifs <;> first | omega | contradiction

private lemma h1_Mposn_mark (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ c, c < 2 * h - 1 - 2 * j → ¬ h1Bare h j (h1Mposn h j c) := by
  intro c hc
  have key : ∀ y, h1Mposn h j c = y → ¬ h1Bare h j y := by
    intro y hy
    unfold h1Mposn at hy
    unfold h1Bare
    split_ifs at hy <;> omega
  exact key _ rfl

private lemma h1_Cn_Mposn (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ c, c < 2 * h - 1 - 2 * j → h1Cn h j (h1Mposn h j c) = c := by
  intro c hc; unfold h1Cn h1Mposn; split_ifs <;> first | omega | contradiction

private lemma h1_unit (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → ¬ h1Bare h j x → Nat.Coprime (h1Stepn h x) (2 * h) := by
  intro x hx hb
  unfold h1Bare at hb
  unfold h1Stepn
  split_ifs <;> first
    | exact Nat.coprime_one_left _
    | exact coprime_half_sub_two h ho (by omega)
    | exact coprime_half_add_two h ho
    | exact coprime_pred_double h (by omega)
    | (exfalso; omega)

private lemma h1_Taun_lt (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h1Taun h j x < 2 * h := by
  intro x hx; unfold h1Taun; split_ifs <;> first | omega | contradiction

private lemma h1_Taun_inv (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x < 2 * h → h1Taun h j (h1Taun h j x) = x := by
  intro x hx; unfold h1Taun; split_ifs <;> first | omega | contradiction

set_option maxHeartbeats 4000000 in
private lemma h1_cyc (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    ∀ x, x + 1 < 2 * h → h1Mun h j (h1Taun h j x) + 1 = h1Taun h j (x + 1) := by
  intro x hx
  have key : ∀ y z, h1Taun h j x = y → h1Taun h j (x + 1) = z → h1Mun h j y + 1 = z := by
    intro y z hy hz
    unfold h1Taun at hy hz
    unfold h1Mun
    split_ifs at hy hz <;> split_ifs <;> omega
  exact key _ _ rfl rfl

private lemma h1_cyc_wrap (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    h1Mun h j (h1Taun h j (2 * h - 1)) + 1 = 2 * h := by
  unfold h1Mun h1Taun; split_ifs <;> first | omega | contradiction

private lemma h1_Taun_zero (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    h1Taun h j 0 = 0 := by
  unfold h1Taun; rw [if_neg (by omega), if_neg (by omega)]

/-- The translated system with one half-turn. -/
private def h1Data (h j : ℕ) (ho : h % 2 = 1) (hh : 5 ≤ h) (hj : j + 3 ≤ h) (hje : j % 2 = 0) :
    NatTrans (2 * h) (2 * h - 1 - 2 * j) where
  Pn := h1Pn h
  Posn := h1Posn h
  Stepn := h1Stepn h
  Mun := h1Mun h j
  Taun := h1Taun h j
  Tinv := h1Taun h j
  Bare := h1Bare h j
  dec := fun x => by unfold h1Bare; infer_instance
  Cn := h1Cn h j
  Mposn := h1Mposn h j
  Pn_lt := h1_Pn_lt h j ho hh hj hje
  Posn_lt := h1_Posn_lt h j ho hh hj hje
  Posn_Pn := h1_Posn_Pn h j ho hh hj hje
  Pn_Posn := h1_Pn_Posn h j ho hh hj hje
  step := h1_step h j ho hh hj hje
  step_wrap := h1_step_wrap h j ho hh hj hje
  Mun_lt := h1_Mun_lt h j ho hh hj hje
  Mun_inv := h1_Mun_inv h j ho hh hj hje
  Mun_mark := h1_Mun_mark h j ho hh hj hje
  Mun_bare := h1_Mun_bare h j ho hh hj hje
  Cn_lt := h1_Cn_lt h j ho hh hj hje
  Mposn_Cn := h1_Mposn_Cn h j ho hh hj hje
  Mposn_lt := h1_Mposn_lt h j ho hh hj hje
  Mposn_mark := h1_Mposn_mark h j ho hh hj hje
  Cn_Mposn := h1_Cn_Mposn h j ho hh hj hje
  unit := h1_unit h j ho hh hj hje
  Taun_lt := h1_Taun_lt h j ho hh hj hje
  Tinv_lt := h1_Taun_lt h j ho hh hj hje
  Taun_Tinv := h1_Taun_inv h j ho hh hj hje
  cyc := h1_cyc h j ho hh hj hje
  cyc_wrap := h1_cyc_wrap h j ho hh hj hje
  Taun_zero := h1_Taun_zero h j ho hh hj hje

/-- `m ≡ 2 (mod 4)`, `m ≥ 10`, `n ≡ 1 (mod 4)`, `5 ≤ n ≤ m`: a rotation system of `K_{m,m,n}`
with `m (m + n) / 2 + m n` faces. -/
theorem half_one (m n : ℕ) (hm : m % 4 = 2) (hm10 : 10 ≤ m) (hn : n % 4 = 1) (hn5 : 5 ≤ n)
    (hnm : n ≤ m) :
    ∃ R : Rot m m n, 2 * R.faces = m * (m + n) + 2 * (m * n) := by
  obtain ⟨h, rfl⟩ : ∃ h, m = 2 * h := ⟨m / 2, by omega⟩
  obtain ⟨j, hjn⟩ : ∃ j, n = 2 * h - 1 - 2 * j := ⟨(2 * h - 1 - n) / 2, by omega⟩
  subst hjn
  have : NeZero (2 * h) := ⟨by omega⟩
  exact (h1Data h j (by omega) (by omega) (by omega) (by omega)).tight (by omega)

end WhiteGenus
