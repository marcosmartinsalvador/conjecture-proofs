import conjectures.white_genus.QuadPair

/-!
# `4 ∣ m`, `n = m - 3`: a split list, and the start `K_{m+2,m,n}`

Put `h = m / 2` (even, `h ≥ 4`). The translated system on `ZMod (2 h)` with `n = 2 h - 3`
marks (`NatTrans0 (2 * h) n`) in which every step is marked except three half-turns:

* the list starts `0, 1, h + 1, h, h - 1, 2h - 1` and ends with `2`; the positions `6` and
  `7` hold `2h - 2, 2h - 3` if `4 ∣ h` and `h - 2, h - 3` otherwise; from the position `8` on
  the list runs in blocks of four consecutive values, going down, alternately in the lower
  half and in the upper half: at the position `x = 4 q + r` (`0 ≤ r ≤ 3`) it holds
  `h + 2 - 2 q - r` if `q + h / 2` is even and `2 h + 2 - 2 q - r` otherwise;
* step sizes: `+1` at the position `0`; `h` at `1`; `-1` at `2` and `3`; `h` at `4`; at `5`
  it is `-1` if `4 ∣ h` and `h - 1` otherwise; from `6` to `2h - 3` it is `h + 1` at the
  positions `≡ 3 (mod 4)` and `-1` at the others; `h` at `2h - 2`; `-2` at `2h - 1` (the
  closing step);
* the three steps of size `h` (positions `1`, `4`, `2h - 2`) are bare and paired with
  themselves; every other position is marked, and the pairing and its cycle certificate are
  the identity;
* the marked steps `+1`, `-1`, `h + 1`, `h - 1` are coprime to `2 h` (`h` is even); the closing
  step `-2` is marked and is the one split mark.

This list is not in the text (see the head of `QuadOne.lean`); it covers the one value
`n = m - 3` that the list of `QuadOne.lean` leaves out. It is a list as in `NatSplit.lean`
(`NatTrans0.IsSplit`), and `NatTrans0.tight2` gives a rotation system of `K_{m+2,m,m-3}`
whose faces are all triangles and quadrangles.
(The formulas were tested for all even `h` from `4` to `200`.)
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace WhiteGenus

private def q2Pn (h x : ℕ) : ℕ :=
  if x ≤ 1 then x else if x ≤ 4 then h + 3 - x else if x = 5 then 2 * h - 1
  else if x + 1 = 2 * h then 2
  else if x ≤ 7 then (if h % 4 = 0 then 2 * h + 4 - x else h + 4 - x)
  else if (x / 4 + h / 2) % 2 = 0 then h + 2 - 2 * (x / 4) - x % 4
  else 2 * h + 2 - 2 * (x / 4) - x % 4

private def q2Posn (h v : ℕ) : ℕ :=
  if v ≤ 1 then v else if v = 2 then 2 * h - 1
  else if h ≤ v + 1 ∧ v ≤ h + 1 then h + 3 - v
  else if v + 1 = 2 * h then 5
  else if h % 4 = 0 ∧ 2 * h ≤ v + 3 then 2 * h + 4 - v
  else if h % 4 = 2 ∧ h ≤ v + 3 ∧ v + 2 ≤ h then h + 4 - v
  else if v + 2 ≤ h then 2 * (h + 2 - v) - (3 * v + 2) % 4
  else 2 * (2 * h + 2 - v) - (3 * v + h) % 4

private def q2Stepn (h x : ℕ) : ℕ :=
  if x = 0 then 1 else if x = 1 then h else if x ≤ 3 then 2 * h - 1 else if x = 4 then h
  else if x + 1 = 2 * h then 2 * h - 2 else if x + 2 = 2 * h then h
  else if x = 5 then (if h % 4 = 0 then 2 * h - 1 else h - 1)
  else if x % 4 = 3 then h + 1 else 2 * h - 1

private def q2Bare (h x : ℕ) : Prop := x = 1 ∨ x = 4 ∨ x + 2 = 2 * h

private def q2Cn (h x : ℕ) : ℕ :=
  if x = 0 then 0 else if x ≤ 3 then x - 1 else if x + 3 ≤ 2 * h then x - 2 else 2 * h - 4

private def q2Mposn (h c : ℕ) : ℕ :=
  if c = 0 then 0 else if c ≤ 2 then c + 1 else if c + 5 ≤ 2 * h then c + 2 else 2 * h - 1

private lemma q2Stepn_zero {h : ℕ} : q2Stepn h 0 = 1 := by
  unfold q2Stepn; rw [if_pos rfl]

private lemma q2Stepn_half {h x : ℕ} (hh : 4 ≤ h) (hx : x = 1 ∨ x = 4 ∨ x + 2 = 2 * h) :
    q2Stepn h x = h := by
  unfold q2Stepn
  rcases hx with hx | hx | hx
  · rw [if_neg (by omega), if_pos hx]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hx]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos hx]

private lemma q2Stepn_last {h : ℕ} (hh : 4 ≤ h) : q2Stepn h (2 * h - 1) = 2 * h - 2 := by
  unfold q2Stepn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]

private lemma q2Pn_zero {h : ℕ} : q2Pn h 0 = 0 := by
  unfold q2Pn; rw [if_pos (by omega)]

private lemma q2Pn_one {h : ℕ} : q2Pn h 1 = 1 := by
  unfold q2Pn; rw [if_pos (by omega)]

private lemma q2Pn_last {h : ℕ} (hh : 4 ≤ h) : q2Pn h (2 * h - 1) = 2 := by
  unfold q2Pn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

set_option maxHeartbeats 1000000 in
private lemma q2_Pn_lt (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ x, x < 2 * h → q2Pn h x < 2 * h := by
  intro x hx; unfold q2Pn; split_ifs <;> (first
    | omega
    | contradiction
    | (rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with
          hr | hr | hr | hr <;>
        rcases (by omega : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3) with
          hs | hs | hs | hs <;> omega))

set_option maxHeartbeats 1000000 in
private lemma q2_Posn_lt (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ x, x < 2 * h → q2Posn h x < 2 * h := by
  intro x hx; unfold q2Posn; split_ifs <;> (first
    | omega
    | contradiction
    | (rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with
          hr | hr | hr | hr <;>
        rcases (by omega : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3) with
          hs | hs | hs | hs <;> omega))

set_option maxHeartbeats 4000000 in
private lemma q2_Posn_Pn (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ x, x < 2 * h → q2Posn h (q2Pn h x) = x := by
  intro x hx; unfold q2Pn; split_ifs <;> (unfold q2Posn; split_ifs <;> (first
    | omega
    | contradiction
    | (rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with
          hr | hr | hr | hr <;>
        rcases (by omega : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3) with
          hs | hs | hs | hs <;> omega)))

set_option maxHeartbeats 4000000 in
private lemma q2_Pn_Posn (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ x, x < 2 * h → q2Pn h (q2Posn h x) = x := by
  intro x hx; unfold q2Posn; split_ifs <;> (unfold q2Pn; split_ifs <;> (first
    | omega
    | contradiction
    | (rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with
          hr | hr | hr | hr <;>
        rcases (by omega : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3) with
          hs | hs | hs | hs <;> omega)))

set_option maxHeartbeats 4000000 in
private lemma q2_step (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ x, x + 1 < 2 * h →
      q2Pn h (x + 1) = q2Pn h x + q2Stepn h x ∨ q2Pn h (x + 1) + 2 * h = q2Pn h x + q2Stepn h x := by
  intro x hx
  generalize hq : q2Pn h (x + 1) = q
  unfold q2Pn q2Stepn
  split_ifs <;> first
    | omega
    | (subst hq; unfold q2Pn; split_ifs <;> (first
    | omega
    | contradiction
    | (rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with
          hr | hr | hr | hr <;>
        rcases (by omega : h % 4 = 0 ∨ h % 4 = 1 ∨ h % 4 = 2 ∨ h % 4 = 3) with
          hs | hs | hs | hs <;> omega)))

private lemma q2_step_wrap (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    q2Pn h 0 = q2Pn h (2 * h - 1) + q2Stepn h (2 * h - 1) ∨
      q2Pn h 0 + 2 * h = q2Pn h (2 * h - 1) + q2Stepn h (2 * h - 1) := by
  rw [q2Pn_zero, q2Pn_last hh, q2Stepn_last hh]; omega

private lemma q2_Mun_bare (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ x, x < 2 * h → q2Bare h x → q2Bare h x ∧ q2Stepn h x + q2Stepn h x = 2 * h := by
  intro x hx hb
  refine ⟨hb, ?_⟩
  unfold q2Bare at hb
  rw [q2Stepn_half hh hb]; omega

private lemma q2_Cn_lt (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ x, x < 2 * h → ¬ q2Bare h x → q2Cn h x < 2 * h - 3 := by
  intro x hx hb; unfold q2Bare at hb; unfold q2Cn; split_ifs <;> first | omega | contradiction

private lemma q2_Mposn_Cn (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ x, x < 2 * h → ¬ q2Bare h x → q2Mposn h (q2Cn h x) = x := by
  intro x hx hb; unfold q2Bare at hb; unfold q2Mposn q2Cn; split_ifs <;> first | omega | contradiction

private lemma q2_Mposn_lt (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ c, c < 2 * h - 3 → q2Mposn h c < 2 * h := by
  intro c hc; unfold q2Mposn; split_ifs <;> first | omega | contradiction

private lemma q2_Mposn_mark (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ c, c < 2 * h - 3 → ¬ q2Bare h (q2Mposn h c) := by
  intro c hc; unfold q2Mposn; split_ifs <;> (unfold q2Bare; omega)

private lemma q2_Cn_Mposn (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ c, c < 2 * h - 3 → q2Cn h (q2Mposn h c) = c := by
  intro c hc; unfold q2Cn q2Mposn; split_ifs <;> first | omega | contradiction

/-- The split list for `n = m - 3`. -/
private def q2Data (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) : NatTrans0 (2 * h) (2 * h - 3) where
  Pn := q2Pn h
  Posn := q2Posn h
  Stepn := q2Stepn h
  Mun := fun x => x
  Taun := fun x => x
  Tinv := fun x => x
  Bare := q2Bare h
  dec := fun x => by unfold q2Bare; infer_instance
  Cn := q2Cn h
  Mposn := q2Mposn h
  Pn_lt := q2_Pn_lt h he hh
  Posn_lt := q2_Posn_lt h he hh
  Posn_Pn := q2_Posn_Pn h he hh
  Pn_Posn := q2_Pn_Posn h he hh
  step := q2_step h he hh
  step_wrap := q2_step_wrap h he hh
  Mun_lt := fun x hx => hx
  Mun_inv := fun x hx => rfl
  Mun_mark := fun x hx hb => rfl
  Mun_bare := q2_Mun_bare h he hh
  Cn_lt := q2_Cn_lt h he hh
  Mposn_Cn := q2_Mposn_Cn h he hh
  Mposn_lt := q2_Mposn_lt h he hh
  Mposn_mark := q2_Mposn_mark h he hh
  Cn_Mposn := q2_Cn_Mposn h he hh
  Taun_lt := fun x hx => hx
  Tinv_lt := fun x hx => hx
  Taun_Tinv := fun x hx => rfl
  cyc := fun x hx => rfl
  cyc_wrap := by show 2 * h - 1 + 1 = 2 * h; omega
  Taun_zero := rfl

set_option maxHeartbeats 1000000 in
private lemma q2_unit (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) :
    ∀ x, x + 1 < 2 * h → ¬ q2Bare h x → Nat.Coprime (q2Stepn h x) (2 * h) := by
  intro x hx hb
  unfold q2Bare at hb
  have hc : ∀ s, q2Stepn h x = s → s = 1 ∨ s = h + 1 ∨ s = 2 * h - 1 ∨ s = h - 1 := by
    intro s hs; unfold q2Stepn at hs; split_ifs at hs <;> omega
  rcases hc _ rfl with hc | hc | hc | hc <;> rw [hc]
  · exact Nat.coprime_one_left _
  · exact coprime_half_succ h he
  · exact coprime_pred_double h (by omega)
  · exact coprime_half_pred h he (by omega)

private lemma q2_split (h : ℕ) (he : h % 2 = 0) (hh : 4 ≤ h) : (q2Data h he hh).IsSplit where
  even := by omega
  four := by omega
  unit := q2_unit h he hh
  last_mark := by show ¬ q2Bare h (2 * h - 1); unfold q2Bare; omega
  last_step := by
    show q2Stepn h (2 * h - 1) + 2 = 2 * h
    rw [q2Stepn_last hh]; omega
  first_mark := by show ¬ q2Bare h 0; unfold q2Bare; omega
  P0 := q2Pn_zero (h := h)
  P1 := q2Pn_one (h := h)
  Plast := q2Pn_last hh

/-- `4 ∣ m`, `m ≥ 8`, `n = m - 3`: the list of this file satisfies the conditions of
section 8. -/
theorem quad_top_split (m n : ℕ) (hm : m % 4 = 0) (hm8 : 8 ≤ m) (hn : n + 3 = m) :
    HasSplit m n := by
  obtain ⟨h, rfl⟩ : ∃ h, m = 2 * h := ⟨m / 2, by omega⟩
  obtain rfl : n = 2 * h - 3 := by omega
  exact ⟨⟨by omega⟩, _, q2_split h (by omega) (by omega)⟩

/-- `4 ∣ m`, `m ≥ 8`, `n = m - 3`: a rotation system of `K_{m+2,m,n}` whose faces are all
triangles and quadrangles. -/
theorem quad_top (m n : ℕ) (hm : m % 4 = 0) (hm8 : 8 ≤ m) (hn : n + 3 = m) :
    ∃ R : Rot (m + 2) m n, 2 * R.faces = (m + 2) * (m + n) + 2 * (m * n) :=
  (quad_top_split m n hm hm8 hn).tight2 (by omega) (by omega)

end WhiteGenus
