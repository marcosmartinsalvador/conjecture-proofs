import conjectures.white_genus.QuadPair

/-!
# `4 ∣ m`, `n ≡ 1 (mod 4)`, `5 ≤ n ≤ m - 7`: a split list, and the start `K_{m+2,m,n}`

Put `h = m / 2` (even, `h ≥ 6`) and `k = (m - 3 - n) / 2` (even, `2 ≤ k ≤ h - 4`). The
translated system on `ZMod (2 h)` with `n = 2 h - 3 - 2 k` marks (`NatTrans0 (2 * h) n`):

* the list
  `P = (0, 1, h + 1, h + 3, h + 4, …, 2h - 2, h - 1, 2h - 1, h, h - 2, h - 3, …, 3, h + 2, 2)`;
* step sizes: `+1` at the position `0`; `h` at `1`; `+2` at `2`; `+1` at `3, …, h - 3`;
  `h + 1` at `h - 2`; `h` at `h - 1`; `h + 1` at `h`; `-2` at `h + 1`; `-1` at
  `h + 2, …, 2h - 4`; `h - 1` at `2h - 3`; `h` at `2h - 2`; `-2` at `2h - 1` (the closing step);
* the three steps of size `h` (positions `1`, `h - 1`, `2h - 2`) are bare and paired with
  themselves; the positions `x` and `x + h - 1` for `2 ≤ x < 2 + k` are bare and paired
  (`qMun`; steps `+2` and `-2` for `x = 2`, steps `+1` and `-1` for the others); all other
  positions are marked;
* the marked steps `+1`, `-1`, `h + 1`, `h - 1` are coprime to `2 h` (`h` is even); the closing
  step `-2` is marked and is the one split mark.

This list is not in the text. PROOF.md, section 8, treats `n ≡ 1 (mod 4)` by moving one bare
step of the list of `QuadThree.lean`, with separate sub-cases; here three half-turn steps are
paired with themselves instead (the number of other bare pairs is then even, as it has to
be), and one formula covers every `k`. So this is a list as in `NatSplit.lean`
(`NatTrans0.IsSplit`), and `NatTrans0.tight2` gives a rotation system of `K_{m+2,m,n}` whose
faces are all triangles and quadrangles.
(The formulas were tested for all even `h ≤ 60` and all `k`.)
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace WhiteGenus

private def q1Pn (h x : ℕ) : ℕ :=
  if x ≤ 1 then x else if x = 2 then h + 1 else if x + 2 ≤ h then h + x
  else if x + 1 = h then h - 1 else if x = h then 2 * h - 1 else if x = h + 1 then h
  else if x + 3 ≤ 2 * h then 2 * h - x else if x + 2 = 2 * h then h + 2 else 2

private def q1Posn (h v : ℕ) : ℕ :=
  if v ≤ 1 then v else if v = 2 then 2 * h - 1 else if v + 2 ≤ h then 2 * h - v
  else if v + 1 = h then h - 1 else if v = h then h + 1 else if v = h + 1 then 2
  else if v = h + 2 then 2 * h - 2 else if v + 2 ≤ 2 * h then v - h else h

private def q1Stepn (h x : ℕ) : ℕ :=
  if x = 0 then 1 else if x = 1 then h else if x = 2 then 2 else if x + 3 ≤ h then 1
  else if x + 2 = h then h + 1 else if x + 1 = h then h else if x = h then h + 1
  else if x = h + 1 then 2 * h - 2 else if x + 4 ≤ 2 * h then 2 * h - 1
  else if x + 3 = 2 * h then h - 1 else if x + 2 = 2 * h then h else 2 * h - 2

private def q1Bare (h k x : ℕ) : Prop :=
  x = 1 ∨ x + 1 = h ∨ x + 2 = 2 * h ∨ (2 ≤ x ∧ x < 2 + k) ∨ (h + 1 ≤ x ∧ x < h + 1 + k)

private def q1Cn (h k x : ℕ) : ℕ :=
  if x = 0 then 0 else if x + 2 ≤ h then x - 1 - k else if x = h then h - 2 - k
  else if x + 3 ≤ 2 * h then x - 2 - 2 * k else 2 * h - 4 - 2 * k

private def q1Mposn (h k c : ℕ) : ℕ :=
  if c = 0 then 0 else if c + 3 + k ≤ h then c + 1 + k else if c + 2 + k = h then h
  else if c + 5 + 2 * k ≤ 2 * h then c + 2 + 2 * k else 2 * h - 1

private lemma q1Stepn_plus {h x : ℕ} (h1 : 3 ≤ x) (h2 : x + 3 ≤ h) : q1Stepn h x = 1 := by
  unfold q1Stepn; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

private lemma q1Stepn_two {h : ℕ} : q1Stepn h 2 = 2 := by
  unfold q1Stepn; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

private lemma q1Stepn_minus {h x : ℕ} (h1 : h + 2 ≤ x) (h2 : x + 4 ≤ 2 * h) :
    q1Stepn h x = 2 * h - 1 := by
  unfold q1Stepn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

private lemma q1Stepn_mtwo {h : ℕ} (hh : 6 ≤ h) : q1Stepn h (h + 1) = 2 * h - 2 := by
  unfold q1Stepn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

private lemma q1Stepn_half {h x : ℕ} (hh : 6 ≤ h) (hx : x = 1 ∨ x + 1 = h ∨ x + 2 = 2 * h) :
    q1Stepn h x = h := by
  unfold q1Stepn
  rcases hx with hx | hx | hx
  · rw [if_neg (by omega), if_pos hx]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos hx]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos hx]

private lemma q1Stepn_zero {h : ℕ} : q1Stepn h 0 = 1 := by
  unfold q1Stepn; rw [if_pos rfl]

private lemma q1Stepn_big {h x : ℕ} (hh : 6 ≤ h) (hx : x + 2 = h ∨ x = h) :
    q1Stepn h x = h + 1 := by
  unfold q1Stepn
  rcases hx with hx | hx
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hx]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos hx]

private lemma q1Stepn_small {h x : ℕ} (hh : 6 ≤ h) (hx : x + 3 = 2 * h) :
    q1Stepn h x = h - 1 := by
  unfold q1Stepn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos hx]

private lemma q1Pn_zero {h : ℕ} : q1Pn h 0 = 0 := by
  unfold q1Pn; rw [if_pos (by omega)]

private lemma q1Pn_one {h : ℕ} : q1Pn h 1 = 1 := by
  unfold q1Pn; rw [if_pos (by omega)]

private lemma q1Pn_last {h : ℕ} (hh : 6 ≤ h) : q1Pn h (2 * h - 1) = 2 := by
  unfold q1Pn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private lemma q1Stepn_last {h : ℕ} (hh : 6 ≤ h) : q1Stepn h (2 * h - 1) = 2 * h - 2 := by
  unfold q1Stepn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private lemma q1_Pn_lt (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → q1Pn h x < 2 * h := by
  intro x hx; unfold q1Pn; split_ifs <;> first | omega | contradiction

private lemma q1_Posn_lt (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → q1Posn h x < 2 * h := by
  intro x hx; unfold q1Posn; split_ifs <;> first | omega | contradiction

set_option maxHeartbeats 4000000 in
private lemma q1_Posn_Pn (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → q1Posn h (q1Pn h x) = x := by
  intro x hx; unfold q1Pn; split_ifs <;> (unfold q1Posn; split_ifs <;> first | omega | contradiction)

set_option maxHeartbeats 4000000 in
private lemma q1_Pn_Posn (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → q1Pn h (q1Posn h x) = x := by
  intro x hx; unfold q1Posn; split_ifs <;> (unfold q1Pn; split_ifs <;> first | omega | contradiction)

set_option maxHeartbeats 4000000 in
private lemma q1_step (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x + 1 < 2 * h →
      q1Pn h (x + 1) = q1Pn h x + q1Stepn h x ∨ q1Pn h (x + 1) + 2 * h = q1Pn h x + q1Stepn h x := by
  intro x hx
  generalize hq : q1Pn h (x + 1) = q
  unfold q1Pn q1Stepn
  split_ifs <;> first
    | omega
    | (subst hq; unfold q1Pn; split_ifs <;> first | omega | contradiction)

private lemma q1_step_wrap (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    q1Pn h 0 = q1Pn h (2 * h - 1) + q1Stepn h (2 * h - 1) ∨
      q1Pn h 0 + 2 * h = q1Pn h (2 * h - 1) + q1Stepn h (2 * h - 1) := by
  rw [q1Pn_zero, q1Pn_last hh, q1Stepn_last hh]; omega

private lemma q1_Mun_mark (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → ¬ q1Bare h k x → qMun h k x = x := by
  intro x hx hb; unfold q1Bare at hb
  exact qMun_fix (by omega) (by omega)

private lemma q1_Mun_bare (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → q1Bare h k x →
      q1Bare h k (qMun h k x) ∧ q1Stepn h (qMun h k x) + q1Stepn h x = 2 * h := by
  intro x hx hb
  unfold q1Bare at hb
  rcases hb with hb | hb | hb | hb | hb
  · rw [qMun_fix (h := h) (k := k) (x := x) (by omega) (by omega),
      q1Stepn_half (x := x) hh (by omega)]
    unfold q1Bare; omega
  · rw [qMun_fix (h := h) (k := k) (x := x) (by omega) (by omega),
      q1Stepn_half (x := x) hh (by omega)]
    unfold q1Bare; omega
  · rw [qMun_fix (h := h) (k := k) (x := x) (by omega) (by omega),
      q1Stepn_half (x := x) hh (by omega)]
    unfold q1Bare; omega
  · rw [qMun_up hb.1 hb.2]
    rcases Nat.eq_or_lt_of_le hb.1 with h2 | h2
    · subst h2
      have e : 2 + h - 1 = h + 1 := by omega
      rw [e, q1Stepn_mtwo hh, q1Stepn_two]
      unfold q1Bare; omega
    · rw [q1Stepn_minus (x := x + h - 1) (by omega) (by omega),
        q1Stepn_plus (x := x) (by omega) (by omega)]
      unfold q1Bare; omega
  · rw [qMun_down (by omega) hb.1 hb.2]
    rcases Nat.eq_or_lt_of_le hb.1 with h2 | h2
    · subst h2
      have e : h + 1 - h + 1 = 2 := by omega
      rw [e, q1Stepn_mtwo hh, q1Stepn_two]
      unfold q1Bare; omega
    · rw [q1Stepn_plus (x := x - h + 1) (by omega) (by omega),
        q1Stepn_minus (x := x) (by omega) (by omega)]
      unfold q1Bare; omega

private lemma q1_Cn_lt (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → ¬ q1Bare h k x → q1Cn h k x < 2 * h - 3 - 2 * k := by
  intro x hx hb; unfold q1Bare at hb; unfold q1Cn; split_ifs <;> first | omega | contradiction

private lemma q1_Mposn_Cn (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → ¬ q1Bare h k x → q1Mposn h k (q1Cn h k x) = x := by
  intro x hx hb; unfold q1Bare at hb; unfold q1Mposn q1Cn; split_ifs <;> first | omega | contradiction

private lemma q1_Mposn_lt (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ c, c < 2 * h - 3 - 2 * k → q1Mposn h k c < 2 * h := by
  intro c hc; unfold q1Mposn; split_ifs <;> first | omega | contradiction

private lemma q1_Mposn_mark (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ c, c < 2 * h - 3 - 2 * k → ¬ q1Bare h k (q1Mposn h k c) := by
  intro c hc; unfold q1Mposn; split_ifs <;> (unfold q1Bare; omega)

private lemma q1_Cn_Mposn (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ c, c < 2 * h - 3 - 2 * k → q1Cn h k (q1Mposn h k c) = c := by
  intro c hc; unfold q1Cn q1Mposn; split_ifs <;> first | omega | contradiction

/-- The split list for `n ≡ 1 (mod 4)`, `5 ≤ n ≤ m - 7`. -/
private def q1Data (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    NatTrans0 (2 * h) (2 * h - 3 - 2 * k) where
  Pn := q1Pn h
  Posn := q1Posn h
  Stepn := q1Stepn h
  Mun := qMun h k
  Taun := qTaun h k
  Tinv := qTaun h k
  Bare := q1Bare h k
  dec := fun x => by unfold q1Bare; infer_instance
  Cn := q1Cn h k
  Mposn := q1Mposn h k
  Pn_lt := q1_Pn_lt h k he hh hk2 hk hke
  Posn_lt := q1_Posn_lt h k he hh hk2 hk hke
  Posn_Pn := q1_Posn_Pn h k he hh hk2 hk hke
  Pn_Posn := q1_Pn_Posn h k he hh hk2 hk hke
  step := q1_step h k he hh hk2 hk hke
  step_wrap := q1_step_wrap h k he hh hk2 hk hke
  Mun_lt := qMun_lt h k he (by omega) hke
  Mun_inv := qMun_inv h k he (by omega) hke
  Mun_mark := q1_Mun_mark h k he hh hk2 hk hke
  Mun_bare := q1_Mun_bare h k he hh hk2 hk hke
  Cn_lt := q1_Cn_lt h k he hh hk2 hk hke
  Mposn_Cn := q1_Mposn_Cn h k he hh hk2 hk hke
  Mposn_lt := q1_Mposn_lt h k he hh hk2 hk hke
  Mposn_mark := q1_Mposn_mark h k he hh hk2 hk hke
  Cn_Mposn := q1_Cn_Mposn h k he hh hk2 hk hke
  Taun_lt := qTaun_lt h k he (by omega) hke
  Tinv_lt := qTaun_lt h k he (by omega) hke
  Taun_Tinv := qTaun_inv h k he (by omega) hke
  cyc := q_cyc h k he (by omega) hke
  cyc_wrap := q_cyc_wrap h k he (by omega) hke
  Taun_zero := qTaun_zero h k

private lemma q1_unit (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x + 1 < 2 * h → ¬ q1Bare h k x → Nat.Coprime (q1Stepn h x) (2 * h) := by
  intro x hx hb
  unfold q1Bare at hb
  have hr : x = 0 ∨ (3 ≤ x ∧ x + 3 ≤ h) ∨ (x + 2 = h ∨ x = h) ∨ (h + 2 ≤ x ∧ x + 4 ≤ 2 * h) ∨
      x + 3 = 2 * h := by omega
  rcases hr with hr | hr | hr | hr | hr
  · subst hr; rw [q1Stepn_zero]; exact Nat.coprime_one_left _
  · rw [q1Stepn_plus hr.1 hr.2]; exact Nat.coprime_one_left _
  · rw [q1Stepn_big hh hr]; exact coprime_half_succ h he
  · rw [q1Stepn_minus hr.1 hr.2]; exact coprime_pred_double h (by omega)
  · rw [q1Stepn_small hh hr]; exact coprime_half_pred h he (by omega)

private lemma q1_split (h k : ℕ) (he : h % 2 = 0) (hh : 6 ≤ h) (hk2 : 2 ≤ k) (hk : k + 4 ≤ h) (hke : k % 2 = 0) :
    (q1Data h k he hh hk2 hk hke).IsSplit where
  even := by omega
  four := by omega
  unit := q1_unit h k he hh hk2 hk hke
  last_mark := by show ¬ q1Bare h k (2 * h - 1); unfold q1Bare; omega
  last_step := by
    show q1Stepn h (2 * h - 1) + 2 = 2 * h
    rw [q1Stepn_last hh]; omega
  first_mark := by show ¬ q1Bare h k 0; unfold q1Bare; omega
  P0 := q1Pn_zero (h := h)
  P1 := q1Pn_one (h := h)
  Plast := q1Pn_last hh

/-- `4 ∣ m`, `n ≡ 1 (mod 4)`, `5 ≤ n ≤ m - 7`: the list of this file satisfies the conditions
of section 8. -/
theorem quad_one_split (m n : ℕ) (hm : m % 4 = 0) (hn : n % 4 = 1) (hn5 : 5 ≤ n)
    (hnm : n + 7 ≤ m) : HasSplit m n := by
  obtain ⟨h, rfl⟩ : ∃ h, m = 2 * h := ⟨m / 2, by omega⟩
  obtain ⟨k, hkn⟩ : ∃ k, n = 2 * h - 3 - 2 * k := ⟨(2 * h - 3 - n) / 2, by omega⟩
  subst hkn
  exact ⟨⟨by omega⟩, _, q1_split h k (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- `4 ∣ m`, `n ≡ 1 (mod 4)`, `5 ≤ n ≤ m - 7`: a rotation system of `K_{m+2,m,n}` whose faces
are all triangles and quadrangles. -/
theorem quad_one (m n : ℕ) (hm : m % 4 = 0) (hn : n % 4 = 1) (hn5 : 5 ≤ n) (hnm : n + 7 ≤ m) :
    ∃ R : Rot (m + 2) m n, 2 * R.faces = (m + 2) * (m + n) + 2 * (m * n) :=
  (quad_one_split m n hm hn hn5 hnm).tight2 (by omega) (by omega)

end WhiteGenus
