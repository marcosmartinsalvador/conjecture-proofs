import conjectures.white_genus.QuadPair

/-!
# `4 ∣ m`, `n ≡ 3 (mod 4)`: a split list, and the start `K_{m+2,m,n}`

Put `h = m / 2` (even, `h ≥ 2`) and `k = (m - 1 - n) / 2` (even, `0 ≤ k ≤ h - 2`). The
translated system on `ZMod (2 h)` with `n = 2 h - 1 - 2 k` marks (`NatTrans0 (2 * h) n`):

* the list `P = (0, 1, h + 1, h + 2, …, 2h - 1, h, h - 1, …, 2)` (PROOF.md, section 8);
* step sizes: `+1` at the position `0`; `h` at `1`; `+1` at `2, …, h - 1`; `h + 1` at `h`;
  `-1` at `h + 1, …, 2h - 2`; `-2` at `2h - 1` (the closing step);
* the step of size `h` is bare and paired with itself; the positions `x` and `x + h - 1` for
  `2 ≤ x < 2 + k` are bare and paired (`qMun`, steps `+1` and `-1`); all other positions are
  marked;
* the marked steps `+1`, `-1`, `h + 1` are coprime to `2 h` (`h` is even); the closing step
  `-2` is marked and is the one split mark.

So this is a list as in `NatSplit.lean` (`NatTrans0.IsSplit`), and `NatTrans0.tight2` gives a
rotation system of `K_{m+2,m,n}` whose faces are all triangles and quadrangles. Unlike the
text, no bare step has to be moved: the pairing is the same for every `k`.
(The formulas were tested for all even `h ≤ 60` and all `k`.)
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace WhiteGenus

private def q3Pn (h x : ℕ) : ℕ :=
  if x ≤ 1 then x else if x ≤ h then h - 1 + x else 2 * h + 1 - x

private def q3Posn (h v : ℕ) : ℕ :=
  if v ≤ 1 then v else if v ≤ h then 2 * h + 1 - v else v - h + 1

private def q3Stepn (h x : ℕ) : ℕ :=
  if x = 0 then 1 else if x = 1 then h else if x + 1 ≤ h then 1 else if x = h then h + 1
  else if x + 2 ≤ 2 * h then 2 * h - 1 else 2 * h - 2

private def q3Bare (h k x : ℕ) : Prop :=
  x = 1 ∨ (2 ≤ x ∧ x < 2 + k) ∨ (h + 1 ≤ x ∧ x < h + 1 + k)

private def q3Cn (h k x : ℕ) : ℕ :=
  if x = 0 then 0 else if x ≤ h then x - 1 - k else x - 1 - 2 * k

private def q3Mposn (h k c : ℕ) : ℕ :=
  if c = 0 then 0 else if c + 1 + k ≤ h then c + 1 + k else c + 1 + 2 * k

private lemma q3Stepn_plus {h x : ℕ} (h1 : 2 ≤ x) (h2 : x + 1 ≤ h) : q3Stepn h x = 1 := by
  unfold q3Stepn; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

private lemma q3Stepn_minus {h x : ℕ} (h1 : h + 1 ≤ x) (h2 : x + 2 ≤ 2 * h) :
    q3Stepn h x = 2 * h - 1 := by
  unfold q3Stepn
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2]

private lemma q3Stepn_half {h : ℕ} : q3Stepn h 1 = h := by
  unfold q3Stepn; rw [if_neg (by omega), if_pos rfl]

private lemma q3_Pn_lt (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → q3Pn h x < 2 * h := by
  intro x hx; unfold q3Pn; split_ifs <;> first | omega | contradiction

private lemma q3_Posn_lt (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → q3Posn h x < 2 * h := by
  intro x hx; unfold q3Posn; split_ifs <;> first | omega | contradiction

private lemma q3_Posn_Pn (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → q3Posn h (q3Pn h x) = x := by
  intro x hx; unfold q3Posn q3Pn; split_ifs <;> first | omega | contradiction

private lemma q3_Pn_Posn (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → q3Pn h (q3Posn h x) = x := by
  intro x hx; unfold q3Pn q3Posn; split_ifs <;> first | omega | contradiction

private lemma q3_step (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x + 1 < 2 * h →
      q3Pn h (x + 1) = q3Pn h x + q3Stepn h x ∨ q3Pn h (x + 1) + 2 * h = q3Pn h x + q3Stepn h x := by
  intro x hx; unfold q3Pn q3Stepn; split_ifs <;> first | omega | contradiction

private lemma q3_step_wrap (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    q3Pn h 0 = q3Pn h (2 * h - 1) + q3Stepn h (2 * h - 1) ∨
      q3Pn h 0 + 2 * h = q3Pn h (2 * h - 1) + q3Stepn h (2 * h - 1) := by
  unfold q3Pn q3Stepn; split_ifs <;> first | omega | contradiction

private lemma q3_Mun_mark (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → ¬ q3Bare h k x → qMun h k x = x := by
  intro x hx hb; unfold q3Bare at hb
  exact qMun_fix (by omega) (by omega)

private lemma q3_Mun_bare (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → q3Bare h k x →
      q3Bare h k (qMun h k x) ∧ q3Stepn h (qMun h k x) + q3Stepn h x = 2 * h := by
  intro x hx hb
  unfold q3Bare at hb
  rcases hb with hb | hb | hb
  · subst hb
    rw [qMun_fix (h := h) (k := k) (x := 1) (by omega) (by omega), q3Stepn_half]
    unfold q3Bare; omega
  · rw [qMun_up hb.1 hb.2, q3Stepn_minus (x := x + h - 1) (by omega) (by omega),
      q3Stepn_plus (x := x) (by omega) (by omega)]
    unfold q3Bare; omega
  · rw [qMun_down hk hb.1 hb.2, q3Stepn_plus (x := x - h + 1) (by omega) (by omega),
      q3Stepn_minus (x := x) (by omega) (by omega)]
    unfold q3Bare; omega

private lemma q3_Cn_lt (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → ¬ q3Bare h k x → q3Cn h k x < 2 * h - 1 - 2 * k := by
  intro x hx hb; unfold q3Bare at hb; unfold q3Cn; split_ifs <;> first | omega | contradiction

private lemma q3_Mposn_Cn (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → ¬ q3Bare h k x → q3Mposn h k (q3Cn h k x) = x := by
  intro x hx hb; unfold q3Bare at hb; unfold q3Mposn q3Cn; split_ifs <;> first | omega | contradiction

private lemma q3_Mposn_lt (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ c, c < 2 * h - 1 - 2 * k → q3Mposn h k c < 2 * h := by
  intro c hc; unfold q3Mposn; split_ifs <;> first | omega | contradiction

private lemma q3_Mposn_mark (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ c, c < 2 * h - 1 - 2 * k → ¬ q3Bare h k (q3Mposn h k c) := by
  intro c hc; unfold q3Mposn; split_ifs <;> (unfold q3Bare; omega)

private lemma q3_Cn_Mposn (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ c, c < 2 * h - 1 - 2 * k → q3Cn h k (q3Mposn h k c) = c := by
  intro c hc; unfold q3Cn q3Mposn; split_ifs <;> first | omega | contradiction

/-- The split list of section 8 for `n ≡ 3 (mod 4)`. -/
private def q3Data (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    NatTrans0 (2 * h) (2 * h - 1 - 2 * k) where
  Pn := q3Pn h
  Posn := q3Posn h
  Stepn := q3Stepn h
  Mun := qMun h k
  Taun := qTaun h k
  Tinv := qTaun h k
  Bare := q3Bare h k
  dec := fun x => by unfold q3Bare; infer_instance
  Cn := q3Cn h k
  Mposn := q3Mposn h k
  Pn_lt := q3_Pn_lt h k he hh hk hke
  Posn_lt := q3_Posn_lt h k he hh hk hke
  Posn_Pn := q3_Posn_Pn h k he hh hk hke
  Pn_Posn := q3_Pn_Posn h k he hh hk hke
  step := q3_step h k he hh hk hke
  step_wrap := q3_step_wrap h k he hh hk hke
  Mun_lt := qMun_lt h k he hk hke
  Mun_inv := qMun_inv h k he hk hke
  Mun_mark := q3_Mun_mark h k he hh hk hke
  Mun_bare := q3_Mun_bare h k he hh hk hke
  Cn_lt := q3_Cn_lt h k he hh hk hke
  Mposn_Cn := q3_Mposn_Cn h k he hh hk hke
  Mposn_lt := q3_Mposn_lt h k he hh hk hke
  Mposn_mark := q3_Mposn_mark h k he hh hk hke
  Cn_Mposn := q3_Cn_Mposn h k he hh hk hke
  Taun_lt := qTaun_lt h k he hk hke
  Tinv_lt := qTaun_lt h k he hk hke
  Taun_Tinv := qTaun_inv h k he hk hke
  cyc := q_cyc h k he hk hke
  cyc_wrap := q_cyc_wrap h k he hk hke
  Taun_zero := qTaun_zero h k

private lemma q3_unit (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x + 1 < 2 * h → ¬ q3Bare h k x → Nat.Coprime (q3Stepn h x) (2 * h) := by
  intro x hx hb
  unfold q3Bare at hb
  unfold q3Stepn
  split_ifs <;> first
    | exact Nat.coprime_one_left _
    | exact coprime_half_succ h he
    | exact coprime_pred_double h (by omega)
    | (exfalso; omega)

private lemma q3_split (h k : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    (q3Data h k he hh hk hke).IsSplit where
  even := by omega
  four := by omega
  unit := q3_unit h k he hh hk hke
  last_mark := by show ¬ q3Bare h k (2 * h - 1); unfold q3Bare; omega
  last_step := by
    show q3Stepn h (2 * h - 1) + 2 = 2 * h
    unfold q3Stepn; split_ifs <;> first | omega | contradiction
  first_mark := by show ¬ q3Bare h k 0; unfold q3Bare; omega
  P0 := by show q3Pn h 0 = 0; unfold q3Pn; split_ifs <;> first | omega | contradiction
  P1 := by show q3Pn h 1 = 1; unfold q3Pn; split_ifs <;> first | omega | contradiction
  Plast := by
    show q3Pn h (2 * h - 1) = 2
    unfold q3Pn; split_ifs <;> first | omega | contradiction

/-- `4 ∣ m`, `n ≡ 3 (mod 4)`, `n ≤ m`: the list of this file satisfies the conditions of
section 8. -/
theorem quad_three_split (m n : ℕ) (hm : m % 4 = 0) (hn : n % 4 = 3) (hnm : n ≤ m) :
    HasSplit m n := by
  obtain ⟨h, rfl⟩ : ∃ h, m = 2 * h := ⟨m / 2, by omega⟩
  obtain ⟨k, hkn⟩ : ∃ k, n = 2 * h - 1 - 2 * k := ⟨(2 * h - 1 - n) / 2, by omega⟩
  subst hkn
  exact ⟨⟨by omega⟩, _, q3_split h k (by omega) (by omega) (by omega) (by omega)⟩

/-- `4 ∣ m`, `n ≡ 3 (mod 4)`, `n ≤ m`: a rotation system of `K_{m+2,m,n}` whose faces are all
triangles and quadrangles. -/
theorem quad_three (m n : ℕ) (hm : m % 4 = 0) (hn : n % 4 = 3) (hnm : n ≤ m) :
    ∃ R : Rot (m + 2) m n, 2 * R.faces = (m + 2) * (m + n) + 2 * (m * n) :=
  (quad_three_split m n hm hn hnm).tight2 (by omega) (by omega)

end WhiteGenus
