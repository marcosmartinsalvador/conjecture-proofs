import conjectures.white_genus.Ringel
import conjectures.white_genus.NatTrans

/-!
# Both smaller parts even (PROOF.md, section 12)

Let `m = 2 h` and `n` be even, `2 ≤ n ≤ m`. Then `4 ∣ (m - 2) (m + n - 2)`, and a tight
rotation system of `K_{m,m,n}` (every face a triangle or a quadrangle) gives White's value for
every `l ≥ m` (`isMin_from_tight`).

* `n = m`: the list `(0, 1, …, m - 1)` on `ZMod m`, every step marked (`beFull`).
* `n < m`: put `j = (m - n - 2) / 2`, so `0 ≤ j ≤ h - 2`. The translated system on `ZMod (2 h)`
  with `n = 2 h - 2 - 2 j` marks (`beData`):
  - the list `P = (0, 1, …, h - 1, 2h - 1, 2h - 2, …, h)`;
  - step sizes: `+1` at the positions `0, …, h - 2`; `h` at `h - 1`; `-1` at `h, …, 2h - 2`;
    `h` at `2h - 1` (the closing step);
  - the two steps of size `h` are bare. For even `j` each is its own partner, for odd `j` they
    are partners of each other;
  - `μ` also swaps `x` and `x + h` for `1 ≤ x ≤ j` (sizes `+1` and `-1`);
  - all other positions are marked, with steps `+1` and `-1`;
  - `cy = cyinv = τ`, the involution that swaps `x` and `x + h` for the even `x` with
    `2 ≤ x ≤ j`, and for odd `j` also for `j + 1 ≤ x ≤ h - 1`.

(The formulas were tested for all `h < 30` and all `j`. The text leaves the first `j` steps of
each run bare; here it is the `j` steps after the first one, which makes `τ` an involution.)
-/

set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace WhiteGenus

private def bePn (h x : ℕ) : ℕ := if x + 1 ≤ h then x else 3 * h - 1 - x

private def beStepn (h x : ℕ) : ℕ :=
  if x + 2 ≤ h then 1 else if x + 1 = h then h else if x + 2 ≤ 2 * h then 2 * h - 1 else h

private def beMun (h j x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ j then x + h else if h + 1 ≤ x ∧ x ≤ h + j then x - h
  else if j % 2 = 1 ∧ x + 1 = h then 2 * h - 1 else if j % 2 = 1 ∧ x + 1 = 2 * h then h - 1
  else x

private def beTaun (h j x : ℕ) : ℕ :=
  if (1 ≤ x ∧ x ≤ j ∧ x % 2 = 0) ∨ (j % 2 = 1 ∧ j + 1 ≤ x ∧ x + 1 ≤ h) then x + h
  else if (h + 1 ≤ x ∧ x ≤ h + j ∧ (x - h) % 2 = 0) ∨ (j % 2 = 1 ∧ h + j + 1 ≤ x) then x - h
  else x

private def beBare (h j x : ℕ) : Prop :=
  (1 ≤ x ∧ x ≤ j) ∨ (h + 1 ≤ x ∧ x ≤ h + j) ∨ x + 1 = h ∨ x + 1 = 2 * h

private def beCn (h j x : ℕ) : ℕ :=
  if x = 0 then 0 else if x + 2 ≤ h then x - j else if x = h then h - 1 - j else x - 2 * j - 1

private def beMposn (h j c : ℕ) : ℕ :=
  if c = 0 then 0 else if c + 2 + j ≤ h then c + j else if c + 1 + j = h then h
  else c + 2 * j + 1

private lemma be_Pn_lt (h j : ℕ) (hj : j + 2 ≤ h) : ∀ x, x < 2 * h → bePn h x < 2 * h := by
  intro x hx; unfold bePn; split_ifs <;> first | omega | contradiction

private lemma be_Pn_inv (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x < 2 * h → bePn h (bePn h x) = x := by
  intro x hx; unfold bePn; split_ifs <;> first | omega | contradiction

private lemma be_step (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x + 1 < 2 * h → bePn h (x + 1) = bePn h x + beStepn h x ∨
      bePn h (x + 1) + 2 * h = bePn h x + beStepn h x := by
  intro x hx; unfold bePn beStepn; split_ifs <;> first | omega | contradiction

private lemma be_step_wrap (h j : ℕ) (hj : j + 2 ≤ h) :
    bePn h 0 = bePn h (2 * h - 1) + beStepn h (2 * h - 1) ∨
      bePn h 0 + 2 * h = bePn h (2 * h - 1) + beStepn h (2 * h - 1) := by
  unfold bePn beStepn; split_ifs <;> first | omega | contradiction

private lemma be_Mun_lt (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x < 2 * h → beMun h j x < 2 * h := by
  intro x hx; unfold beMun; split_ifs <;> first | omega | contradiction

private lemma be_Mun_inv (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x < 2 * h → beMun h j (beMun h j x) = x := by
  intro x hx; unfold beMun; split_ifs <;> first | omega | contradiction

private lemma be_Mun_mark (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x < 2 * h → ¬ beBare h j x → beMun h j x = x := by
  intro x hx hb; unfold beBare at hb; unfold beMun; split_ifs <;> first | omega | contradiction

private lemma be_Mun_bare (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x < 2 * h → beBare h j x →
      beBare h j (beMun h j x) ∧ beStepn h (beMun h j x) + beStepn h x = 2 * h := by
  intro x hx hb
  unfold beBare at hb ⊢
  constructor
  · unfold beMun; split_ifs <;> first | omega | contradiction
  · unfold beMun; split_ifs <;> unfold beStepn <;> split_ifs <;> first | omega | contradiction

private lemma be_Cn_lt (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x < 2 * h → ¬ beBare h j x → beCn h j x < 2 * h - 2 - 2 * j := by
  intro x hx hb; unfold beBare at hb; unfold beCn; split_ifs <;> first | omega | contradiction

private lemma be_Mposn_Cn (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x < 2 * h → ¬ beBare h j x → beMposn h j (beCn h j x) = x := by
  intro x hx hb; unfold beBare at hb; unfold beMposn beCn; split_ifs <;> first | omega | contradiction

private lemma be_Mposn_lt (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ c, c < 2 * h - 2 - 2 * j → beMposn h j c < 2 * h := by
  intro c hc; unfold beMposn; split_ifs <;> first | omega | contradiction

private lemma be_Mposn_mark (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ c, c < 2 * h - 2 - 2 * j → ¬ beBare h j (beMposn h j c) := by
  intro c hc; unfold beBare beMposn; split_ifs <;> first | omega | contradiction

private lemma be_Cn_Mposn (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ c, c < 2 * h - 2 - 2 * j → beCn h j (beMposn h j c) = c := by
  intro c hc
  unfold beMposn
  split_ifs <;> unfold beCn <;> split_ifs <;> first | omega | contradiction

private lemma be_unit (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x < 2 * h → ¬ beBare h j x → Nat.Coprime (beStepn h x) (2 * h) := by
  intro x hx hb
  unfold beBare at hb
  unfold beStepn
  split_ifs <;> first
    | exact Nat.coprime_one_left _
    | exact coprime_pred_double h (by omega)
    | (exfalso; omega)

private lemma be_Taun_lt (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x < 2 * h → beTaun h j x < 2 * h := by
  intro x hx; unfold beTaun; split_ifs <;> first | omega | contradiction

private lemma be_Taun_inv (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x < 2 * h → beTaun h j (beTaun h j x) = x := by
  intro x hx
  rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;>
    simp only [beTaun, h2, zero_ne_one, false_and, or_false, true_and] <;> split_ifs <;> first | omega | contradiction

private lemma be_cyc (h j : ℕ) (hj : j + 2 ≤ h) :
    ∀ x, x + 1 < 2 * h → beMun h j (beTaun h j x) + 1 = beTaun h j (x + 1) := by
  intro x hx
  rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;>
    simp only [beMun, beTaun, h2, zero_ne_one, false_and, or_false, true_and] <;> split_ifs <;> first | omega | contradiction

private lemma be_cyc_wrap (h j : ℕ) (hj : j + 2 ≤ h) :
    beMun h j (beTaun h j (2 * h - 1)) + 1 = 2 * h := by
  rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;>
    simp only [beMun, beTaun, h2, zero_ne_one, false_and, or_false, true_and] <;> split_ifs <;> first | omega | contradiction

private lemma be_Taun_zero (h j : ℕ) (hj : j + 2 ≤ h) : beTaun h j 0 = 0 := by
  unfold beTaun; split_ifs <;> first | omega | contradiction

/-- The translated system for `n < m`. -/
private def beData (h j : ℕ) (hj : j + 2 ≤ h) : NatTrans (2 * h) (2 * h - 2 - 2 * j) where
  Pn := bePn h
  Posn := bePn h
  Stepn := beStepn h
  Mun := beMun h j
  Taun := beTaun h j
  Tinv := beTaun h j
  Bare := beBare h j
  dec := fun x => by unfold beBare; infer_instance
  Cn := beCn h j
  Mposn := beMposn h j
  Pn_lt := be_Pn_lt h j hj
  Posn_lt := be_Pn_lt h j hj
  Posn_Pn := be_Pn_inv h j hj
  Pn_Posn := be_Pn_inv h j hj
  step := be_step h j hj
  step_wrap := be_step_wrap h j hj
  Mun_lt := be_Mun_lt h j hj
  Mun_inv := be_Mun_inv h j hj
  Mun_mark := be_Mun_mark h j hj
  Mun_bare := be_Mun_bare h j hj
  Cn_lt := be_Cn_lt h j hj
  Mposn_Cn := be_Mposn_Cn h j hj
  Mposn_lt := be_Mposn_lt h j hj
  Mposn_mark := be_Mposn_mark h j hj
  Cn_Mposn := be_Cn_Mposn h j hj
  unit := be_unit h j hj
  Taun_lt := be_Taun_lt h j hj
  Tinv_lt := be_Taun_lt h j hj
  Taun_Tinv := be_Taun_inv h j hj
  cyc := be_cyc h j hj
  cyc_wrap := be_cyc_wrap h j hj
  Taun_zero := be_Taun_zero h j hj

/-- The translated system for `n = m`: every step is `+1` and marked. -/
private def beFull (m : ℕ) (hm : 2 ≤ m) : NatTrans m m where
  Pn := id
  Posn := id
  Stepn := fun _ => 1
  Mun := id
  Taun := id
  Tinv := id
  Bare := fun _ => False
  dec := fun _ => instDecidableFalse
  Cn := id
  Mposn := id
  Pn_lt := fun x hx => hx
  Posn_lt := fun x hx => hx
  Posn_Pn := fun x _ => rfl
  Pn_Posn := fun x _ => rfl
  step := fun x _ => Or.inl rfl
  step_wrap := Or.inr (by simp only [id]; omega)
  Mun_lt := fun x hx => hx
  Mun_inv := fun x _ => rfl
  Mun_mark := fun x _ _ => rfl
  Mun_bare := fun x _ h => h.elim
  Cn_lt := fun x hx _ => hx
  Mposn_Cn := fun x _ _ => rfl
  Mposn_lt := fun c hc => hc
  Mposn_mark := fun c _ h => h
  Cn_Mposn := fun c _ => rfl
  unit := fun x _ _ => Nat.coprime_one_left _
  Taun_lt := fun x hx => hx
  Tinv_lt := fun x hx => hx
  Taun_Tinv := fun x _ => rfl
  cyc := fun x _ => rfl
  cyc_wrap := by simp only [id]; omega
  Taun_zero := rfl

/-- `m` and `n` even, `2 ≤ n ≤ m`: a rotation system of `K_{m,m,n}` with
`m (m + n) / 2 + m n` faces. -/
theorem both_even_tight (m n : ℕ) (hm : m % 2 = 0) (hn : n % 2 = 0) (hn2 : 2 ≤ n)
    (hnm : n ≤ m) : ∃ R : Rot m m n, 2 * R.faces = m * (m + n) + 2 * (m * n) := by
  have : NeZero m := ⟨by omega⟩
  rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
  · exact (beFull n hn2).tight (by omega)
  · obtain ⟨h, rfl⟩ : ∃ h, m = 2 * h := ⟨m / 2, by omega⟩
    obtain ⟨j, hjn⟩ : ∃ j, n = 2 * h - 2 - 2 * j := ⟨(2 * h - 2 - n) / 2, by omega⟩
    subst hjn
    exact (beData h j (by omega)).tight (by omega)

/-- White's value is reached for `l ≥ m ≥ n ≥ 2` with `m` and `n` even. -/
theorem isMin_both_even (l m n : ℕ) (hn2 : 2 ≤ n) (hnm : n ≤ m) (hml : m ≤ l)
    (hm : m % 2 = 0) (hn : n % 2 = 0) : ∃ R : Rot l m n, IsMin R := by
  obtain ⟨R, hR⟩ := both_even_tight m n hm hn hn2 hnm
  have h4 : ((m - 2) * (m + n - 2)) % 4 = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, m - 2 = 2 * a := ⟨(m - 2) / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, m + n - 2 = 2 * b := ⟨(m + n - 2) / 2, by omega⟩
    rw [ha, hb, show 2 * a * (2 * b) = 4 * (a * b) by ring, Nat.mul_mod_right]
  exact isMin_from_tight (by omega) hnm le_rfl (by omega) (by omega) R hR h4 l hml

end WhiteGenus
