import conjectures.white_genus.NatSplit

/-!
# The pairing of bare steps in the split lists of section 8

Here `m = 2 h` with `h` even. The split lists of `QuadThree.lean` and `QuadOne.lean` share
their pairing of the bare steps: for an even `k` with `k + 2 ≤ h`,

* `qMun h k` swaps the position `x` with `x + h - 1` for `2 ≤ x < 2 + k` (steps `+1` and `-1`,
  or `+2` and `-2`) and fixes every other position;
* `qTaun h k` is the cycle certificate: it swaps `x` and `x + h - 1` for the odd `x` with
  `2 ≤ x < 2 + k`; then `qMun (qTaun x) + 1 = qTaun (x + 1)` for every `x` (`h` and `k` are
  even).

The file also has the two coprimality facts for `h` even that the marked steps need.
-/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace WhiteGenus

/-- The pairing of the bare positions (see the head of this file). -/
def qMun (h k x : ℕ) : ℕ :=
  if 2 ≤ x ∧ x < 2 + k then x + h - 1 else if h + 1 ≤ x ∧ x < h + 1 + k then x - h + 1 else x

/-- The cycle certificate of `qMun`. -/
def qTaun (h k x : ℕ) : ℕ :=
  if 2 ≤ x ∧ x < 2 + k ∧ x % 2 = 1 then x + h - 1
  else if h + 1 ≤ x ∧ x < h + 1 + k ∧ x % 2 = 0 then x - h + 1 else x

theorem qMun_up {h k x : ℕ} (h1 : 2 ≤ x) (h2 : x < 2 + k) : qMun h k x = x + h - 1 := by
  unfold qMun; rw [if_pos ⟨h1, h2⟩]

theorem qMun_down {h k x : ℕ} (hk : k + 2 ≤ h) (h1 : h + 1 ≤ x) (h2 : x < h + 1 + k) :
    qMun h k x = x - h + 1 := by
  unfold qMun; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]

theorem qMun_fix {h k x : ℕ} (h1 : x < 2 ∨ 2 + k ≤ x) (h2 : x < h + 1 ∨ h + 1 + k ≤ x) :
    qMun h k x = x := by
  unfold qMun; rw [if_neg (by omega), if_neg (by omega)]

theorem qMun_lt (h k : ℕ) (he : h % 2 = 0) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → qMun h k x < 2 * h := by
  intro x hx; unfold qMun; split_ifs <;> first | omega | contradiction

theorem qMun_inv (h k : ℕ) (he : h % 2 = 0) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → qMun h k (qMun h k x) = x := by
  intro x hx; unfold qMun; split_ifs <;> first | omega | contradiction

theorem qTaun_lt (h k : ℕ) (he : h % 2 = 0) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → qTaun h k x < 2 * h := by
  intro x hx; unfold qTaun; split_ifs <;> first | omega | contradiction

theorem qTaun_inv (h k : ℕ) (he : h % 2 = 0) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x < 2 * h → qTaun h k (qTaun h k x) = x := by
  intro x hx; unfold qTaun; split_ifs <;> first | omega | contradiction

theorem q_cyc (h k : ℕ) (he : h % 2 = 0) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x + 1 < 2 * h → qMun h k (qTaun h k x) + 1 = qTaun h k (x + 1) := by
  intro x hx; unfold qMun qTaun; split_ifs <;> first | omega | contradiction

theorem q_cyc_wrap (h k : ℕ) (he : h % 2 = 0) (hk : k + 2 ≤ h) (hke : k % 2 = 0) :
    qMun h k (qTaun h k (2 * h - 1)) + 1 = 2 * h := by
  unfold qMun qTaun; split_ifs <;> first | omega | contradiction

theorem qTaun_zero (h k : ℕ) : qTaun h k 0 = 0 := by
  unfold qTaun; split_ifs <;> first | omega | contradiction

/-! Coprimality of two step sizes with `2 h`, for `h` even. -/

theorem coprime_half_succ (h : ℕ) (he : h % 2 = 0) : Nat.Coprime (h + 1) (2 * h) := by
  refine Nat.Coprime.mul_right (coprime_odd_two _ (by omega)) ?_
  rw [Nat.coprime_self_add_left]; exact Nat.coprime_one_left h

theorem coprime_half_pred (h : ℕ) (he : h % 2 = 0) (hh : 2 ≤ h) :
    Nat.Coprime (h - 1) (2 * h) := by
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  refine Nat.Coprime.mul_right (coprime_odd_two g (by omega)) ?_
  rw [Nat.coprime_self_add_right]; exact Nat.coprime_one_right g

end WhiteGenus
