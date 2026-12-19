import conjectures.white_genus.BaseList

/-!
# The base list for `M = 8 q + 4` (found by computer search, checked for `M ≤ 2000`)

`M = 8 q + 4`, `h = M / 2 = 4 q + 2`, `q ≥ 0`. Positions `j = 0, …, M - 1` in four runs of
length `2 q + 1`, starting at `j₀ = 0, 2 q + 1, 4 q + 2, 6 q + 3`; with `t = j - j₀` and
`k = t / 2` (natural division), all values mod `M`:

| run | `t` even       | `t` odd          |
|-----|----------------|------------------|
| 0   | `- k`          | `1 + k`          |
| 1   | `3 q + 2 - k`  | `5 q + 4 + k`    |
| 2   | `4 q + 3 + k`  | `4 q + 2 - k`    |
| 3   | `q + 1 + k`    | `- (q + 1) - k`  |

Inverse map (position of the residue `x`, `0 ≤ x < M`):

| `x`                      | position        |
|--------------------------|-----------------|
| `0`                      | `0`             |
| `1 … q`                  | `2 x - 1`       |
| `q + 1 … 2 q + 1`        | `2 x + 4 q + 1` |
| `2 q + 2 … 3 q + 2`      | `8 q + 5 - 2 x` |
| `3 q + 3 … 4 q + 2`      | `12 q + 7 - 2 x`|
| `4 q + 3 … 5 q + 3`      | `2 x - 4 q - 4` |
| `5 q + 4 … 6 q + 3`      | `2 x - 8 q - 6` |
| `6 q + 4 … 7 q + 3`      | `20 q + 10 - 2 x` |
| `7 q + 4 … 8 q + 3`      | `16 q + 8 - 2 x`|

The list is antipodal: `P (j + h) = h + 1 - P j` for all `j`, so the step at `j + h` is the
opposite of the step at `j`: `μ j = j + h` (an involution, `2 h = M`), and `μ_step` holds.
`i ↦ μ i + 1 = i + (h + 1)`; `h + 1 = 4 q + 3` is a unit mod `M` (indeed `(h + 1)² = 1`,
since `h` is even), so from `i` one reaches `0` in `k = (- i * (h + 1)).val` steps:
`i + k (h + 1) = i - i (h + 1)² = 0`.

Steps `P j - P (j + 1)` of the reversed list: every nonzero residue occurs (`h` twice). Within
a run the steps alternate and their sizes grow by one each time; an explicit position for each
residue `b ≠ 0` has to be worked out from the table (it was only checked by machine that the
multiset of steps is right). An alternative for `step` that avoids the explicit positions:
the map `j ↦ P j - P (j + 1)` never takes the value `0` (`P` is injective), so `step` follows
from: every value other than `h` is taken at most once and `h` at most twice (then `M` positions
map into `M - 1` nonzero values with only one doubled value, so all are taken). Use whichever
is easier.

The Python generators and checker are in
`/tmp/c2search/`
(`fam.py`: `fam4`; `check_all.py`: `F4_P`, `F4_pos`, and the checks).
-/

namespace WhiteGenus

private def f4P (q j : ℕ) : ℕ :=
  if j < 2 * q + 1 then
    (if j % 2 = 0 then (if j = 0 then 0 else 8 * q + 4 - j / 2) else 1 + j / 2)
  else if j < 4 * q + 2 then
    (if (j - (2 * q + 1)) % 2 = 0 then 3 * q + 2 - (j - (2 * q + 1)) / 2
      else 5 * q + 4 + (j - (2 * q + 1)) / 2)
  else if j < 6 * q + 3 then
    (if (j - (4 * q + 2)) % 2 = 0 then 4 * q + 3 + (j - (4 * q + 2)) / 2
      else 4 * q + 2 - (j - (4 * q + 2)) / 2)
  else
    (if (j - (6 * q + 3)) % 2 = 0 then q + 1 + (j - (6 * q + 3)) / 2
      else 8 * q + 4 - (q + 1) - (j - (6 * q + 3)) / 2)

private def f4pos (q x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x ≤ q then 2 * x - 1
  else if x ≤ 2 * q + 1 then 2 * x + 4 * q + 1
  else if x ≤ 3 * q + 2 then 8 * q + 5 - 2 * x
  else if x ≤ 4 * q + 2 then 12 * q + 7 - 2 * x
  else if x ≤ 5 * q + 3 then 2 * x - 4 * q - 4
  else if x ≤ 6 * q + 3 then 2 * x - 8 * q - 6
  else if x ≤ 7 * q + 3 then 20 * q + 10 - 2 * x
  else 16 * q + 8 - 2 * x

private def f4g (q b : ℕ) : ℕ :=
  if b % 2 = 1 then
    (if b ≤ 2 * q - 1 ∧ 1 ≤ q then 4 * q + 1 + b
    else if b = 2 * q + 1 then 8 * q + 3
    else if b ≤ 4 * q + 1 then b - 1
    else if b ≤ 6 * q + 1 then 12 * q + 5 - b
    else if b = 6 * q + 3 then 4 * q + 1
    else 8 * q + 3 - b)
  else
    (if b ≤ 2 * q then b - 1
    else if b ≤ 4 * q then b + 4 * q + 1
    else if b = 4 * q + 2 then 2 * q
    else if b ≤ 6 * q + 2 then 8 * q + 3 - b
    else 12 * q + 5 - b)

private lemma f4P_cases (q j : ℕ) (hj : j < 8 * q + 4) :
    (j = 0 ∧ f4P q j = 0) ∨
    (j < 2 * q + 1 ∧ j % 2 = 0 ∧ j ≠ 0 ∧ f4P q j = 8 * q + 4 - j / 2) ∨
    (j < 2 * q + 1 ∧ j % 2 = 1 ∧ f4P q j = 1 + j / 2) ∨
    (2 * q + 1 ≤ j ∧ j < 4 * q + 2 ∧ (j - (2 * q + 1)) % 2 = 0 ∧
      f4P q j = 3 * q + 2 - (j - (2 * q + 1)) / 2) ∨
    (2 * q + 1 ≤ j ∧ j < 4 * q + 2 ∧ (j - (2 * q + 1)) % 2 = 1 ∧
      f4P q j = 5 * q + 4 + (j - (2 * q + 1)) / 2) ∨
    (4 * q + 2 ≤ j ∧ j < 6 * q + 3 ∧ (j - (4 * q + 2)) % 2 = 0 ∧
      f4P q j = 4 * q + 3 + (j - (4 * q + 2)) / 2) ∨
    (4 * q + 2 ≤ j ∧ j < 6 * q + 3 ∧ (j - (4 * q + 2)) % 2 = 1 ∧
      f4P q j = 4 * q + 2 - (j - (4 * q + 2)) / 2) ∨
    (6 * q + 3 ≤ j ∧ (j - (6 * q + 3)) % 2 = 0 ∧ f4P q j = q + 1 + (j - (6 * q + 3)) / 2) ∨
    (6 * q + 3 ≤ j ∧ (j - (6 * q + 3)) % 2 = 1 ∧
      f4P q j = 8 * q + 4 - (q + 1) - (j - (6 * q + 3)) / 2) := by
  unfold f4P; split_ifs <;> (repeat' (first | (left; omega) | right)) <;> omega

private lemma f4pos_cases (q x : ℕ) :
    (x = 0 ∧ f4pos q x = 0) ∨
    (1 ≤ x ∧ x ≤ q ∧ f4pos q x = 2 * x - 1) ∨
    (q + 1 ≤ x ∧ x ≤ 2 * q + 1 ∧ f4pos q x = 2 * x + 4 * q + 1) ∨
    (2 * q + 2 ≤ x ∧ x ≤ 3 * q + 2 ∧ f4pos q x = 8 * q + 5 - 2 * x) ∨
    (3 * q + 3 ≤ x ∧ x ≤ 4 * q + 2 ∧ f4pos q x = 12 * q + 7 - 2 * x) ∨
    (4 * q + 3 ≤ x ∧ x ≤ 5 * q + 3 ∧ f4pos q x = 2 * x - 4 * q - 4) ∨
    (5 * q + 4 ≤ x ∧ x ≤ 6 * q + 3 ∧ f4pos q x = 2 * x - 8 * q - 6) ∨
    (6 * q + 4 ≤ x ∧ x ≤ 7 * q + 3 ∧ f4pos q x = 20 * q + 10 - 2 * x) ∨
    (7 * q + 4 ≤ x ∧ f4pos q x = 16 * q + 8 - 2 * x) := by
  unfold f4pos; split_ifs <;> (repeat' (first | (left; omega) | right)) <;> omega

private lemma f4g_cases (q b : ℕ) :
    (b % 2 = 1 ∧ b ≤ 2 * q - 1 ∧ 1 ≤ q ∧ f4g q b = 4 * q + 1 + b) ∨
    (b = 2 * q + 1 ∧ f4g q b = 8 * q + 3) ∨
    (b % 2 = 1 ∧ 2 * q + 3 ≤ b ∧ b ≤ 4 * q + 1 ∧ f4g q b = b - 1) ∨
    (b % 2 = 1 ∧ 4 * q + 3 ≤ b ∧ b ≤ 6 * q + 1 ∧ f4g q b = 12 * q + 5 - b) ∨
    (b = 6 * q + 3 ∧ f4g q b = 4 * q + 1) ∨
    (b % 2 = 1 ∧ 6 * q + 5 ≤ b ∧ f4g q b = 8 * q + 3 - b) ∨
    (b % 2 = 0 ∧ b ≤ 2 * q ∧ f4g q b = b - 1) ∨
    (b % 2 = 0 ∧ 2 * q + 2 ≤ b ∧ b ≤ 4 * q ∧ f4g q b = b + 4 * q + 1) ∨
    (b = 4 * q + 2 ∧ f4g q b = 2 * q) ∨
    (b % 2 = 0 ∧ 4 * q + 4 ≤ b ∧ b ≤ 6 * q + 2 ∧ f4g q b = 8 * q + 3 - b) ∨
    (b % 2 = 0 ∧ 6 * q + 4 ≤ b ∧ f4g q b = 12 * q + 5 - b) := by
  unfold f4g; split_ifs <;> (repeat' (first | (left; omega) | right)) <;> omega

private lemma f4P_lt (q j : ℕ) (hj : j < 8 * q + 4) : f4P q j < 8 * q + 4 := by
  rcases f4P_cases q j hj with h | h | h | h | h | h | h | h | h <;> omega

private lemma f4pos_lt (q x : ℕ) (hx : x < 8 * q + 4) : f4pos q x < 8 * q + 4 := by
  rcases f4pos_cases q x with h | h | h | h | h | h | h | h | h <;> omega

set_option maxHeartbeats 2000000 in
private lemma f4P_pos (q x : ℕ) (hx : x < 8 * q + 4) : f4P q (f4pos q x) = x := by
  have := f4pos_lt q x hx
  rcases f4pos_cases q x with h | h | h | h | h | h | h | h | h <;>
  rcases f4P_cases q (f4pos q x) this with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> omega

set_option maxHeartbeats 2000000 in
private lemma f4pos_P (q j : ℕ) (hj : j < 8 * q + 4) : f4pos q (f4P q j) = j := by
  rcases f4P_cases q j hj with h | h | h | h | h | h | h | h | h <;>
  rcases f4pos_cases q (f4P q j) with h' | h' | h' | h' | h' | h' | h' | h' | h' <;> omega

set_option maxHeartbeats 2000000 in
private lemma f4_anti (q j : ℕ) (hj : j < 8 * q + 4) :
    f4P q (if j < 4 * q + 2 then j + (4 * q + 2) else j - (4 * q + 2)) + f4P q j = 4 * q + 3 ∨
    f4P q (if j < 4 * q + 2 then j + (4 * q + 2) else j - (4 * q + 2)) + f4P q j =
      4 * q + 3 + (8 * q + 4) := by
  split_ifs with hl
  · rcases f4P_cases q j hj with h | h | h | h | h | h | h | h | h <;>
    rcases f4P_cases q (j + (4 * q + 2)) (by omega) with h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
    omega
  · rcases f4P_cases q j hj with h | h | h | h | h | h | h | h | h <;>
    rcases f4P_cases q (j - (4 * q + 2)) (by omega) with h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
    omega

set_option maxHeartbeats 2000000 in
private lemma f4_gstep (q b : ℕ) (hb : 1 ≤ b) (hb' : b < 8 * q + 4) :
    f4g q b < 8 * q + 4 ∧
    (f4P q (f4g q b) = f4P q (if f4g q b + 1 < 8 * q + 4 then f4g q b + 1 else 0) + b ∨
     f4P q (f4g q b) + (8 * q + 4) =
       f4P q (if f4g q b + 1 < 8 * q + 4 then f4g q b + 1 else 0) + b) := by
  have hg : f4g q b < 8 * q + 4 := by
    rcases f4g_cases q b with h | h | h | h | h | h | h | h | h | h | h <;> omega
  refine ⟨hg, ?_⟩
  split_ifs with hl
  · rcases f4g_cases q b with h | h | h | h | h | h | h | h | h | h | h <;>
    rcases f4P_cases q (f4g q b) hg with h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
    rcases f4P_cases q (f4g q b + 1) hl with h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' | h'' <;>
    omega
  · have h0 : f4P q 0 = 0 := by unfold f4P; simp
    rcases f4g_cases q b with h | h | h | h | h | h | h | h | h | h | h <;>
    rcases f4P_cases q (f4g q b) hg with h' | h' | h' | h' | h' | h' | h' | h' | h' <;>
    omega

private lemma f4_val_cast {q y : ℕ} (hy : y < 8 * q + 4) : ((y : ℕ) : ZMod (8 * q + 4)).val = y := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]

private lemma f4_wrap {q a b : ℕ} (h : a + (8 * q + 4) = b) :
    ((a : ℕ) : ZMod (8 * q + 4)) = ((b : ℕ) : ZMod (8 * q + 4)) := by
  rw [← h, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Lift of a map on `0, …, M - 1` to `ZMod M`. -/
private def f4L (q : ℕ) (f : ℕ → ℕ) (i : ZMod (8 * q + 4)) : ZMod (8 * q + 4) :=
  ((f i.val : ℕ) : ZMod (8 * q + 4))

private lemma f4_iter {n : ℕ} (c : ZMod n) :
    ∀ (k : ℕ) (i : ZMod n), (fun x => x + c)^[k] i = i + (k : ZMod n) * c
  | 0, i => by simp
  | k + 1, i => by
    rw [Function.iterate_succ_apply', f4_iter c k i]; push_cast; grind

/-- The base list for `M = 8 q + 4`. -/
theorem baseList_F4 (q : ℕ) : Nonempty (BaseList (8 * q + 4)) := by
  obtain ⟨h, hh⟩ : ∃ h : ZMod (8 * q + 4), h = ((4 * q + 2 : ℕ) : ZMod (8 * q + 4)) := ⟨_, rfl⟩
  have anti : ∀ x : ZMod (8 * q + 4),
      f4L q (f4P q) (x + h) = ((4 * q + 3 : ℕ) : ZMod (8 * q + 4)) - f4L q (f4P q) x := by
    intro x
    have hx := ZMod.val_lt x
    have hA := f4_anti q x.val hx
    generalize hj' : (if x.val < 4 * q + 2 then x.val + (4 * q + 2) else x.val - (4 * q + 2)) = j'
      at hA
    have hj'lt : j' < 8 * q + 4 := by rw [← hj']; split_ifs <;> omega
    have e : x + h = ((j' : ℕ) : ZMod (8 * q + 4)) := by
      have e1 : x + h = ((x.val + (4 * q + 2) : ℕ) : ZMod (8 * q + 4)) := by
        rw [hh, Nat.cast_add x.val, ZMod.natCast_zmod_val]
      rw [e1, ← hj']
      split_ifs with hl
      · rfl
      · exact (f4_wrap (by omega)).symm
    unfold f4L
    rw [e, f4_val_cast hj'lt, eq_sub_iff_add_eq, ← Nat.cast_add]
    rcases hA with hA | hA
    · rw [hA]
    · rw [hA]; exact (f4_wrap rfl).symm
  have hhh : h + h = 0 := by
    rw [hh, ← Nat.cast_add, show 4 * q + 2 + (4 * q + 2) = 8 * q + 4 by omega, ZMod.natCast_self]
  have hsq : (h + 1) ^ 2 = 1 := by
    have e : ((4 * q + 3) ^ 2 : ℕ) = (8 * q + 4) * (2 * q + 2) + 1 := by grind
    have e2 := congrArg (Nat.cast : ℕ → ZMod (8 * q + 4)) e
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_pow,
      Nat.cast_one] at e2
    rw [hh, ← e2]; push_cast; grind
  refine ⟨⟨f4L q (f4P q), f4L q (f4pos q), fun i => i + h, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro b
    unfold f4L
    rw [f4_val_cast (f4pos_lt q _ (ZMod.val_lt b)), f4P_pos q _ (ZMod.val_lt b),
      ZMod.natCast_zmod_val]
  · intro i
    unfold f4L
    rw [f4_val_cast (f4P_lt q _ (ZMod.val_lt i)), f4pos_P q _ (ZMod.val_lt i),
      ZMod.natCast_zmod_val]
  · intro i
    show i + h + h = i
    rw [add_assoc, hhh, add_zero]
  · intro i
    show (f4L q (f4P q) (i + h + 1) - f4L q (f4P q) (i + h)) +
      (f4L q (f4P q) (i + 1) - f4L q (f4P q) i) = 0
    rw [show i + h + 1 = (i + 1) + h by grind, anti, anti]
    grind
  · intro i
    refine ⟨(-i * (h + 1)).val, ?_⟩
    have hf : (fun x : ZMod (8 * q + 4) => (fun i => i + h) x + 1) = (fun x => x + (h + 1)) := by
      funext x; exact add_assoc _ _ _
    rw [hf, f4_iter, ZMod.natCast_zmod_val]
    grind
  · intro b hb
    have hv : b.val < 8 * q + 4 := ZMod.val_lt b
    have hv1 : 1 ≤ b.val := by
      rcases Nat.eq_zero_or_pos b.val with h0 | h0
      · exact absurd ((ZMod.val_eq_zero b).1 h0) hb
      · exact h0
    obtain ⟨hg, hd⟩ := f4_gstep q b.val hv1 hv
    refine ⟨((f4g q b.val : ℕ) : ZMod (8 * q + 4)), ?_⟩
    generalize f4g q b.val = g at hg hd
    unfold f4L
    rw [f4_val_cast hg]
    have hn : ∃ n, n < 8 * q + 4 ∧ (g : ZMod (8 * q + 4)) + 1 = (n : ZMod (8 * q + 4)) ∧
        (f4P q g = f4P q n + b.val ∨ f4P q g + (8 * q + 4) = f4P q n + b.val) := by
      by_cases hl : g + 1 < 8 * q + 4
      · rw [if_pos hl] at hd
        exact ⟨g + 1, hl, by push_cast; rfl, hd⟩
      · rw [if_neg hl] at hd
        refine ⟨0, by omega, ?_, hd⟩
        rw [show ((g : ℕ) : ZMod (8 * q + 4)) + 1 = ((g + 1 : ℕ) : ZMod (8 * q + 4)) by push_cast; rfl,
          show g + 1 = 8 * q + 4 by omega, ZMod.natCast_self, Nat.cast_zero]
    obtain ⟨n, hnl, hne, hd⟩ := hn
    rw [hne, f4_val_cast hnl, sub_eq_iff_eq_add, ← ZMod.natCast_zmod_val b, ← Nat.cast_add]
    rcases hd with hd | hd
    · exact congrArg _ (by omega)
    · exact f4_wrap (by omega)

end WhiteGenus
