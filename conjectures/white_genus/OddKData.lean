import conjectures.white_genus.TransPre

/-!
# The data of the switched translated system (PROOF.md, section 2 with `k` odd)

`m = 2 h + 1`, `n = m - 2 k`, `2 ≤ k ≤ h - 1`. The list `P`, the bare positions, the marks
and the pairing `μ₀` are those of `Even.lean` (there for `k` even; the formulas are the same):

* `P = (0, 1, …, h, m - 1, m - 2, …, h + 1)`: `P i = i` for `i ≤ h`, `P i = m + h - i` for
  `h + 1 ≤ i ≤ m - 1`; the inverse is the same formula;
* step sizes `P (i + 1) - P i`: `+1` at the positions `0, …, h - 1`, `h` at the position `h`,
  `-1` at the positions `h + 1, …, m - 2`, and `h` at the position `m - 1`;
* bare positions: `1, …, k` and `h + 1, …, h + k`; the mark `0` at position `0`, the mark `c`
  at position `c + k` for `1 ≤ c ≤ h - k`, and at position `c + 2 k` for `h - k < c ≤ n - 1`;
* `μ₀` swaps `j` and `h + j` for `1 ≤ j ≤ k` and fixes the rest.

The switch (PROOF.md, section 2). Call a residue `x` a *tail* if `x = 0` or `x` is odd and
`x ≥ 3`, and a *head* if `x = 1` or `x` is even and `x ≥ 4` (as numbers in `0 … m - 1`); so
`x` is a tail exactly when `x + 1` is a head, and `2` is neither. The step `u → u + 1` occurs
at the position `1` of row `u - 1` and at the position `2` of row `u - 2`; the reverse step
`u + 1 → u` occurs at the position `h + 1` of row `u + 2` and at the position `h + 2` of row
`u + 3`. `μ₀` pairs `1` with `h + 1` and `2` with `h + 2`. For a tail `u` the two pairs are
interchanged: the pairing `μ x i` (the partner of the step at position `i` that starts at
the residue `x`, see `TransPre.lean`) is

* `μ x 1 = h + 2` and `μ x 2 = h + 1` if `x` is a tail;
* `μ x (h + 1) = 2` and `μ x (h + 2) = 1` if `x` is a head;
* `μ x i = μ₀ i` otherwise.

Facts to check for the fields (all tested by machine for all odd `m ≤ 43`):
* `μ_mark`: the positions `1, 2, h + 1, h + 2` are bare (`k ≥ 2`), so a marked `i` is fixed;
* `μ_bare`: `μ x i` is bare with the opposite step size (`+1` on `1 … k`, `-1` on
  `h + 1 … h + k`; note `h + k ≤ 2 h - 1`);
* `μ_μ`: for `i` in `1 … k` the step is `+1`, and `x` is a tail iff `x + 1` is a head (also
  across the wrap: `x = m - 1` is not a tail and `x + 1 = 0` is not a head); for `i` in
  `h + 1 … h + k` the step is `-1`, and `x` is a head iff `x - 1` is a tail (`x = 0` is not
  a head and `m - 1` is not a tail). So e.g. `x` a tail, `i = 1`: `μ x 1 = h + 2` and
  `μ (x + 1) (h + 2) = 1`; `x` not a tail, `i = 1`: `μ x 1 = h + 1` and `μ (x + 1) (h + 1) = 1`
  because `x + 1` is not a head.
* `unit`: the marked steps have sizes `1`, `-1`, `h`, and `h * (-2) = 1` modulo `m`.

The proofs of `P_pos`, `pos_P`, `mark_mpos`, `mpos_mark`, `unit` and the step sizes are those
of `evData` in `Even.lean` (the private lemmas there may be copied under new names).
-/

namespace WhiteGenus

/-! Nat-level data, `M = 2 * h + 1`. -/

def okPn (h x : ℕ) : ℕ := if x ≤ h then x else 3 * h + 1 - x

def okMu0 (h k x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ k then h + x else if h + 1 ≤ x ∧ x ≤ h + k then x - h else x

def okBare (h k x : ℕ) : Prop := (1 ≤ x ∧ x ≤ k) ∨ (h + 1 ≤ x ∧ x ≤ h + k)

instance (h k x : ℕ) : Decidable (okBare h k x) := by
  unfold okBare; infer_instance

def okCn (h k x : ℕ) : ℕ := if x = 0 then 0 else if x ≤ h then x - k else x - 2 * k

def okMposn (h k c : ℕ) : ℕ := if c = 0 then 0 else if c ≤ h - k then c + k else c + 2 * k

/-! Lifting to `ZMod (2 * h + 1)`. -/

def okL (h : ℕ) (f : ℕ → ℕ) (i : ZMod (2 * h + 1)) : ZMod (2 * h + 1) :=
  ((f i.val : ℕ) : ZMod (2 * h + 1))

lemma ok_val_cast {h y : ℕ} (hy : y < 2 * h + 1) :
    ((y : ℕ) : ZMod (2 * h + 1)).val = y := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]

lemma ok_succ {h : ℕ} (i : ZMod (2 * h + 1)) :
    i + 1 = ((i.val + 1 : ℕ) : ZMod (2 * h + 1)) := by
  push_cast; rw [ZMod.natCast_zmod_val]

lemma ok_self (h : ℕ) : ((2 * h + 1 : ℕ) : ZMod (2 * h + 1)) = 0 :=
  ZMod.natCast_self _

lemma okL_val {h : ℕ} {f : ℕ → ℕ} (hf : ∀ x < 2 * h + 1, f x < 2 * h + 1)
    (i : ZMod (2 * h + 1)) : (okL h f i).val = f i.val :=
  ok_val_cast (hf _ (ZMod.val_lt i))

lemma okL_invol {h : ℕ} {f : ℕ → ℕ} (hf : ∀ x < 2 * h + 1, f x < 2 * h + 1)
    (hi : ∀ x < 2 * h + 1, f (f x) = x) (i : ZMod (2 * h + 1)) : okL h f (okL h f i) = i := by
  unfold okL
  rw [ok_val_cast (hf _ (ZMod.val_lt i)), hi _ (ZMod.val_lt i), ZMod.natCast_zmod_val]

lemma okPn_lt (h : ℕ) : ∀ x < 2 * h + 1, okPn h x < 2 * h + 1 := by
  intro x hx; unfold okPn; split_ifs <;> omega

lemma okPn_inv (h : ℕ) : ∀ x < 2 * h + 1, okPn h (okPn h x) = x := by
  intro x hx; unfold okPn; split_ifs <;> omega

lemma okMu0_lt (h k : ℕ) (hk : k + 1 ≤ h) : ∀ x < 2 * h + 1, okMu0 h k x < 2 * h + 1 := by
  intro x hx; unfold okMu0; split_ifs <;> omega

lemma okMu0_inv (h k : ℕ) (hk : k + 1 ≤ h) : ∀ x < 2 * h + 1, okMu0 h k (okMu0 h k x) = x := by
  intro x hx; unfold okMu0; split_ifs <;> omega


/-- The step size at a position, as a residue. -/
def okStep (h x : ℕ) : ZMod (2 * h + 1) :=
  if x < h then 1 else if x = h then (h : ZMod (2 * h + 1)) else if x < 2 * h then -1
  else (h : ZMod (2 * h + 1))

lemma ok_step (h : ℕ) (hh : 1 ≤ h) (i : ZMod (2 * h + 1)) :
    okL h (okPn h) (i + 1) - okL h (okPn h) i = okStep h i.val := by
  have hx := ZMod.val_lt i
  have hs := ok_self h
  push_cast at hs
  unfold okL
  rw [ok_succ i]
  generalize i.val = x at hx ⊢
  rcases Nat.lt_or_ge (x + 1) (2 * h + 1) with h1 | h1
  · rw [ok_val_cast h1]
    unfold okStep
    split_ifs with c1 c2 c3
    · rw [show okPn h (x + 1) = x + 1 by unfold okPn; split_ifs <;> omega,
        show okPn h x = x by unfold okPn; split_ifs <;> omega]
      push_cast; ring
    · rw [c2]
      rw [show okPn h (h + 1) = h + h by unfold okPn; split_ifs <;> omega,
        show okPn h h = h by unfold okPn; split_ifs <;> omega]
      push_cast; ring
    · rw [show okPn h x = okPn h (x + 1) + 1 by unfold okPn; split_ifs <;> omega]
      push_cast; ring
    · omega
  · have hx2 : x = 2 * h := by omega
    subst hx2
    rw [show ((2 * h + 1 : ℕ) : ZMod (2 * h + 1)).val = 0 by rw [ZMod.val_natCast, Nat.mod_self]]
    unfold okStep
    split_ifs <;> try omega
    rw [show okPn h 0 = 0 by unfold okPn; split_ifs <;> omega,
      show okPn h (2 * h) = h + 1 by unfold okPn; split_ifs <;> omega]
    push_cast
    linear_combination (-1 : ZMod (2 * h + 1)) * hs

lemma ok_unit_h (h : ℕ) : IsUnit ((h : ℕ) : ZMod (2 * h + 1)) := by
  have hs := ok_self h
  push_cast at hs
  refine isUnit_iff_exists_inv.mpr ⟨-2, ?_⟩
  linear_combination (-1 : ZMod (2 * h + 1)) * hs


lemma okCn_lt (h k : ℕ) (hk : k + 1 ≤ h) (x : ℕ) (hx : x < 2 * h + 1)
    (hb : ¬ okBare h k x) : okCn h k x < 2 * h + 1 - 2 * k := by
  revert hb; unfold okBare okCn; intro hb; split_ifs <;> omega

def okMark (h k : ℕ) (hk : k + 1 ≤ h) (i : ZMod (2 * h + 1)) :
    Option (Fin (2 * h + 1 - 2 * k)) :=
  if hb : okBare h k i.val then none else some ⟨okCn h k i.val, okCn_lt h k hk _ (ZMod.val_lt i) hb⟩

lemma okMark_none {h k : ℕ} {hk : k + 1 ≤ h} {i : ZMod (2 * h + 1)} :
    okMark h k hk i = none ↔ okBare h k i.val := by
  unfold okMark; split_ifs <;> simp [*]

lemma okMark_some {h k : ℕ} {hk : k + 1 ≤ h} {i : ZMod (2 * h + 1)}
    {c : Fin (2 * h + 1 - 2 * k)} :
    okMark h k hk i = some c ↔ ¬ okBare h k i.val ∧ c.val = okCn h k i.val := by
  unfold okMark; split_ifs with hb
  · simp [hb]
  · simp only [hb, not_false_eq_true, true_and, Option.some.injEq]
    constructor
    · intro e; rw [← e]
    · intro e; exact Fin.ext e.symm

def okMpos (h k : ℕ) (c : Fin (2 * h + 1 - 2 * k)) : ZMod (2 * h + 1) :=
  ((okMposn h k c.val : ℕ) : ZMod (2 * h + 1))

lemma okMpos_val (h k : ℕ) (hk : k + 1 ≤ h) (c : Fin (2 * h + 1 - 2 * k)) :
    (okMpos h k c).val = okMposn h k c.val := by
  have := c.isLt
  apply ok_val_cast; unfold okMposn; split_ifs <;> omega

/-! The switch. -/

def okTail (x : ℕ) : Prop := x = 0 ∨ (x % 2 = 1 ∧ 3 ≤ x)

def okHead (x : ℕ) : Prop := x = 1 ∨ (x % 2 = 0 ∧ 4 ≤ x)

instance (x : ℕ) : Decidable (okTail x) := by
  unfold okTail; infer_instance

instance (x : ℕ) : Decidable (okHead x) := by
  unfold okHead; infer_instance

/-- The pairing: `x` is the residue at which the step starts, `i` its position. -/
def okMun (h k x i : ℕ) : ℕ :=
  if okTail x ∧ i = 1 then h + 2
  else if okTail x ∧ i = 2 then h + 1
  else if okHead x ∧ i = h + 1 then 2
  else if okHead x ∧ i = h + 2 then 1
  else okMu0 h k i

lemma okMun_lt (h k : ℕ) (hk : k + 1 ≤ h) (hk2 : 2 ≤ k) (x : ℕ) :
    ∀ i < 2 * h + 1, okMun h k x i < 2 * h + 1 := by
  intro i hi; unfold okMun okMu0; split_ifs <;> omega

/-- The pairing as a map of residues and positions. -/
def okMu (h k : ℕ) (x i : ZMod (2 * h + 1)) : ZMod (2 * h + 1) :=
  ((okMun h k x.val i.val : ℕ) : ZMod (2 * h + 1))

lemma okMu_val (h k : ℕ) (hk : k + 1 ≤ h) (hk2 : 2 ≤ k) (x i : ZMod (2 * h + 1)) :
    (okMu h k x i).val = okMun h k x.val i.val :=
  ok_val_cast (okMun_lt h k hk hk2 _ _ (ZMod.val_lt i))

lemma okd_val_add_one {h : ℕ} (x : ZMod (2 * h + 1)) :
    (x + 1).val = if x.val < 2 * h then x.val + 1 else 0 := by
  have hx := ZMod.val_lt x
  rw [ok_succ x, ZMod.val_natCast]
  split_ifs with c
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show x.val + 1 = 2 * h + 1 by omega, Nat.mod_self]

lemma okd_val_sub_one {h : ℕ} (x : ZMod (2 * h + 1)) :
    (x + -1).val = if 1 ≤ x.val then x.val - 1 else 2 * h := by
  have hx := ZMod.val_lt x
  have hs := ok_self h
  push_cast at hs
  have e : x + -1 = ((x.val + 2 * h : ℕ) : ZMod (2 * h + 1)) := by
    push_cast; rw [ZMod.natCast_zmod_val]; linear_combination (-1 : ZMod (2 * h + 1)) * hs
  rw [e, ZMod.val_natCast]
  split_ifs with c
  · rw [show x.val + 2 * h = (x.val - 1) + (2 * h + 1) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show x.val = 0 by omega, zero_add]; exact Nat.mod_eq_of_lt (by omega)

lemma okd_mun_low (h k v i : ℕ) (hk : k + 1 ≤ h) (hi : 1 ≤ i ∧ i ≤ k) :
    okMun h k v i = if okTail v ∧ i = 1 then h + 2 else if okTail v ∧ i = 2 then h + 1
      else h + i := by
  unfold okMun okMu0
  have a1 : ¬ i = h + 1 := by omega
  have a2 : ¬ i = h + 2 := by omega
  simp only [a1, a2, and_false, ite_false, if_pos hi]

lemma okd_mun_high (h k w j : ℕ) (hk : k + 1 ≤ h) (_hk2 : 2 ≤ k) (hj : h + 1 ≤ j ∧ j ≤ h + k) :
    okMun h k w j = if okHead w ∧ j = h + 1 then 2 else if okHead w ∧ j = h + 2 then 1
      else j - h := by
  unfold okMun okMu0
  have a1 : ¬ j = 1 := by omega
  have a2 : ¬ j = 2 := by omega
  have a3 : ¬ (1 ≤ j ∧ j ≤ k) := by omega
  simp only [a1, a2, a3, and_false, ite_false, if_pos hj]

lemma okd_nat_plus (h k v i : ℕ) (hk : k + 1 ≤ h) (hk2 : 2 ≤ k) (hv : v ≤ 2 * h)
    (hi : 1 ≤ i ∧ i ≤ k) :
    okMun h k (if v < 2 * h then v + 1 else 0) (okMun h k v i) = i := by
  have hC : okHead (if v < 2 * h then v + 1 else 0) ↔ okTail v := by
    unfold okHead okTail
    split_ifs with c
    · constructor <;> intro hh <;> rcases hh with hh | hh <;> omega
    · have e : v = 2 * h := by omega
      subst e
      constructor
      · intro hh; rcases hh with hh | hh <;> first | omega | exact hh.elim
      · intro hh; exfalso; rcases hh with hh | hh <;> omega
  generalize (if v < 2 * h then v + 1 else 0) = w at hC ⊢
  rw [okd_mun_low h k v i hk hi]
  by_cases hp : okTail v
  · have hq : okHead w := hC.mpr hp
    rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | h3
    · simp only [hp, and_self, ite_true]
      rw [okd_mun_high h k w _ hk hk2 (by omega)]
      simp [hq]
    · simp only [hp, true_and, show ¬ (2 = 1) by omega, ite_false, ite_true]
      rw [okd_mun_high h k w _ hk hk2 (by omega)]
      simp [hq]
    · simp only [hp, true_and, show ¬ (i = 1) by omega, show ¬ (i = 2) by omega, ite_false]
      rw [okd_mun_high h k w _ hk hk2 (by omega)]
      simp only [show ¬ (h + i = h + 1) by omega, show ¬ (h + i = h + 2) by omega, and_false,
        ite_false]
      omega
  · have hq : ¬ okHead w := fun e => hp (hC.mp e)
    simp only [hp, false_and, ite_false]
    rw [okd_mun_high h k w _ hk hk2 (by omega)]
    simp only [hq, false_and, ite_false]
    omega

lemma okd_nat_minus (h k v i : ℕ) (hk : k + 1 ≤ h) (hk2 : 2 ≤ k) (hv : v ≤ 2 * h)
    (hi : h + 1 ≤ i ∧ i ≤ h + k) :
    okMun h k (if 1 ≤ v then v - 1 else 2 * h) (okMun h k v i) = i := by
  have hC : okTail (if 1 ≤ v then v - 1 else 2 * h) ↔ okHead v := by
    unfold okHead okTail
    split_ifs with c
    · constructor <;> intro hh <;> rcases hh with hh | hh <;> omega
    · have e : v = 0 := by omega
      subst e
      constructor
      · intro hh; exfalso; rcases hh with hh | hh <;> omega
      · intro hh; exfalso; rcases hh with hh | hh <;> omega
  generalize (if 1 ≤ v then v - 1 else 2 * h) = w at hC ⊢
  rw [okd_mun_high h k v i hk hk2 hi]
  by_cases hp : okHead v
  · have hq : okTail w := hC.mpr hp
    rcases (show i = h + 1 ∨ i = h + 2 ∨ h + 3 ≤ i by omega) with rfl | rfl | h3
    · simp only [hp, and_self, ite_true]
      rw [okd_mun_low h k w _ hk (by omega)]
      simp [hq]
    · simp only [hp, true_and, show ¬ (h + 2 = h + 1) by omega, ite_false, ite_true]
      rw [okd_mun_low h k w _ hk (by omega)]
      simp [hq]
    · simp only [hp, true_and, show ¬ (i = h + 1) by omega, show ¬ (i = h + 2) by omega,
        ite_false]
      rw [okd_mun_low h k w _ hk (by omega)]
      simp only [show ¬ (i - h = 1) by omega, show ¬ (i - h = 2) by omega, and_false,
        ite_false]
      omega
  · have hq : ¬ okTail w := fun e => hp (hC.mp e)
    simp only [hp, false_and, ite_false]
    rw [okd_mun_low h k w _ hk (by omega)]
    simp only [hq, false_and, ite_false]
    omega

/-- The switched translated system of section 2 (used for `k` odd, `k ≥ 3`). -/
def okData (h k : ℕ) (hk : k + 1 ≤ h) (hk2 : 2 ≤ k) :
    TransPre (2 * h + 1) (2 * h + 1 - 2 * k) where
  P := okL h (okPn h)
  pos := okL h (okPn h)
  mark := okMark h k hk
  mpos := okMpos h k
  μ := okMu h k
  P_pos b := okL_invol (okPn_lt h) (okPn_inv h) b
  pos_P i := okL_invol (okPn_lt h) (okPn_inv h) i
  mark_mpos c := by
    have := c.isLt
    rw [okMark_some, okMpos_val h k hk]
    unfold okBare okCn okMposn
    constructor
    · split_ifs <;> omega
    · split_ifs <;> omega
  mpos_mark i c hc := by
    rw [okMark_some] at hc
    obtain ⟨hb, hcv⟩ := hc
    have hx := ZMod.val_lt i
    unfold okMpos
    rw [hcv, ← ZMod.natCast_zmod_val i]
    congr 1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
    unfold okBare at hb; unfold okMposn okCn; split_ifs <;> omega
  μ_mark x i c hc := by
    rw [okMark_some] at hc
    have hb := hc.1
    unfold okBare at hb
    unfold okMu
    rw [show okMun h k x.val i.val = i.val by
      unfold okMun okMu0 okTail okHead; split_ifs <;> omega, ZMod.natCast_zmod_val]
  μ_bare x i hi := by
    rw [okMark_none] at hi
    have hx := ZMod.val_lt i
    refine ⟨?_, ?_⟩
    · rw [okMark_none, okMu_val h k hk hk2]
      unfold okBare at hi ⊢; unfold okMun okMu0 okTail okHead; split_ifs <;> omega
    · have hh : 1 ≤ h := by omega
      rw [ok_step h hh, ok_step h hh, okMu_val h k hk hk2]
      unfold okBare at hi
      unfold okStep okMun okMu0 okTail okHead
      split_ifs <;> first | omega | simp
  μ_μ x i hi := by
    have hh : 1 ≤ h := by omega
    rw [okMark_none] at hi
    have hxv := ZMod.val_lt x
    rw [ok_step h hh]
    unfold okMu
    rw [ok_val_cast (okMun_lt h k hk hk2 _ _ (ZMod.val_lt i))]
    conv_rhs => rw [← ZMod.natCast_zmod_val i]
    congr 1
    unfold okBare at hi
    rcases hi with hi | hi
    · rw [show okStep h i.val = 1 by unfold okStep; rw [if_pos (show i.val < h by omega)],
        okd_val_add_one]
      exact okd_nat_plus h k _ _ hk hk2 (by omega) hi
    · rw [show okStep h i.val = -1 by unfold okStep; split_ifs <;> first | omega | rfl,
        okd_val_sub_one]
      exact okd_nat_minus h k _ _ hk hk2 (by omega) hi
  unit c := by
    have hh : 1 ≤ h := by omega
    rw [ok_step h hh]
    unfold okStep
    split_ifs
    · exact isUnit_one
    · exact ok_unit_h h
    · exact isUnit_one.neg
    · exact ok_unit_h h

/-- The row system of the switched translated system. -/
def okSys (h k : ℕ) (hk : k + 1 ≤ h) (hk2 : 2 ≤ k) :
    Sys (ZMod (2 * h + 1)) (ZMod (2 * h + 1) ⊕ Fin (2 * h + 1 - 2 * k)) :=
  (okData h k hk hk2).sys

end WhiteGenus
