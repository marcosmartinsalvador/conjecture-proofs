import conjectures.white_genus.TransVar

/-!
# The system of the narrow gap `m = n + 2` (PROOF.md, section 3): the data

`m = 2 h + 3`, `h ≥ 4` (so `m ≥ 11`), `n = m - 2 = 2 h + 1` marks; `M = m`. Natural numbers
`< m` stand for residues and positions.

* Base list: `P x = x` for `x ≤ h`, `P x = 3 h + 3 - x` for `h < x ≤ 2 h + 2` (an involution,
  so `pos = P`): `0, 1, …, h, 2 h + 2, 2 h + 1, …, h + 1`. Steps: `+1` at the positions
  `0, …, h - 1`; `h + 2` at the position `h`; `-1` at the positions `h + 1, …, 2 h + 1`;
  `h + 2` at the closing position `2 h + 2` (`gapStep`). `2 (h + 2) = 1`, so `h + 2` is a unit.
* Kinds (effective positions): the kinds `1` and `h + 1` are bare (steps `+1` and `-1`),
  paired with each other by `μ` (`gapMun`); every other kind `e` carries the mark `gapCn h e`
  (`0 ↦ 0`, `2, …, h ↦ 1, …, h - 1`, `h + 2, …, 2 h + 2 ↦ h, …, 2 h`); `gapMposn` is the
  inverse.
* The window: the positions `h + 1, …, h + 5` (all with step `-1`, as `h ≥ 4`). The kind of
  the step at the position `i = h + 1 + s` (`0 ≤ s ≤ 4`) that starts at the residue `x` is
  `h + 1 + T_j[s]`, where `T_j` is the word number `j = (3 - x) mod m` of the table of
  section 3: `T_0, …, T_6 = 31204, 14203, 13204, 14203, 42301, 12304, 43102`, and for
  `7 ≤ j < m`: `31204` if `j` is odd, `41203` if `j` is even. Outside the window the kind is
  the position. In the file: `gapWn h x` is the number of the word of `x` among the nine
  words `0, …, 6`, `7 = 31204`, `8 = 41203`; `gapD w s` is the digit `s` of the word `w` and
  `gapE w d` the place of the digit `d` in the word `w`. Each word is a permutation of
  `0, …, 4` with the digit `0` at the place `3`.

Facts for the fields of `gapData` (all tested by machine for `h = 4, …, 19`):

* `eff_effinv`, `effinv_eff`: each word is a permutation (`gapE w (gapD w s) = s` and
  `gapD w (gapE w d) = d` for `w < 9`, `s, d < 5`: a finite check), and the window is mapped
  to itself.
* `eff_step`: the window is mapped to itself and all its steps are `-1`.
* `rowinv`: defined as `Function.invFun` of the row map `i ↦ eff (P i + r) i`; so
  `rowinv_eff` and `eff_rowinv` follow from the row map being injective, hence bijective
  (`Finite.injective_iff_bijective`, `Function.leftInverse_invFun`,
  `Function.rightInverse_invFun`). Injectivity: outside the window the row map is the
  identity and it maps the window to itself. At the position `h + 1 + s` the residue of row
  `r` is `x = 2 h + 2 - s + r (mod m)`, whose word has the number `j₀ + s (mod m)` with
  `j₀ = (4 - r) mod m`. So the kinds in the window of row `r` are `h + 1 +` the digits
  `T_{j₀}[0], T_{j₀+1}[1], T_{j₀+2}[2], T_{j₀+3}[3], T_{j₀+4}[4]` (indices mod `m`), and one
  must check that these five digits are distinct. By the value `v` of `r` (`0 ≤ v < m`):
  `v = 0, 1, 2, 3, 4` give `j₀ = 4, 3, 2, 1, 0`; `v = 5, 6, 7, 8` give
  `j₀ = m - 1, m - 2, m - 3, m - 4` (the five words wrap around to `T_0, …`);
  `9 ≤ v ≤ m - 3` gives `7 ≤ j₀` and `j₀ + 4 ≤ m - 1` (two cases by the parity of `v`:
  the digit strings `31204` and `41203`); `v = m - 2, m - 1` give `j₀ = 6, 5`. The digit
  strings that occur are `12304, 13204, 14302, 31204, 34201, 41203, 42103`.
* `μ_bare`: the kinds `1` (step `+1`) and `h + 1` (step `-1`).
* `unit`: every step is `1`, `-1` or `h + 2`.
-/

open Function

namespace WhiteGenus

/-! Nat-level data, `M = 2 * h + 3`. -/

def gapPn (h x : ℕ) : ℕ := if x ≤ h then x else 3 * h + 3 - x

def gapMun (h e : ℕ) : ℕ := if e = 1 then h + 1 else if e = h + 1 then 1 else e

def gapBare (h e : ℕ) : Prop := e = 1 ∨ e = h + 1

instance (h e : ℕ) : Decidable (gapBare h e) := by
  unfold gapBare; infer_instance

def gapCn (h e : ℕ) : ℕ := if e = 0 then 0 else if e ≤ h then e - 1 else e - 2

def gapMposn (h c : ℕ) : ℕ := if c = 0 then 0 else if c ≤ h - 1 then c + 1 else c + 2

/-- The digit `s` of the word number `w`: the words `0, …, 6` are
`31204, 14203, 13204, 14203, 42301, 12304, 43102`, the word `7` is `31204`, the word `8` is
`41203`. -/
def gapD (w s : ℕ) : ℕ :=
  match w, s with
  | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 0 | 0, 4 => 4
  | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 2 | 1, 3 => 0 | 1, 4 => 3
  | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 2 | 2, 3 => 0 | 2, 4 => 4
  | 3, 0 => 1 | 3, 1 => 4 | 3, 2 => 2 | 3, 3 => 0 | 3, 4 => 3
  | 4, 0 => 4 | 4, 1 => 2 | 4, 2 => 3 | 4, 3 => 0 | 4, 4 => 1
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 3 | 5, 3 => 0 | 5, 4 => 4
  | 6, 0 => 4 | 6, 1 => 3 | 6, 2 => 1 | 6, 3 => 0 | 6, 4 => 2
  | 7, 0 => 3 | 7, 1 => 1 | 7, 2 => 2 | 7, 3 => 0 | 7, 4 => 4
  | 8, 0 => 4 | 8, 1 => 1 | 8, 2 => 2 | 8, 3 => 0 | 8, 4 => 3
  | _, _ => 0

/-- The place of the digit `d` in the word number `w`. -/
def gapE (w d : ℕ) : ℕ :=
  match w, d with
  | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 0 | 0, 4 => 4
  | 1, 0 => 3 | 1, 1 => 0 | 1, 2 => 2 | 1, 3 => 4 | 1, 4 => 1
  | 2, 0 => 3 | 2, 1 => 0 | 2, 2 => 2 | 2, 3 => 1 | 2, 4 => 4
  | 3, 0 => 3 | 3, 1 => 0 | 3, 2 => 2 | 3, 3 => 4 | 3, 4 => 1
  | 4, 0 => 3 | 4, 1 => 4 | 4, 2 => 1 | 4, 3 => 2 | 4, 4 => 0
  | 5, 0 => 3 | 5, 1 => 0 | 5, 2 => 1 | 5, 3 => 2 | 5, 4 => 4
  | 6, 0 => 3 | 6, 1 => 2 | 6, 2 => 4 | 6, 3 => 1 | 6, 4 => 0
  | 7, 0 => 3 | 7, 1 => 1 | 7, 2 => 2 | 7, 3 => 0 | 7, 4 => 4
  | 8, 0 => 3 | 8, 1 => 1 | 8, 2 => 2 | 8, 3 => 4 | 8, 4 => 0
  | _, _ => 0

/-- The number (among the nine words) of the word of the residue `x`: the word
`T_j`, `j = (3 - x) mod m`. -/
def gapWn (h x : ℕ) : ℕ :=
  if x ≤ 3 then 3 - x
  else if 2 * h + 6 - x < 7 then 2 * h + 6 - x
  else if (2 * h + 6 - x) % 2 = 1 then 7 else 8

/-- The kind of the step at the position `i` that starts at the residue `x`. -/
def gapEffn (h x i : ℕ) : ℕ :=
  if h + 1 ≤ i ∧ i ≤ h + 5 then h + 1 + gapD (gapWn h x) (i - (h + 1)) else i

/-- The position of the step of kind `e` that starts at the residue `x`. -/
def gapEffinvn (h x e : ℕ) : ℕ :=
  if h + 1 ≤ e ∧ e ≤ h + 5 then h + 1 + gapE (gapWn h x) (e - (h + 1)) else e

/-! Lifting to `ZMod (2 * h + 3)`. -/

instance gapNeZero (h : ℕ) : NeZero (2 * h + 3) := ⟨by omega⟩

def gapL (h : ℕ) (f : ℕ → ℕ) (i : ZMod (2 * h + 3)) : ZMod (2 * h + 3) :=
  ((f i.val : ℕ) : ZMod (2 * h + 3))

def gapL2 (h : ℕ) (f : ℕ → ℕ → ℕ) (x i : ZMod (2 * h + 3)) : ZMod (2 * h + 3) :=
  ((f x.val i.val : ℕ) : ZMod (2 * h + 3))

lemma gap_val_cast {h y : ℕ} (hy : y < 2 * h + 3) :
    ((y : ℕ) : ZMod (2 * h + 3)).val = y := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]

lemma gapCn_lt (h x : ℕ) (hx : x < 2 * h + 3) (hb : ¬ gapBare h x) :
    gapCn h x < 2 * h + 1 := by
  revert hb; unfold gapBare gapCn; intro hb; split_ifs <;> omega

def gapMark (h : ℕ) (i : ZMod (2 * h + 3)) : Option (Fin (2 * h + 1)) :=
  if hb : gapBare h i.val then none
  else some ⟨gapCn h i.val, gapCn_lt h _ (ZMod.val_lt i) hb⟩

def gapMpos (h : ℕ) (c : Fin (2 * h + 1)) : ZMod (2 * h + 3) :=
  ((gapMposn h c.val : ℕ) : ZMod (2 * h + 3))

/-- The step size at a position, as a residue. -/
def gapStep (h x : ℕ) : ZMod (2 * h + 3) :=
  if x < h then 1 else if x = h then ((h + 2 : ℕ) : ZMod (2 * h + 3))
  else if x < 2 * h + 2 then -1 else ((h + 2 : ℕ) : ZMod (2 * h + 3))

/-! Value lemmas (used by `GapCyc.lean` and `GapCert.lean`). -/

lemma gapd_succ {h : ℕ} (i : ZMod (2 * h + 3)) :
    i + 1 = ((i.val + 1 : ℕ) : ZMod (2 * h + 3)) := by
  push_cast; rw [ZMod.natCast_zmod_val]

lemma gapd_self (h : ℕ) : ((2 * h + 3 : ℕ) : ZMod (2 * h + 3)) = 0 :=
  ZMod.natCast_self _

lemma gapd_D_le (w s : ℕ) : gapD w s ≤ 4 := by
  unfold gapD; split <;> omega

lemma gapd_E_le (w s : ℕ) : gapE w s ≤ 4 := by
  unfold gapE; split <;> omega

lemma gapd_DE : ∀ w < 9, ∀ s < 5, gapD w s < 5 ∧ gapE w (gapD w s) = s := by decide

lemma gapd_ED : ∀ w < 9, ∀ d < 5, gapE w d < 5 ∧ gapD w (gapE w d) = d := by decide

lemma gapd_Wn_lt (h x : ℕ) : gapWn h x < 9 := by
  unfold gapWn; split_ifs <;> omega

lemma gapPn_lt (h : ℕ) : ∀ x < 2 * h + 3, gapPn h x < 2 * h + 3 := by
  intro x hx; unfold gapPn; split_ifs <;> omega

lemma gapPn_inv (h : ℕ) : ∀ x < 2 * h + 3, gapPn h (gapPn h x) = x := by
  intro x hx; unfold gapPn; split_ifs <;> omega

lemma gapMun_lt (h : ℕ) : ∀ x < 2 * h + 3, gapMun h x < 2 * h + 3 := by
  intro x hx; unfold gapMun; split_ifs <;> omega

lemma gapEffn_lt (h : ℕ) (hh : 4 ≤ h) (x : ℕ) : ∀ i < 2 * h + 3, gapEffn h x i < 2 * h + 3 := by
  intro i hi
  have := gapd_D_le (gapWn h x) (i - (h + 1))
  unfold gapEffn; split_ifs <;> omega

lemma gapEffinvn_lt (h : ℕ) (hh : 4 ≤ h) (x : ℕ) :
    ∀ i < 2 * h + 3, gapEffinvn h x i < 2 * h + 3 := by
  intro i hi
  have := gapd_E_le (gapWn h x) (i - (h + 1))
  unfold gapEffinvn; split_ifs <;> omega

lemma gapP_val (h : ℕ) (i : ZMod (2 * h + 3)) : (gapL h (gapPn h) i).val = gapPn h i.val :=
  gap_val_cast (gapPn_lt h _ (ZMod.val_lt i))

lemma gapMu_val (h : ℕ) (i : ZMod (2 * h + 3)) :
    (gapL h (gapMun h) i).val = gapMun h i.val :=
  gap_val_cast (gapMun_lt h _ (ZMod.val_lt i))

lemma gapEff_val (h : ℕ) (hh : 4 ≤ h) (x i : ZMod (2 * h + 3)) :
    (gapL2 h (gapEffn h) x i).val = gapEffn h x.val i.val :=
  gap_val_cast (gapEffn_lt h hh _ _ (ZMod.val_lt i))

lemma gapEffinv_val (h : ℕ) (hh : 4 ≤ h) (x i : ZMod (2 * h + 3)) :
    (gapL2 h (gapEffinvn h) x i).val = gapEffinvn h x.val i.val :=
  gap_val_cast (gapEffinvn_lt h hh _ _ (ZMod.val_lt i))

lemma gapMark_none {h : ℕ} {i : ZMod (2 * h + 3)} :
    gapMark h i = none ↔ gapBare h i.val := by
  unfold gapMark; split_ifs <;> simp [*]

lemma gapMark_some {h : ℕ} {i : ZMod (2 * h + 3)} {c : Fin (2 * h + 1)} :
    gapMark h i = some c ↔ ¬ gapBare h i.val ∧ c.val = gapCn h i.val := by
  unfold gapMark; split_ifs with hb
  · simp [hb]
  · simp only [hb, not_false_eq_true, true_and, Option.some.injEq]
    constructor
    · intro e; rw [← e]
    · intro e; exact Fin.ext e.symm

lemma gapMpos_val (h : ℕ) (hh : 1 ≤ h) (c : Fin (2 * h + 1)) :
    (gapMpos h c).val = gapMposn h c.val := by
  have := c.isLt
  apply gap_val_cast; unfold gapMposn; split_ifs <;> omega

lemma gap_val_add_one {h : ℕ} (x : ZMod (2 * h + 3)) :
    (x + 1).val = if x.val < 2 * h + 2 then x.val + 1 else 0 := by
  have hx := ZMod.val_lt x
  rw [gapd_succ x, ZMod.val_natCast]
  split_ifs with c
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show x.val + 1 = 2 * h + 3 by omega, Nat.mod_self]

lemma gap_val_sub_one {h : ℕ} (x : ZMod (2 * h + 3)) :
    (x - 1).val = if 1 ≤ x.val then x.val - 1 else 2 * h + 2 := by
  have hx := ZMod.val_lt x
  have hs := gapd_self h
  push_cast at hs
  have e : x - 1 = ((x.val + (2 * h + 2) : ℕ) : ZMod (2 * h + 3)) := by
    push_cast; rw [ZMod.natCast_zmod_val]; linear_combination (-1 : ZMod (2 * h + 3)) * hs
  rw [e, ZMod.val_natCast]
  split_ifs with c
  · rw [show x.val + (2 * h + 2) = (x.val - 1) + (2 * h + 3) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [show x.val = 0 by omega, zero_add]; exact Nat.mod_eq_of_lt (by omega)

lemma gap_step (h : ℕ) (hh : 1 ≤ h) (i : ZMod (2 * h + 3)) :
    gapL h (gapPn h) (i + 1) - gapL h (gapPn h) i = gapStep h i.val := by
  have hx := ZMod.val_lt i
  have hs := gapd_self h
  push_cast at hs
  unfold gapL
  rw [gapd_succ i]
  generalize i.val = x at hx ⊢
  rcases Nat.lt_or_ge (x + 1) (2 * h + 3) with h1 | h1
  · rw [gap_val_cast h1]
    unfold gapStep
    split_ifs with c1 c2 c3
    · rw [show gapPn h (x + 1) = x + 1 by unfold gapPn; split_ifs <;> omega,
        show gapPn h x = x by unfold gapPn; split_ifs <;> omega]
      push_cast; ring
    · rw [c2]
      rw [show gapPn h (h + 1) = h + (h + 2) by unfold gapPn; split_ifs <;> omega,
        show gapPn h h = h by unfold gapPn; split_ifs <;> omega]
      push_cast; ring
    · rw [show gapPn h x = gapPn h (x + 1) + 1 by unfold gapPn; split_ifs <;> omega]
      push_cast; ring
    · omega
  · have hx2 : x = 2 * h + 2 := by omega
    subst hx2
    rw [show ((2 * h + 2 + 1 : ℕ) : ZMod (2 * h + 3)).val = 0 by
      rw [ZMod.val_natCast, show 2 * h + 2 + 1 = 2 * h + 3 by omega, Nat.mod_self]]
    unfold gapStep
    split_ifs <;> try omega
    rw [show gapPn h 0 = 0 by unfold gapPn; split_ifs <;> omega,
      show gapPn h (2 * h + 2) = h + 1 by unfold gapPn; split_ifs <;> omega]
    push_cast
    linear_combination (-1 : ZMod (2 * h + 3)) * hs

lemma gapd_unit (h : ℕ) : IsUnit ((h + 2 : ℕ) : ZMod (2 * h + 3)) := by
  have hs := gapd_self h
  push_cast at hs ⊢
  refine isUnit_iff_exists_inv.mpr ⟨2, ?_⟩
  linear_combination hs

/-! The row map. -/

def gapd_W1 (j : ℕ) : ℕ := if j < 7 then j else if j % 2 = 1 then 7 else 8

def gapd_code (h v : ℕ) : ℕ :=
  if v ≤ 8 then v else if v = 2 * h + 1 then 9 else if v = 2 * h + 2 then 10
  else if v % 2 = 0 then 11 else 12

def gapd_tab (c s : ℕ) : ℕ :=
  if c ≤ 4 then gapd_W1 (4 - c + s)
  else if c ≤ 8 then (if c - 4 ≤ s then 4 + s - c else if (1 + c + s) % 2 = 1 then 7 else 8)
  else if c = 9 then gapd_W1 (6 + s)
  else if c = 10 then gapd_W1 (5 + s)
  else if c = 11 then (if (1 + s) % 2 = 1 then 7 else 8)
  else (if s % 2 = 1 then 7 else 8)

lemma gapd_code_lt (h v : ℕ) : gapd_code h v < 13 := by
  unfold gapd_code; split_ifs <;> omega

lemma gapd_tab_inj : ∀ c < 13, ∀ s < 5, ∀ t < 5,
    gapD (gapd_tab c s) s = gapD (gapd_tab c t) t → s = t := by decide

lemma gapd_res (h v s : ℕ) (hv : v < 2 * h + 3) (hs : s < 5) (_hh : 4 ≤ h) :
    (2 * h + 2 - s + v) % (2 * h + 3) = if s + 1 ≤ v then v - s - 1 else 2 * h + 2 - s + v := by
  split_ifs with c
  · rw [show 2 * h + 2 - s + v = (v - s - 1) + (2 * h + 3) by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt (by omega)

lemma gapd_word (h v s : ℕ) (hh : 4 ≤ h) (hv : v < 2 * h + 3) (hs : s < 5) :
    gapWn h ((2 * h + 2 - s + v) % (2 * h + 3)) = gapd_tab (gapd_code h v) s := by
  rw [gapd_res h v s hv hs hh]
  unfold gapd_code
  by_cases c1 : v ≤ 8
  · rw [if_pos c1]
    interval_cases v <;>
    · simp only [gapd_tab]; norm_num
      unfold gapWn; try unfold gapd_W1
      split_ifs <;> omega
  rw [if_neg c1]
  by_cases c2 : v = 2 * h + 1
  · rw [if_pos c2, show gapd_tab 9 s = gapd_W1 (6 + s) by unfold gapd_tab; norm_num,
      if_pos (by omega)]
    unfold gapWn gapd_W1; split_ifs <;> omega
  rw [if_neg c2]
  by_cases c3 : v = 2 * h + 2
  · rw [if_pos c3, show gapd_tab 10 s = gapd_W1 (5 + s) by unfold gapd_tab; norm_num,
      if_pos (by omega)]
    unfold gapWn gapd_W1; split_ifs <;> omega
  rw [if_neg c3, if_pos (by omega)]
  by_cases c4 : v % 2 = 0
  · rw [if_pos c4, show gapd_tab 11 s = (if (1 + s) % 2 = 1 then 7 else 8) by
      unfold gapd_tab; norm_num]
    unfold gapWn; split_ifs <;> omega
  · rw [if_neg c4, show gapd_tab 12 s = (if s % 2 = 1 then 7 else 8) by
      unfold gapd_tab; norm_num]
    unfold gapWn; split_ifs <;> omega

lemma gapd_row_nat (h : ℕ) (hh : 4 ≤ h) (v a b : ℕ) (hv : v < 2 * h + 3) (ha : a < 2 * h + 3)
    (hb : b < 2 * h + 3)
    (e : gapEffn h ((gapPn h a + v) % (2 * h + 3)) a = gapEffn h ((gapPn h b + v) % (2 * h + 3)) b) :
    a = b := by
  unfold gapEffn at e
  have da := gapd_D_le (gapWn h ((gapPn h a + v) % (2 * h + 3))) (a - (h + 1))
  have db := gapd_D_le (gapWn h ((gapPn h b + v) % (2 * h + 3))) (b - (h + 1))
  split_ifs at e with h1 h2 h2 <;> try omega
  obtain ⟨s, rfl⟩ : ∃ s, a = h + 1 + s := ⟨a - (h + 1), by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, b = h + 1 + t := ⟨b - (h + 1), by omega⟩
  rw [show gapPn h (h + 1 + s) = 2 * h + 2 - s by unfold gapPn; split_ifs <;> omega,
    show gapPn h (h + 1 + t) = 2 * h + 2 - t by unfold gapPn; split_ifs <;> omega,
    show h + 1 + s - (h + 1) = s by omega, show h + 1 + t - (h + 1) = t by omega,
    gapd_word h v s hh hv (by omega), gapd_word h v t hh hv (by omega)] at e
  have := gapd_tab_inj (gapd_code h v) (gapd_code_lt h v) s (by omega) t (by omega) (by omega)
  omega

lemma gapd_row_inj (h : ℕ) (hh : 4 ≤ h) (r : ZMod (2 * h + 3)) :
    Function.Injective (fun i => gapL2 h (gapEffn h) (gapL h (gapPn h) i + r) i) := by
  intro a b hab
  have e := congrArg ZMod.val hab
  simp only at e
  rw [gapEff_val h hh, gapEff_val h hh, ZMod.val_add, ZMod.val_add, gapP_val, gapP_val] at e
  exact ZMod.val_injective _
    (gapd_row_nat h hh r.val a.val b.val (ZMod.val_lt r) (ZMod.val_lt a) (ZMod.val_lt b) e)

lemma gapd_eff_effinv (h x e : ℕ) : gapEffn h x (gapEffinvn h x e) = e := by
  have hw := gapd_Wn_lt h x
  unfold gapEffn gapEffinvn
  by_cases he : h + 1 ≤ e ∧ e ≤ h + 5
  · rw [if_pos he]
    obtain ⟨h1, h2⟩ := gapd_ED _ hw (e - (h + 1)) (by omega)
    rw [if_pos (by omega), show h + 1 + gapE (gapWn h x) (e - (h + 1)) - (h + 1) =
      gapE (gapWn h x) (e - (h + 1)) by omega, h2]
    omega
  · rw [if_neg he, if_neg he]

lemma gapd_effinv_eff (h x e : ℕ) : gapEffinvn h x (gapEffn h x e) = e := by
  have hw := gapd_Wn_lt h x
  unfold gapEffn gapEffinvn
  by_cases he : h + 1 ≤ e ∧ e ≤ h + 5
  · rw [if_pos he]
    obtain ⟨h1, h2⟩ := gapd_DE _ hw (e - (h + 1)) (by omega)
    rw [if_pos (by omega), show h + 1 + gapD (gapWn h x) (e - (h + 1)) - (h + 1) =
      gapD (gapWn h x) (e - (h + 1)) by omega, h2]
    omega
  · rw [if_neg he, if_neg he]

/-- The system of section 3 as a translated system with movable marks. -/
noncomputable def gapData (h : ℕ) (hh : 4 ≤ h) : TransVar (2 * h + 3) (2 * h + 1) where
  P := gapL h (gapPn h)
  pos := gapL h (gapPn h)
  mark := gapMark h
  mpos := gapMpos h
  μ := gapL h (gapMun h)
  eff := gapL2 h (gapEffn h)
  effinv := gapL2 h (gapEffinvn h)
  rowinv := fun r =>
    Function.invFun (fun i => gapL2 h (gapEffn h) (gapL h (gapPn h) i + r) i)
  P_pos b := by
    unfold gapL
    rw [gap_val_cast (gapPn_lt h _ (ZMod.val_lt b)), gapPn_inv h _ (ZMod.val_lt b),
      ZMod.natCast_zmod_val]
  pos_P i := by
    unfold gapL
    rw [gap_val_cast (gapPn_lt h _ (ZMod.val_lt i)), gapPn_inv h _ (ZMod.val_lt i),
      ZMod.natCast_zmod_val]
  mark_mpos c := by
    have := c.isLt
    rw [gapMark_some, gapMpos_val h (by omega)]
    unfold gapBare gapCn gapMposn
    constructor
    · intro hc
      split_ifs at hc <;> rcases hc with hc | hc <;> omega
    · split_ifs <;> first | omega | contradiction
  mpos_mark i c hc := by
    rw [gapMark_some] at hc
    obtain ⟨hb, hcv⟩ := hc
    have hx := ZMod.val_lt i
    unfold gapMpos
    rw [hcv, ← ZMod.natCast_zmod_val i]
    congr 1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
    unfold gapBare at hb; unfold gapMposn gapCn; split_ifs <;> omega
  μ_μ i := by
    have hx := ZMod.val_lt i
    unfold gapL
    rw [gap_val_cast (gapMun_lt h _ hx),
      show gapMun h (gapMun h i.val) = i.val by unfold gapMun; split_ifs <;> omega,
      ZMod.natCast_zmod_val]
  μ_mark i c hc := by
    rw [gapMark_some] at hc
    have hb := hc.1
    unfold gapBare at hb
    unfold gapL
    rw [show gapMun h i.val = i.val by unfold gapMun; split_ifs <;> omega, ZMod.natCast_zmod_val]
  μ_bare i hi := by
    rw [gapMark_none] at hi
    have hx := ZMod.val_lt i
    refine ⟨?_, ?_⟩
    · rw [gapMark_none, gapMu_val]
      unfold gapBare at hi ⊢; unfold gapMun; split_ifs <;> omega
    · have hh1 : 1 ≤ h := by omega
      rw [gap_step h hh1, gap_step h hh1, gapMu_val]
      unfold gapBare at hi
      unfold gapStep gapMun
      split_ifs <;> first | omega | simp
  eff_effinv x e := by
    unfold gapL2
    rw [gap_val_cast (gapEffinvn_lt h hh _ _ (ZMod.val_lt e)), gapd_eff_effinv,
      ZMod.natCast_zmod_val]
  effinv_eff x i := by
    unfold gapL2
    rw [gap_val_cast (gapEffn_lt h hh _ _ (ZMod.val_lt i)), gapd_effinv_eff,
      ZMod.natCast_zmod_val]
  eff_step x i := by
    have hh1 : 1 ≤ h := by omega
    rw [gap_step h hh1, gap_step h hh1, gapEff_val h hh]
    have := gapd_D_le (gapWn h x.val) (i.val - (h + 1))
    unfold gapStep gapEffn
    split_ifs <;> first | rfl | omega
  rowinv_eff r i := Function.leftInverse_invFun (gapd_row_inj h hh r) i
  eff_rowinv r e :=
    Function.invFun_eq ((Finite.injective_iff_surjective.mp (gapd_row_inj h hh r)) e)
  unit c := by
    have hh1 : 1 ≤ h := by omega
    rw [gap_step h hh1]
    unfold gapStep
    split_ifs
    · exact isUnit_one
    · exact gapd_unit h
    · exact isUnit_one.neg
    · exact gapd_unit h

/-- The row system of section 3. -/
noncomputable def gapSys (h : ℕ) (hh : 4 ≤ h) :
    Sys (ZMod (2 * h + 3)) (ZMod (2 * h + 3) ⊕ Fin (2 * h + 1)) :=
  (gapData h hh).sys

end WhiteGenus
