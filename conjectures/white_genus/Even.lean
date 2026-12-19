import conjectures.white_genus.Trans
import conjectures.white_genus.AddRow

/-!
# The case `m`, `n` odd, `n ≥ 3`, `m ≡ n (mod 4)` (PROOF.md, section 2 with `k` even)

Put `h = (m - 1) / 2` and `k = (m - n) / 2`; here `k` is even and `0 ≤ k ≤ h - 1`.
The translated system on `ZMod m` (`TransData m n`):

* the list `P = (0, 1, …, h, m - 1, m - 2, …, h + 1)`: `P i = i` for `i ≤ h` and
  `P i = m + h - i` for `h + 1 ≤ i ≤ m - 1`; the inverse is given by the same formula;
* step sizes `P (i + 1) - P i`: `+1` at the positions `0, …, h - 1`, `h` at the position `h`
  (from `h` to `m - 1 = 2h`), `-1` at the positions `h + 1, …, m - 2`, and `h` at the position
  `m - 1` (from `h + 1` to `0`; `-(h + 1) = h` modulo `m = 2h + 1`);
* bare positions: `1, …, k` and `h + 1, …, h + k`; all other positions are marked, `n = m - 2k`
  of them: the mark `0` at position `0`, the marks `1, …, h - k` at the positions
  `k + 1, …, h` (mark `c` at position `c + k`), and the marks `h - k + 1, …, n - 1` at the
  positions `h + k + 1, …, m - 1` (mark `c` at position `c + 2k`);
* `μ` swaps `j` and `h + j` for `1 ≤ j ≤ k` (sizes `+1` and `-1`) and fixes the rest;
* the marked steps have sizes `1`, `-1` and `h`, all units (`h * (-2) = 1` modulo `m`);
* `cy = cyinv = τ`, the involution that swaps `j` and `h + j` for the *even* `j` with
  `2 ≤ j ≤ k` and fixes the rest. Check of `μ (τ j) + 1 = τ (j + 1)`:
  - `j = 0`: `0 + 1 = 1 = τ 1`;
  - `1 ≤ j ≤ k`, `j` odd: `μ j + 1 = h + j + 1 = τ (j + 1)` (`j + 1` is even and `≤ k`,
    because `k` is even);
  - `1 ≤ j ≤ k`, `j` even: `μ (h + j) + 1 = j + 1 = τ (j + 1)` (`j + 1` is odd);
  - `k + 1 ≤ j ≤ h`: `j + 1 = τ (j + 1)`;
  - `j = h + i`, `1 ≤ i ≤ k`, `i` odd: `μ (h + i) + 1 = i + 1 = τ (h + i + 1)`;
  - `j = h + i`, `1 ≤ i ≤ k`, `i` even: `μ i + 1 = h + i + 1 = τ (h + i + 1)` (`i + 1` odd);
  - `h + k + 1 ≤ j ≤ m - 1`: `j + 1 = τ (j + 1)` (for `j = m - 1`: `τ 0 = 0`).

`TransData.tight` then gives a rotation system of `K_{m,m,n}` with all faces triangles and
quadrangles; `m + n ≡ 2 (mod 4)`, so it has White's genus (`isMin_of_tight`), and
`isMin_add_rows` gives every `l ≥ m`.
(The data were tested for all odd `m ≤ 39`.)
-/

namespace WhiteGenus

/-! Nat-level data, `M = 2 * h + 1`. -/

private def evPn (h x : ℕ) : ℕ := if x ≤ h then x else 3 * h + 1 - x

private def evMun (h k x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ k then h + x else if h + 1 ≤ x ∧ x ≤ h + k then x - h else x

private def evTaun (h k x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ k ∧ x % 2 = 0 then h + x
  else if h + 1 ≤ x ∧ x ≤ h + k ∧ (x - h) % 2 = 0 then x - h else x

private def evBare (h k x : ℕ) : Prop := (1 ≤ x ∧ x ≤ k) ∨ (h + 1 ≤ x ∧ x ≤ h + k)

private instance (h k x : ℕ) : Decidable (evBare h k x) := by
  unfold evBare; infer_instance

private def evCn (h k x : ℕ) : ℕ := if x = 0 then 0 else if x ≤ h then x - k else x - 2 * k

private def evMposn (h k c : ℕ) : ℕ := if c = 0 then 0 else if c ≤ h - k then c + k else c + 2 * k

/-! Lifting to `ZMod (2 * h + 1)`. -/

private def evL (h : ℕ) (f : ℕ → ℕ) (i : ZMod (2 * h + 1)) : ZMod (2 * h + 1) :=
  ((f i.val : ℕ) : ZMod (2 * h + 1))

private lemma ev_val_cast {h y : ℕ} (hy : y < 2 * h + 1) :
    ((y : ℕ) : ZMod (2 * h + 1)).val = y := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hy]

private lemma ev_succ {h : ℕ} (i : ZMod (2 * h + 1)) :
    i + 1 = ((i.val + 1 : ℕ) : ZMod (2 * h + 1)) := by
  push_cast; rw [ZMod.natCast_zmod_val]

private lemma ev_self (h : ℕ) : ((2 * h + 1 : ℕ) : ZMod (2 * h + 1)) = 0 :=
  ZMod.natCast_self _

private lemma evL_val {h : ℕ} {f : ℕ → ℕ} (hf : ∀ x < 2 * h + 1, f x < 2 * h + 1)
    (i : ZMod (2 * h + 1)) : (evL h f i).val = f i.val :=
  ev_val_cast (hf _ (ZMod.val_lt i))

private lemma evL_invol {h : ℕ} {f : ℕ → ℕ} (hf : ∀ x < 2 * h + 1, f x < 2 * h + 1)
    (hi : ∀ x < 2 * h + 1, f (f x) = x) (i : ZMod (2 * h + 1)) : evL h f (evL h f i) = i := by
  unfold evL
  rw [ev_val_cast (hf _ (ZMod.val_lt i)), hi _ (ZMod.val_lt i), ZMod.natCast_zmod_val]

private lemma evPn_lt (h : ℕ) : ∀ x < 2 * h + 1, evPn h x < 2 * h + 1 := by
  intro x hx; unfold evPn; split_ifs <;> omega

private lemma evPn_inv (h : ℕ) : ∀ x < 2 * h + 1, evPn h (evPn h x) = x := by
  intro x hx; unfold evPn; split_ifs <;> omega

private lemma evMun_lt (h k : ℕ) (hk : k + 1 ≤ h) : ∀ x < 2 * h + 1, evMun h k x < 2 * h + 1 := by
  intro x hx; unfold evMun; split_ifs <;> omega

private lemma evMun_inv (h k : ℕ) (hk : k + 1 ≤ h) : ∀ x < 2 * h + 1, evMun h k (evMun h k x) = x := by
  intro x hx; unfold evMun; split_ifs <;> omega

private lemma evTaun_lt (h k : ℕ) (hk : k + 1 ≤ h) : ∀ x < 2 * h + 1, evTaun h k x < 2 * h + 1 := by
  intro x hx; unfold evTaun; split_ifs <;> omega

private lemma evTaun_inv (h k : ℕ) (hk : k + 1 ≤ h) :
    ∀ x < 2 * h + 1, evTaun h k (evTaun h k x) = x := by
  intro x hx; unfold evTaun; split_ifs <;> omega

private lemma evTaun_succ (h k : ℕ) (hk : k + 1 ≤ h) (hke : k % 2 = 0) :
    ∀ x, x + 1 < 2 * h + 1 → evMun h k (evTaun h k x) + 1 = evTaun h k (x + 1) := by
  intro x hx; unfold evMun evTaun; split_ifs <;> omega


/-- The step size at a position, as a residue. -/
private def evStep (h x : ℕ) : ZMod (2 * h + 1) :=
  if x < h then 1 else if x = h then (h : ZMod (2 * h + 1)) else if x < 2 * h then -1
  else (h : ZMod (2 * h + 1))

private lemma ev_step (h : ℕ) (hh : 1 ≤ h) (i : ZMod (2 * h + 1)) :
    evL h (evPn h) (i + 1) - evL h (evPn h) i = evStep h i.val := by
  have hx := ZMod.val_lt i
  have hs := ev_self h
  push_cast at hs
  unfold evL
  rw [ev_succ i]
  generalize i.val = x at hx ⊢
  rcases Nat.lt_or_ge (x + 1) (2 * h + 1) with h1 | h1
  · rw [ev_val_cast h1]
    unfold evStep
    split_ifs with c1 c2 c3
    · rw [show evPn h (x + 1) = x + 1 by unfold evPn; split_ifs <;> omega,
        show evPn h x = x by unfold evPn; split_ifs <;> omega]
      push_cast; ring
    · rw [c2]
      rw [show evPn h (h + 1) = h + h by unfold evPn; split_ifs <;> omega,
        show evPn h h = h by unfold evPn; split_ifs <;> omega]
      push_cast; ring
    · rw [show evPn h x = evPn h (x + 1) + 1 by unfold evPn; split_ifs <;> omega]
      push_cast; ring
    · omega
  · have hx2 : x = 2 * h := by omega
    subst hx2
    rw [show ((2 * h + 1 : ℕ) : ZMod (2 * h + 1)).val = 0 by rw [ZMod.val_natCast, Nat.mod_self]]
    unfold evStep
    split_ifs <;> try omega
    rw [show evPn h 0 = 0 by unfold evPn; split_ifs <;> omega,
      show evPn h (2 * h) = h + 1 by unfold evPn; split_ifs <;> omega]
    push_cast
    linear_combination (-1 : ZMod (2 * h + 1)) * hs

private lemma ev_unit_h (h : ℕ) : IsUnit ((h : ℕ) : ZMod (2 * h + 1)) := by
  have hs := ev_self h
  push_cast at hs
  refine isUnit_iff_exists_inv.mpr ⟨-2, ?_⟩
  linear_combination (-1 : ZMod (2 * h + 1)) * hs


private lemma evCn_lt (h k : ℕ) (hk : k + 1 ≤ h) (x : ℕ) (hx : x < 2 * h + 1)
    (hb : ¬ evBare h k x) : evCn h k x < 2 * h + 1 - 2 * k := by
  revert hb; unfold evBare evCn; intro hb; split_ifs <;> omega

private def evMark (h k : ℕ) (hk : k + 1 ≤ h) (i : ZMod (2 * h + 1)) :
    Option (Fin (2 * h + 1 - 2 * k)) :=
  if hb : evBare h k i.val then none else some ⟨evCn h k i.val, evCn_lt h k hk _ (ZMod.val_lt i) hb⟩

private lemma evMark_none {h k : ℕ} {hk : k + 1 ≤ h} {i : ZMod (2 * h + 1)} :
    evMark h k hk i = none ↔ evBare h k i.val := by
  unfold evMark; split_ifs <;> simp [*]

private lemma evMark_some {h k : ℕ} {hk : k + 1 ≤ h} {i : ZMod (2 * h + 1)}
    {c : Fin (2 * h + 1 - 2 * k)} :
    evMark h k hk i = some c ↔ ¬ evBare h k i.val ∧ c.val = evCn h k i.val := by
  unfold evMark; split_ifs with hb
  · simp [hb]
  · simp only [hb, not_false_eq_true, true_and, Option.some.injEq]
    constructor
    · intro e; rw [← e]
    · intro e; exact Fin.ext e.symm

private def evMpos (h k : ℕ) (c : Fin (2 * h + 1 - 2 * k)) : ZMod (2 * h + 1) :=
  ((evMposn h k c.val : ℕ) : ZMod (2 * h + 1))

private lemma evMpos_val (h k : ℕ) (hk : k + 1 ≤ h) (c : Fin (2 * h + 1 - 2 * k)) :
    (evMpos h k c).val = evMposn h k c.val := by
  have := c.isLt
  apply ev_val_cast; unfold evMposn; split_ifs <;> omega

/-- The translated system of section 2 with `k` even. -/
private def evData (h k : ℕ) (hk : k + 1 ≤ h) (hke : k % 2 = 0) :
    TransData (2 * h + 1) (2 * h + 1 - 2 * k) where
  P := evL h (evPn h)
  pos := evL h (evPn h)
  mark := evMark h k hk
  mpos := evMpos h k
  μ := evL h (evMun h k)
  cy := evL h (evTaun h k)
  cyinv := evL h (evTaun h k)
  P_pos b := evL_invol (evPn_lt h) (evPn_inv h) b
  pos_P i := evL_invol (evPn_lt h) (evPn_inv h) i
  mark_mpos c := by
    have := c.isLt
    rw [evMark_some, evMpos_val h k hk]
    unfold evBare evCn evMposn
    constructor
    · split_ifs <;> omega
    · split_ifs <;> omega
  mpos_mark i c hc := by
    rw [evMark_some] at hc
    obtain ⟨hb, hcv⟩ := hc
    have hx := ZMod.val_lt i
    unfold evMpos
    rw [hcv, ← ZMod.natCast_zmod_val i]
    congr 1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hx]
    unfold evBare at hb; unfold evMposn evCn; split_ifs <;> omega
  μ_μ i := evL_invol (evMun_lt h k hk) (evMun_inv h k hk) i
  μ_mark i c hc := by
    rw [evMark_some] at hc
    have hb := hc.1
    unfold evBare at hb
    unfold evL
    rw [show evMun h k i.val = i.val by unfold evMun; split_ifs <;> omega, ZMod.natCast_zmod_val]
  μ_bare i hi := by
    rw [evMark_none] at hi
    have hx := ZMod.val_lt i
    refine ⟨?_, ?_⟩
    · rw [evMark_none, evL_val (evMun_lt h k hk)]
      unfold evBare at hi ⊢; unfold evMun; split_ifs <;> omega
    · have hh : 1 ≤ h := by omega
      rw [ev_step h hh, ev_step h hh, evL_val (evMun_lt h k hk)]
      unfold evBare at hi
      unfold evStep evMun
      split_ifs <;> first | omega | simp
  cy_cyinv i := evL_invol (evTaun_lt h k hk) (evTaun_inv h k hk) i
  cy_succ j := by
    have hx := ZMod.val_lt j
    unfold evL
    rw [ev_val_cast (evTaun_lt h k hk _ hx), ev_succ j]
    rw [ev_succ (((evMun h k (evTaun h k j.val)) : ℕ) : ZMod (2 * h + 1)),
      ev_val_cast (evMun_lt h k hk _ (evTaun_lt h k hk _ hx))]
    generalize j.val = x at hx ⊢
    rcases Nat.lt_or_ge (x + 1) (2 * h + 1) with h1 | h1
    · rw [ev_val_cast h1, evTaun_succ h k hk hke x h1]
    · have hx2 : x = 2 * h := by omega
      subst hx2
      rw [show ((2 * h + 1 : ℕ) : ZMod (2 * h + 1)).val = 0 by
          rw [ZMod.val_natCast, Nat.mod_self],
        show evMun h k (evTaun h k (2 * h)) + 1 = 2 * h + 1 by
          unfold evMun evTaun; split_ifs <;> omega,
        show evTaun h k 0 = 0 by unfold evTaun; split_ifs <;> omega, ev_self]
      simp
  unit c := by
    have hh : 1 ≤ h := by omega
    rw [ev_step h hh]
    unfold evStep
    split_ifs
    · exact isUnit_one
    · exact ev_unit_h h
    · exact isUnit_one.neg
    · exact ev_unit_h h


/-- Section 2, `k` even: a rotation system of `K_{m,m,n}` with `m (m + n) / 2 + m n` faces. -/
theorem sec2_even (m n : ℕ) (hn : 3 ≤ n) (hnm : n ≤ m) (hm2 : m % 2 = 1) (hn2 : n % 2 = 1)
    (hk : (m - n) % 4 = 0) :
    ∃ R : Rot m m n, 2 * R.faces = m * (m + n) + 2 * (m * n) := by
  obtain ⟨h, rfl⟩ : ∃ h, m = 2 * h + 1 := ⟨m / 2, by omega⟩
  obtain ⟨k, hkn⟩ : ∃ k, n = 2 * h + 1 - 2 * k := ⟨(2 * h + 1 - n) / 2, by omega⟩
  have hk1 : k + 1 ≤ h := by omega
  have hke : k % 2 = 0 := by omega
  subst hkn
  exact TransData.tight (by omega) (evData h k hk1 hke)

/-- White's value is reached for `l ≥ m ≥ n ≥ 3`, `m` and `n` odd, `m ≡ n (mod 4)`. -/
theorem isMin_even_k (l m n : ℕ) (hn : 3 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) (hm2 : m % 2 = 1)
    (hn2 : n % 2 = 1) (hk : (m - n) % 4 = 0) :
    ∃ R : Rot l m n, IsMin R := by
  obtain ⟨R, hR⟩ := sec2_even m n hn hnm hm2 hn2 hk
  have hs : (m + n) % 4 = 2 := by omega
  have h4 : ((m - 2) * (m + n - 2)) % 4 = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, m + n - 2 = 4 * a := ⟨(m + n - 2) / 4, by omega⟩
    rw [ha, Nat.mul_left_comm, Nat.mul_mod_right]
  have hmin : IsMin R := isMin_of_tight (by omega) hnm le_rfl R h4 hR
  obtain ⟨j, rfl⟩ : ∃ j, l = m + j := ⟨l - m, by omega⟩
  exact isMin_add_rows (by omega) hnm le_rfl hs R hmin j

end WhiteGenus
