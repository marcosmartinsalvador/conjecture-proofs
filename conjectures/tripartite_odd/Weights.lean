import conjectures.tripartite_odd.Seeds

/-!
# The weights of the labels (PROOF.md, section 6, first half)

A part of size `u = 4a + e` gives its four types the weights `a + ⌈e/2⌉`, `a + ⌊e/2⌋`, `a`,
`a`; each type shares its weight as evenly as possible among its `k + 1` clones. The vector
`Dw` of products of weights is balanced when the three sizes have the same parity.
-/

open Finset

namespace TripartiteOdd

/-- The weight of the type with index `τ` (taken modulo 4) in a part of size `u`. -/
def tw (u τ : ℕ) : ℕ :=
  u / 4 + (if τ % 4 = 0 then (u % 4 + 1) / 2 else if τ % 4 = 1 then (u % 4) / 2 else 0)

/-- The weight of a label, for the part sizes `r`, `s`, `t`. -/
def wgt (k r s t : ℕ) (x : Lab (k + 1)) : ℕ :=
  tw (![r, s, t] (lp x)) x.1.val / (k + 1) +
    (if x.2.val < tw (![r, s, t] (lp x)) x.1.val % (k + 1) then 1 else 0)

private lemma wg_core (x : Ty) (T : Ty → ℤ) (d : ℤ)
    (h0 : T 0 - T 1 = d) (h1 : T 4 - T 5 = d) (h2 : T 8 - T 9 = d)
    (e0 : T 2 = T 3) (e1 : T 6 = T 7) (e2 : T 10 = T 11) :
    ∑ a : Ty, (if tp x = tp a then 0 else sgnZ sig1 x a * T a) = 0 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases x <;> simp (config := {decide := true}) [tp, sgnZ, sig1, sgOf, sgn1L] <;> linarith

private lemma wg_clone (k W : ℕ) :
    ∑ c : ZMod (k + 1), (W / (k + 1) + (if c.val < W % (k + 1) then 1 else 0)) = W := by
  have hlt : W % (k + 1) ≤ k + 1 := (Nat.mod_lt _ (Nat.succ_pos k)).le
  show ∑ c : Fin (k + 1), (W / (k + 1) + (if c.val < W % (k + 1) then 1 else 0)) = W
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => if i < W % (k + 1) then 1 else 0)]
  rw [Finset.sum_boole]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have : (Finset.range (k + 1)).filter (fun i => i < W % (k + 1)) = Finset.range (W % (k + 1)) := by
    ext i; simp; omega
  rw [this, Finset.card_range]
  simp only [Nat.cast_id]
  exact Nat.div_add_mod W (k + 1)

private lemma wg_wclone (k r s t : ℕ) (a : Ty) :
    ∑ c : ZMod (k + 1), wgt k r s t (a, c) = tw (![r, s, t] (tp a)) a.val := by
  simp only [wgt, lp]; exact wg_clone k _

private lemma wg_tsum (u : Fin 3 → ℕ) (i : Fin 3) :
    ∑ a : Ty, (if tp a = i then tw (u (tp a)) a.val else 0) = u i := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases i <;> simp [tp, tw] <;> omega

/-- The weights of the labels of part `i` add up to the size of that part. -/
theorem wgt_sum (k r s t : ℕ) (i : Fin 3) :
    ∑ x : Lab (k + 1), (if lp x = i then wgt k r s t x else 0) = ![r, s, t] i := by
  rw [Fintype.sum_prod_type]
  rw [← wg_tsum ![r, s, t] i]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases h : tp a = i
  · simp only [lp, h, ite_true]
    rw [← h]; exact wg_wclone k r s t a
  · simp [lp, h]

theorem wgt_lo (k r s t : ℕ) (x : Lab (k + 1)) :
    ![r, s, t] (lp x) / (4 * (k + 1)) ≤ wgt k r s t x := by
  unfold wgt
  rw [← Nat.div_div_eq_div_mul]
  have : ![r, s, t] (lp x) / 4 ≤ tw (![r, s, t] (lp x)) x.1.val := by unfold tw; omega
  have := Nat.div_le_div_right (c := k + 1) this
  omega

theorem wgt_hi (k r s t : ℕ) (hk : 1 ≤ k) (x : Lab (k + 1)) :
    wgt k r s t x ≤ ![r, s, t] (lp x) / (4 * (k + 1)) + 2 := by
  unfold wgt
  rw [← Nat.div_div_eq_div_mul]
  set u := ![r, s, t] (lp x)
  have h1 : tw u x.1.val ≤ u / 4 + (k + 1) := by
    unfold tw; split_ifs <;> omega
  have h2 := Nat.div_le_div_right (c := k + 1) h1
  rw [Nat.add_div_right _ (show 0 < k + 1 by omega)] at h2
  split_ifs <;> omega

/-- The vector of products of weights between different parts. -/
def Dw (k r s t : ℕ) : Lab (k + 1) → Lab (k + 1) → ℤ :=
  fun x y => if lp x = lp y then 0 else ((wgt k r s t x * wgt k r s t y : ℕ) : ℤ)

/-- `Dw` is balanced at every label. -/
theorem Dw_bal (k r s t : ℕ) (h1 : r % 2 = s % 2) (h2 : s % 2 = t % 2) (x : Lab (k + 1)) :
    ∑ y, sgnZ (lsig sig1) x y * Dw k r s t x y = 0 := by
  rw [Fintype.sum_prod_type]
  have key : ∀ a : Ty, ∑ c : ZMod (k + 1), sgnZ (lsig sig1) x (a, c) * Dw k r s t x (a, c) =
      (wgt k r s t x : ℤ) * (if tp x.1 = tp a then 0 else
        sgnZ sig1 x.1 a * ((tw (![r, s, t] (tp a)) a.val : ℕ) : ℤ)) := by
    intro a
    by_cases h : tp x.1 = tp a
    · simp [Dw, lp, h]
    · simp only [Dw, lp, h, ite_false]
      rw [← wg_wclone k r s t a]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      have e : sgnZ (lsig sig1) x (a, c) = sgnZ sig1 x.1 a := rfl
      rw [e]; ring
  simp only [key]
  rw [← Finset.mul_sum, wg_core x.1 _ ((r % 2 : ℕ) : ℤ)]
  · simp
  all_goals simp [tp, tw]
  all_goals omega

/-- A vector that is constant on each pair of parts is balanced at every label. -/
theorem Uv_bal (k : ℕ) (c : Fin 3 → ℕ) (x : Lab (k + 1)) :
    ∑ y, sgnZ (lsig sig1) x y * Uv c x y = 0 := by
  rw [Fintype.sum_prod_type]
  have key : ∀ a : Ty, ∑ z : ZMod (k + 1), sgnZ (lsig sig1) x (a, z) * Uv c x (a, z) =
      (if tp x.1 = tp a then 0 else sgnZ sig1 x.1 a * (((k + 1 : ℕ) : ℤ) * (c (pairIdx x.1 a) : ℤ))) := by
    intro a
    by_cases h : tp x.1 = tp a
    · simp [Uv, lp, h]
    · have e : ∀ z : ZMod (k + 1), sgnZ (lsig sig1) x (a, z) = sgnZ sig1 x.1 a := fun _ => rfl
      simp only [Uv, lp, h, ite_false, e]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card]
      push_cast; ring
  simp only [key]
  exact wg_core x.1 _ 0 (by simp [pairIdx]) (by simp [pairIdx]) (by simp [pairIdx])
    (by simp [pairIdx]) (by simp [pairIdx]) (by simp [pairIdx])

end TripartiteOdd
