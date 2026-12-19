import conjectures.tripartite_odd.Mixed
import conjectures.tripartite_odd.Arith

/-!
# Row totals and part-pair totals of the product vector and of the packet vectors
(PROOF.md, section 6)
-/

open Finset

namespace TripartiteOdd

private lemma tot_tp_eq (a : Ty) (i : Fin 3) : tp a = i ↔ a.val / 4 = i.val := by
  simp [tp, Fin.ext_iff]

/-- The row of `Dw` at a label of part `i` towards another part `j`. -/
private lemma tot_Dw_row (k r s t : ℕ) (i j : Fin 3) (hij : i ≠ j) (x : Lab (k + 1))
    (hx : lp x = i) : rowS j (Dw k r s t) x = (wgt k r s t x : ℤ) * (![r, s, t] j : ℕ) := by
  have e : ∀ y : Lab (k + 1), (if lp y = j then Dw k r s t x y else 0) =
      (wgt k r s t x : ℤ) * (((if lp y = j then wgt k r s t y else 0 : ℕ)) : ℤ) := by
    intro y
    by_cases hy : lp y = j
    · have : lp x ≠ lp y := by rw [hx, hy]; exact hij
      rw [Dw, ite_eq_right_of_eq_false _ _ (eq_false this)]; simp [hy]
    · simp [hy]
  unfold rowS
  rw [Finset.sum_congr rfl (fun y _ => e y), ← Finset.mul_sum, ← Nat.cast_sum, wgt_sum]

private lemma tot_Dw_tot (k r s t : ℕ) (i j : Fin 3) (hij : i ≠ j) :
    totS i j (Dw k r s t) = ((![r, s, t] i : ℕ) : ℤ) * (![r, s, t] j : ℕ) := by
  have e : ∀ x : Lab (k + 1), (∑ y, if lp x = i ∧ lp y = j then Dw k r s t x y else 0) =
      (((if lp x = i then wgt k r s t x else 0 : ℕ)) : ℤ) * (![r, s, t] j : ℕ) := by
    intro x
    by_cases hx : lp x = i
    · simp only [hx, true_and, ite_true]
      exact tot_Dw_row k r s t i j hij x hx
    · simp [hx]
  unfold totS
  rw [Finset.sum_congr rfl (fun x _ => e x), ← Finset.sum_mul, ← Nat.cast_sum, wgt_sum]

/-- The number of labels of a part. -/
private lemma tot_count (k : ℕ) (j : Fin 3) :
    (∑ y : Lab (k + 1), if lp y = j then (1 : ℤ) else 0) = (gK k : ℤ) := by
  rw [Fintype.sum_prod_type]
  have e : ∀ a : Ty, (∑ z : ZMod (k + 1), if lp (a, z) = j then (1 : ℤ) else 0) =
      if tp a = j then ((k + 1 : ℕ) : ℤ) else 0 := by
    intro a
    by_cases h : tp a = j
    · simp [lp, h, ZMod.card]
    · simp [lp, h]
  rw [Finset.sum_congr rfl (fun a _ => e a)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  unfold gK
  fin_cases j <;> simp [tp, Fin.ext_iff] <;> ring

private lemma tot_Uv_row (k : ℕ) (c : Fin 3 → ℕ) (i j p : Fin 3) (hij : i ≠ j)
    (hp : ∀ a b : Ty, tp a = i → tp b = j → pairIdx a b = p) (x : Lab (k + 1))
    (hx : lp x = i) : rowS j (Uv c) x = (gK k : ℤ) * c p := by
  have e : ∀ y : Lab (k + 1), (if lp y = j then Uv c x y else 0) =
      (c p : ℤ) * (if lp y = j then (1 : ℤ) else 0) := by
    intro y
    by_cases hy : lp y = j
    · have : lp x ≠ lp y := by rw [hx, hy]; exact hij
      rw [Uv, ite_eq_right_of_eq_false _ _ (eq_false this), hp x.1 y.1 hx hy]; simp [hy]
    · simp [hy]
  unfold rowS
  rw [Finset.sum_congr rfl (fun y _ => e y), ← Finset.mul_sum, tot_count]
  ring

private lemma tot_Uv_tot (k : ℕ) (c : Fin 3 → ℕ) (i j p : Fin 3) (hij : i ≠ j)
    (hp : ∀ a b : Ty, tp a = i → tp b = j → pairIdx a b = p) :
    totS i j (Uv c : Lab (k + 1) → Lab (k + 1) → ℤ) = (gK k : ℤ) ^ 2 * c p := by
  have e : ∀ x : Lab (k + 1), (∑ y, if lp x = i ∧ lp y = j then Uv c x y else 0) =
      ((gK k : ℤ) * c p) * (if lp x = i then (1 : ℤ) else 0) := by
    intro x
    by_cases hx : lp x = i
    · simp only [hx, true_and, ite_true, mul_one]
      exact tot_Uv_row k c i j p hij hp x hx
    · simp [hx]
  unfold totS
  rw [Finset.sum_congr rfl (fun x _ => e x), ← Finset.mul_sum, tot_count]
  ring

private lemma tot_p01 : ∀ a b : Ty, tp a = 0 → tp b = 1 → pairIdx a b = 2 := by
  intro a b ha hb
  rw [tot_tp_eq] at ha hb
  simp only [pairIdx, Fin.ext_iff] at *
  simp at ha hb ⊢; omega

private lemma tot_p02 : ∀ a b : Ty, tp a = 0 → tp b = 2 → pairIdx a b = 1 := by
  intro a b ha hb
  rw [tot_tp_eq] at ha hb
  simp only [pairIdx, Fin.ext_iff] at *
  simp at ha hb ⊢; omega

private lemma tot_p12 : ∀ a b : Ty, tp a = 1 → tp b = 2 → pairIdx a b = 0 := by
  intro a b ha hb
  rw [tot_tp_eq] at ha hb
  simp only [pairIdx, Fin.ext_iff] at *
  simp at ha hb ⊢; omega

/-- At a label of part 0, the row of `Dw` towards part 1 adds up to its weight times `s`. -/
theorem Dw_row1 (k r s t : ℕ) (x : Lab (k + 1)) (hx : lp x = 0) :
    rowS 1 (Dw k r s t) x = (wgt k r s t x : ℤ) * s := by
  exact tot_Dw_row k r s t 0 1 (by decide) x hx

theorem Dw_row2 (k r s t : ℕ) (x : Lab (k + 1)) (hx : lp x = 0) :
    rowS 2 (Dw k r s t) x = (wgt k r s t x : ℤ) * t := by
  exact tot_Dw_row k r s t 0 2 (by decide) x hx

theorem Dw_tot01 (k r s t : ℕ) : totS 0 1 (Dw k r s t) = (r : ℤ) * s := by
  exact tot_Dw_tot k r s t 0 1 (by decide)

theorem Dw_tot02 (k r s t : ℕ) : totS 0 2 (Dw k r s t) = (r : ℤ) * t := by
  exact tot_Dw_tot k r s t 0 2 (by decide)

theorem Dw_tot12 (k r s t : ℕ) : totS 1 2 (Dw k r s t) = (s : ℤ) * t := by
  exact tot_Dw_tot k r s t 1 2 (by decide)

theorem Dw_symm (k r s t : ℕ) (x y : Lab (k + 1)) : Dw k r s t x y = Dw k r s t y x := by
  unfold Dw
  by_cases h : lp x = lp y
  · simp [h]
  · have h' : lp y ≠ lp x := fun e => h e.symm
    simp only [h, h', ite_false]
    rw [Nat.mul_comm]

theorem Uv_symm {m : ℕ} (c : Fin 3 → ℕ) (x y : Lab m) : Uv c x y = Uv c y x := by
  unfold Uv
  by_cases h : lp x = lp y
  · simp [h]
  · have h' : lp y ≠ lp x := fun e => h e.symm
    have hp : pairIdx x.1 y.1 = pairIdx y.1 x.1 := by
      simp only [pairIdx, Fin.ext_iff]; omega
    simp only [h, h', ite_false, hp]

theorem Uv_row1 (k : ℕ) (c : Fin 3 → ℕ) (x : Lab (k + 1)) (hx : lp x = 0) :
    rowS 1 (Uv c) x = (gK k : ℤ) * c 2 := by
  exact tot_Uv_row k c 0 1 2 (by decide) tot_p01 x hx

theorem Uv_row2 (k : ℕ) (c : Fin 3 → ℕ) (x : Lab (k + 1)) (hx : lp x = 0) :
    rowS 2 (Uv c) x = (gK k : ℤ) * c 1 := by
  exact tot_Uv_row k c 0 2 1 (by decide) tot_p02 x hx

theorem Uv_tot01 (k : ℕ) (c : Fin 3 → ℕ) :
    totS 0 1 (Uv c : Lab (k + 1) → Lab (k + 1) → ℤ) = (gK k : ℤ) ^ 2 * c 2 := by
  exact tot_Uv_tot k c 0 1 2 (by decide) tot_p01

theorem Uv_tot02 (k : ℕ) (c : Fin 3 → ℕ) :
    totS 0 2 (Uv c : Lab (k + 1) → Lab (k + 1) → ℤ) = (gK k : ℤ) ^ 2 * c 1 := by
  exact tot_Uv_tot k c 0 2 1 (by decide) tot_p02

theorem Uv_tot12 (k : ℕ) (c : Fin 3 → ℕ) :
    totS 1 2 (Uv c : Lab (k + 1) → Lab (k + 1) → ℤ) = (gK k : ℤ) ^ 2 * c 0 := by
  exact tot_Uv_tot k c 1 2 0 (by decide) tot_p12

/-- The entries of `Dw` on a pair of parts are close to a constant. -/
theorem Dw_near (k r s t : ℕ) (hk : 1 ≤ k) (x y : Lab (k + 1)) (hxy : lp x ≠ lp y) :
    (Dw k r s t x y -
      ((![r, s, t] (lp x) / gK k * (![r, s, t] (lp y) / gK k) : ℕ) : ℤ)).natAbs ≤
      2 * (![r, s, t] (lp x) / gK k) + 2 * (![r, s, t] (lp y) / gK k) + 4 := by
  have hne : lp x = lp y ↔ False := ⟨hxy, False.elim⟩
  simp only [Dw, hne, ite_false]
  have hx1 := wgt_lo k r s t x
  have hx2 := wgt_hi k r s t hk x
  have hy1 := wgt_lo k r s t y
  have hy2 := wgt_hi k r s t hk y
  have hg : gK k = 4 * (k + 1) := rfl
  rw [hg]
  generalize ![r, s, t] (lp x) / (4 * (k + 1)) = a at *
  generalize ![r, s, t] (lp y) / (4 * (k + 1)) = b at *
  generalize wgt k r s t x = u at *
  generalize wgt k r s t y = v at *
  have h1 : a * b ≤ u * v := Nat.mul_le_mul hx1 hy1
  have h2 : u * v ≤ a * b + 2 * a + 2 * b + 4 := by
    calc u * v ≤ (a + 2) * (b + 2) := Nat.mul_le_mul hx2 hy2
      _ = a * b + 2 * a + 2 * b + 4 := by ring
  rw [← Nat.cast_sub h1, Int.natAbs_natCast]
  omega

end TripartiteOdd
