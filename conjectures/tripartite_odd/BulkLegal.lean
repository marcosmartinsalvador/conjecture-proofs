import conjectures.tripartite_odd.Bulk

/-!
# The correction vector is legal (PROOF.md, section 6, second half)
-/

open Finset

namespace TripartiteOdd

variable {k r s t : ℕ} {wY : Lab (k + 1) → ℕ → Lab (k + 1)} {wZ : ℕ → Lab (k + 1)}
  {v₀ : Lab (k + 1)}

private lemma bl_row (i : Fin 3) (x : Lab (k + 1)) :
    rowS i (Ebulk k r s t wY wZ v₀) x =
      rowS i (Dw k r s t) x - (bK k r s t : ℤ) * rowS i (Uv (cB k)) x -
        (cK k r s t : ℤ) * rowS i (Uv (cC k)) x - rowS i (Mmix k r s t wY wZ v₀) x -
        (JK k r s t : ℤ) * rowS i (Uv (cA k)) x := by
  simp only [rowS, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun y _ => ?_)
  unfold Ebulk
  split_ifs <;> ring

private lemma bl_tot (i j : Fin 3) :
    totS i j (Ebulk k r s t wY wZ v₀) =
      totS i j (Dw k r s t) - (bK k r s t : ℤ) * totS i j (Uv (cB k) : Lab (k + 1) → Lab (k + 1) → ℤ) -
        (cK k r s t : ℤ) * totS i j (Uv (cC k) : Lab (k + 1) → Lab (k + 1) → ℤ) - totS i j (Mmix k r s t wY wZ v₀) -
        (JK k r s t : ℤ) * totS i j (Uv (cA k) : Lab (k + 1) → Lab (k + 1) → ℤ) := by
  simp only [totS, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  unfold Ebulk
  split_ifs <;> ring

/-- The total of the correction vector between parts 0 and 1: fewer than `HK k`. -/
theorem bulk_tot (h : Hyp k r s t) (hv₀ : lp v₀ = 0)
    (hY : ∀ v, lp v = 0 → Mixed k v 2 1 3 (wY v)) (hZ : Mixed k v₀ (-2) 3 1 wZ) :
    totS 0 1 (Ebulk k r s t wY wZ v₀) = (N2K k r s t : ℤ) - (JK k r s t : ℤ) * (HK k : ℤ) := by
  rw [bl_tot, Dw_tot01, Uv_tot01, Uv_tot01, Uv_tot01, mmix_tot01 h hv₀ hY hZ]
  have hk := h.hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hz := arith_z h
  have hzc := arith_zc (n + 1) r s t
  have hdP := arith_dP h
  have hN2 := arith_N2 h
  have hPH : PK (n + 1) = n * HK (n + 1) := by unfold PK; simp
  have hHg : HK (n + 1) = gK (n + 1) ^ 2 * 4 := by unfold HK gK; ring
  have e2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  have hN2' : N2K (n + 1) r s t + (bK (n + 1) r s t + cK (n + 1) r s t) * HK (n + 1) +
      TK (n + 1) r s t = NK (n + 1) r s t := by unfold N2K; omega
  have hT : TK (n + 1) r s t = 2 * z0K (n + 1) r s t + (r * dlt s t - dK (n + 1) r s t * PK (n + 1)) := rfl
  simp only [cA, cB, cC, e2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  generalize r * dlt s t - dK (n + 1) r s t * PK (n + 1) = X at *
  rw [hPH] at hzc
  zify at *
  rw [hHg] at hzc hN2'
  rw [hHg]
  linear_combination -hz - hN2' - 2 * hzc + hT

theorem bulk_legal (h : Hyp k r s t) (hv₀ : lp v₀ = 0)
    (hY : ∀ v, lp v = 0 → Mixed k v 2 1 3 (wY v)) (hZ : Mixed k v₀ (-2) 3 1 wZ) :
    Legal k (Ebulk k r s t wY wZ v₀) where
  sym x y := by
    unfold Ebulk
    rw [Dw_symm, Uv_symm (cB k), Uv_symm (cC k), Uv_symm (cA k), mmix_symm]
  supp x y hxy := by
    unfold Ebulk
    simp [Dw, Uv, hxy, mmix_supp hv₀ hY hZ x y hxy]
  bal x := by
    have e : ∑ y, sgnZ (lsig sig1) x y * Ebulk k r s t wY wZ v₀ x y =
        ∑ y, sgnZ (lsig sig1) x y * Dw k r s t x y -
          (bK k r s t : ℤ) * ∑ y, sgnZ (lsig sig1) x y * Uv (cB k) x y -
          (cK k r s t : ℤ) * ∑ y, sgnZ (lsig sig1) x y * Uv (cC k) x y -
          ∑ y, sgnZ (lsig sig1) x y * Mmix k r s t wY wZ v₀ x y -
          (JK k r s t : ℤ) * ∑ y, sgnZ (lsig sig1) x y * Uv (cA k) x y := by
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl (fun y _ => ?_)
      unfold Ebulk
      ring
    rw [e, Dw_bal k r s t h.h1 h.h2, Uv_bal, Uv_bal, Uv_bal, mmix_bal hv₀ hY hZ]
    ring
  arow x hx := by
    show rowS 1 (Ebulk k r s t wY wZ v₀) x = rowS 2 (Ebulk k r s t wY wZ v₀) x
    rw [bl_row, bl_row, Dw_row1 k r s t x hx, Dw_row2 k r s t x hx, Uv_row1 k _ x hx,
      Uv_row1 k _ x hx, Uv_row1 k _ x hx, Uv_row2 k _ x hx, Uv_row2 k _ x hx, Uv_row2 k _ x hx]
    have hm := mmix_row (r := r) (s := s) (t := t) hv₀ hY hZ x hx
    have hk := h.hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hDv := arith_Dv h x hx
    have hd := arith_dlt h
    have hPg := arith_Pg' (n + 1)
    have hDv' : DvK (n + 1) r s t x + dK (n + 1) r s t * (PK (n + 1) / gK (n + 1)) =
        wgt (n + 1) r s t x * dlt s t := by unfold DvK; omega
    rw [hPg] at hDv'
    have e2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have hbc : bK (n + 1) r s t = cK (n + 1) r s t + dK (n + 1) r s t := rfl
    simp only [cA, cB, cC, e2, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_one]
    zify at hDv' hd hbc
    push_cast at hDv' hd hbc ⊢
    linear_combination hm + (wgt (n + 1) r s t x : ℤ) * hd + 8 * (gK (n + 1) : ℤ) * n * hbc + 2 * hDv'
  glob := by
    show totS 1 2 (Ebulk k r s t wY wZ v₀) = (2 * (k : ℤ) - 1) * totS 0 1 (Ebulk k r s t wY wZ v₀)
    rw [bulk_tot h hv₀ hY hZ, bl_tot, Dw_tot12, Uv_tot12, Uv_tot12, Uv_tot12,
      mmix_tot12 h hv₀ hY hZ]
    have hk := h.hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hz := arith_z h
    have hzc := arith_zc (n + 1) r s t
    have hdP := arith_dP h
    have hN2 := arith_N2 h
    have hN := arith_N h
    have hd := arith_dlt h
    have hPH : PK (n + 1) = n * HK (n + 1) := by unfold PK; simp
    have hHg : HK (n + 1) = gK (n + 1) ^ 2 * 4 := by unfold HK gK; ring
    have e2 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    have hbc : bK (n + 1) r s t = cK (n + 1) r s t + dK (n + 1) r s t := rfl
    have hN2' : N2K (n + 1) r s t + (bK (n + 1) r s t + cK (n + 1) r s t) * HK (n + 1) +
        TK (n + 1) r s t = NK (n + 1) r s t := by unfold N2K; omega
    have hT : TK (n + 1) r s t =
        2 * z0K (n + 1) r s t + (r * dlt s t - dK (n + 1) r s t * PK (n + 1)) := rfl
    have hX : (r * dlt s t - dK (n + 1) r s t * PK (n + 1)) + dK (n + 1) r s t * PK (n + 1) =
        r * dlt s t := by omega
    simp only [cA, cB, cC, e2, Matrix.cons_val_zero]
    generalize r * dlt s t - dK (n + 1) r s t * PK (n + 1) = X at *
    rw [hPH] at hzc hX
    zify at *
    rw [hHg] at hzc hN2' hX
    rw [hHg]
    linear_combination (-2 * (n : ℤ) - 1) * hN2' - hN + (r : ℤ) * hd + 2 * hz + 4 * hzc +
      2 * hT + 8 * (n : ℤ) * (gK (n + 1) : ℤ) ^ 2 * hbc + 2 * hX

end TripartiteOdd
