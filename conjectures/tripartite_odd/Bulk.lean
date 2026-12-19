import conjectures.tripartite_odd.Totals

/-!
# The mixed words and the correction vector (PROOF.md, sections 6 and 7)

`Mmix` is the vector of all mixed words: `DvK v` copies of a Y word marked at each label `v`
of part 0, and `z0K` pairs of a Y word and a Z word marked at one label `v₀`. `Ebulk` is what
is left of the product vector `Dw` after the pure B and C packets, the mixed words and `JK`
pure A packets.
-/

open Finset

namespace TripartiteOdd

/-- The vector of the mixed words. -/
def Mmix (k r s t : ℕ) (wY : Lab (k + 1) → ℕ → Lab (k + 1)) (wZ : ℕ → Lab (k + 1))
    (v₀ : Lab (k + 1)) : Lab (k + 1) → Lab (k + 1) → ℤ :=
  fun x y =>
    (∑ v : Lab (k + 1),
        if lp v = 0 then (DvK k r s t v : ℤ) * cntZ (2 * k + 1) (wY v) x y else 0) +
      (z0K k r s t : ℤ) * (cntZ (2 * k + 1) (wY v₀) x y + cntZ (2 * k + 1) wZ x y)

/-- The correction vector. -/
def Ebulk (k r s t : ℕ) (wY : Lab (k + 1) → ℕ → Lab (k + 1)) (wZ : ℕ → Lab (k + 1))
    (v₀ : Lab (k + 1)) : Lab (k + 1) → Lab (k + 1) → ℤ :=
  fun x y =>
    Dw k r s t x y - (bK k r s t : ℤ) * Uv (cB k) x y - (cK k r s t : ℤ) * Uv (cC k) x y -
      Mmix k r s t wY wZ v₀ x y - (JK k r s t : ℤ) * Uv (cA k) x y

section mm
variable {m : ℕ} [NeZero m]

private lemma mm_rowS_add (i : Fin 3) (E F : Lab m → Lab m → ℤ) (x : Lab m) :
    rowS i (fun a b => E a b + F a b) x = rowS i E x + rowS i F x := by
  unfold rowS; rw [← sum_add_distrib]; exact sum_congr rfl (fun y _ => by split_ifs <;> simp)

private lemma mm_rowS_smul (i : Fin 3) (c : ℤ) (E : Lab m → Lab m → ℤ) (x : Lab m) :
    rowS i (fun a b => c * E a b) x = c * rowS i E x := by
  unfold rowS; rw [Finset.mul_sum]; exact sum_congr rfl (fun y _ => by split_ifs <;> simp)

private lemma mm_rowS_sum {ι : Type} (s : Finset ι) (i : Fin 3) (f : ι → Lab m → Lab m → ℤ)
    (x : Lab m) : rowS i (fun a b => ∑ v ∈ s, f v a b) x = ∑ v ∈ s, rowS i (f v) x := by
  unfold rowS; rw [sum_comm]; exact sum_congr rfl (fun y _ => by split_ifs <;> simp)

private lemma mm_rowS_ite (P : Prop) [Decidable P] (i : Fin 3) (E : Lab m → Lab m → ℤ)
    (x : Lab m) : rowS i (fun a b => if P then E a b else 0) x = if P then rowS i E x else 0 := by
  unfold rowS; split_ifs <;> simp

private lemma mm_totS_add (i j : Fin 3) (E F : Lab m → Lab m → ℤ) :
    totS i j (fun a b => E a b + F a b) = totS i j E + totS i j F := by
  unfold totS; rw [← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  rw [← sum_add_distrib]; exact sum_congr rfl (fun y _ => by split_ifs <;> simp)

private lemma mm_totS_smul (i j : Fin 3) (c : ℤ) (E : Lab m → Lab m → ℤ) :
    totS i j (fun a b => c * E a b) = c * totS i j E := by
  unfold totS; rw [Finset.mul_sum]
  refine sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]; exact sum_congr rfl (fun y _ => by split_ifs <;> simp)

private lemma mm_totS_sum {ι : Type} (s : Finset ι) (i j : Fin 3) (f : ι → Lab m → Lab m → ℤ) :
    totS i j (fun a b => ∑ v ∈ s, f v a b) = ∑ v ∈ s, totS i j (f v) := by
  unfold totS
  have e : ∀ x y, (if lp x = i ∧ lp y = j then ∑ v ∈ s, f v x y else 0) =
      ∑ v ∈ s, (if lp x = i ∧ lp y = j then f v x y else 0) := by
    intro x y; split_ifs <;> simp
  simp only [e]
  exact (sum_congr rfl (fun x _ => sum_comm)).trans sum_comm

private lemma mm_totS_ite (P : Prop) [Decidable P] (i j : Fin 3) (E : Lab m → Lab m → ℤ) :
    totS i j (fun a b => if P then E a b else 0) = if P then totS i j E else 0 := by
  unfold totS; split_ifs <;> simp

end mm

section mixedmm

variable {k r s t : ℕ} {wY : Lab (k + 1) → ℕ → Lab (k + 1)} {wZ : ℕ → Lab (k + 1)}
  {v₀ : Lab (k + 1)}

private lemma mm_row_mmix (i : Fin 3) (x : Lab (k + 1)) :
    rowS i (Mmix k r s t wY wZ v₀) x =
      (∑ v : Lab (k + 1), if lp v = 0 then
          (DvK k r s t v : ℤ) * rowS i (cntZ (2 * k + 1) (wY v)) x else 0) +
        (z0K k r s t : ℤ) * (rowS i (cntZ (2 * k + 1) (wY v₀)) x +
          rowS i (cntZ (2 * k + 1) wZ) x) := by
  unfold Mmix
  rw [mm_rowS_add, mm_rowS_sum, mm_rowS_smul, mm_rowS_add]
  simp only [mm_rowS_ite, mm_rowS_smul]

private lemma mm_tot_mmix (i j : Fin 3) :
    totS i j (Mmix k r s t wY wZ v₀) =
      (∑ v : Lab (k + 1), if lp v = 0 then
          (DvK k r s t v : ℤ) * totS i j (cntZ (2 * k + 1) (wY v)) else 0) +
        (z0K k r s t : ℤ) * (totS i j (cntZ (2 * k + 1) (wY v₀)) +
          totS i j (cntZ (2 * k + 1) wZ)) := by
  unfold Mmix
  rw [mm_totS_add, mm_totS_sum, mm_totS_smul, mm_totS_add]
  simp only [mm_totS_ite, mm_totS_smul]

end mixedmm

private lemma mm_cnt (k : ℕ) :
    ∑ v : Lab (k + 1), (if lp v = 0 then 1 else 0 : ℕ) = gK k := by
  rw [Fintype.sum_prod_type]
  simp only [lp]
  simp [Fin.sum_univ_succ, tp, gK]
  ring

/-- The Y words marked at the labels of part 0, without the `z0K` pairs. -/
theorem sum_DvK {k r s t : ℕ} (h : Hyp k r s t) :
    ∑ v : Lab (k + 1), (if lp v = 0 then DvK k r s t v else 0) =
      r * dlt s t - dK k r s t * PK k := by
  have hcnt : ∑ v : Lab (k + 1), (if lp v = 0 then 1 else 0 : ℕ) = gK k := mm_cnt k
  have hw := wgt_sum k r s t 0
  simp only [Matrix.cons_val_zero] at hw
  have key : (∑ v : Lab (k + 1), if lp v = 0 then DvK k r s t v else 0) +
      dK k r s t * (PK k / gK k) * gK k = r * dlt s t := by
    calc (∑ v : Lab (k + 1), if lp v = 0 then DvK k r s t v else 0) +
          dK k r s t * (PK k / gK k) * gK k =
        ∑ v : Lab (k + 1), ((if lp v = 0 then DvK k r s t v else 0) +
          (if lp v = 0 then 1 else 0) * (dK k r s t * (PK k / gK k))) := by
          rw [sum_add_distrib, ← Finset.sum_mul, hcnt]; ring
      _ = ∑ v : Lab (k + 1), (if lp v = 0 then wgt k r s t v else 0) * dlt s t := by
          refine sum_congr rfl (fun v _ => ?_)
          by_cases hv : lp v = 0
          · simp only [hv, ite_true, one_mul]
            unfold DvK
            exact Nat.sub_add_cancel (arith_Dv h v hv)
          · simp [hv]
      _ = r * dlt s t := by rw [← Finset.sum_mul, hw]
  have hP : dK k r s t * (PK k / gK k) * gK k = dK k r s t * PK k := by
    rw [arith_Pg', arith_Pg k]; ring
  omega

section mixed

variable {k r s t : ℕ} {wY : Lab (k + 1) → ℕ → Lab (k + 1)} {wZ : ℕ → Lab (k + 1)}
  {v₀ : Lab (k + 1)}

theorem mmix_symm (x y : Lab (k + 1)) :
    Mmix k r s t wY wZ v₀ x y = Mmix k r s t wY wZ v₀ y x := by
  simp only [Mmix, cntZ_symm _ _ x y]

theorem mmix_supp (hv₀ : lp v₀ = 0) (hY : ∀ v, lp v = 0 → Mixed k v 2 1 3 (wY v))
    (hZ : Mixed k v₀ (-2) 3 1 wZ) (x y : Lab (k + 1)) (hxy : lp x = lp y) :
    Mmix k r s t wY wZ v₀ x y = 0 := by
  simp only [Mmix]
  rw [Finset.sum_eq_zero, cntZ_supp hZ.turn x y hxy, cntZ_supp (hY v₀ hv₀).turn x y hxy]
  · simp
  intro v _
  split_ifs with hv
  · rw [cntZ_supp (hY v hv).turn x y hxy]; simp
  · rfl

theorem mmix_bal (hv₀ : lp v₀ = 0) (hY : ∀ v, lp v = 0 → Mixed k v 2 1 3 (wY v))
    (hZ : Mixed k v₀ (-2) 3 1 wZ) (x : Lab (k + 1)) :
    ∑ y, sgnZ (lsig sig1) x y * Mmix k r s t wY wZ v₀ x y = 0 := by
  have hb : ∀ w : ℕ → Lab (k + 1), Per (2 * k + 1) w → Turning lp (lsig sig1) w →
      ∑ y, sgnZ (lsig sig1) x y * cntZ (2 * k + 1) w x y = 0 :=
    fun w hp ht => cntZ_bal hp ht x
  have e : ∀ y, sgnZ (lsig sig1) x y * Mmix k r s t wY wZ v₀ x y =
      (∑ v : Lab (k + 1), if lp v = 0 then
        (DvK k r s t v : ℤ) * (sgnZ (lsig sig1) x y * cntZ (2 * k + 1) (wY v) x y) else 0) +
      (z0K k r s t : ℤ) * (sgnZ (lsig sig1) x y * cntZ (2 * k + 1) (wY v₀) x y +
        sgnZ (lsig sig1) x y * cntZ (2 * k + 1) wZ x y) := by
    intro y
    simp only [Mmix, mul_add, Finset.mul_sum]
    congr 1
    · refine sum_congr rfl (fun v _ => ?_)
      split_ifs <;> ring
    · ring
  rw [sum_congr rfl (fun y _ => e y), sum_add_distrib, sum_comm, ← Finset.mul_sum,
    sum_add_distrib, hb _ (hY v₀ hv₀).per (hY v₀ hv₀).turn, hb _ hZ.per hZ.turn]
  rw [Finset.sum_eq_zero]
  · simp
  intro v _
  by_cases hv : lp v = 0
  · simp only [hv, ite_true]
    rw [← Finset.mul_sum, hb _ (hY v hv).per (hY v hv).turn, mul_zero]
  · simp [hv]

/-- At a label of part 0 the totals of the mixed words towards parts 2 and 1 differ by twice
the number of Y words marked there. -/
theorem mmix_row (hv₀ : lp v₀ = 0) (hY : ∀ v, lp v = 0 → Mixed k v 2 1 3 (wY v))
    (hZ : Mixed k v₀ (-2) 3 1 wZ) (x : Lab (k + 1)) (hx : lp x = 0) :
    rowS 2 (Mmix k r s t wY wZ v₀) x - rowS 1 (Mmix k r s t wY wZ v₀) x =
      2 * (DvK k r s t x : ℤ) := by
  rw [mm_row_mmix, mm_row_mmix]
  have hS : (∑ v : Lab (k + 1), if lp v = 0 then
        (DvK k r s t v : ℤ) * rowS 2 (cntZ (2 * k + 1) (wY v)) x else 0) -
      (∑ v : Lab (k + 1), if lp v = 0 then
        (DvK k r s t v : ℤ) * rowS 1 (cntZ (2 * k + 1) (wY v)) x else 0) =
      ∑ v : Lab (k + 1), if lp v = 0 then (DvK k r s t v : ℤ) * (if x = v then 2 else 0) else 0 := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun v _ => ?_)
    by_cases hv : lp v = 0
    · simp only [hv, ite_true]
      rw [← (hY v hv).row x hx]; ring
    · simp [hv]
  have h2 : (∑ v : Lab (k + 1), if lp v = 0 then (DvK k r s t v : ℤ) * (if x = v then 2 else 0)
      else 0) = 2 * (DvK k r s t x : ℤ) := by
    rw [Finset.sum_eq_single x]
    · simp only [hx, ite_true]; ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hYZ : (rowS 2 (cntZ (2 * k + 1) (wY v₀)) x - rowS 1 (cntZ (2 * k + 1) (wY v₀)) x) +
      (rowS 2 (cntZ (2 * k + 1) wZ) x - rowS 1 (cntZ (2 * k + 1) wZ) x) = 0 := by
    rw [(hY v₀ hv₀).row x hx, hZ.row x hx]
    split_ifs <;> norm_num
  linear_combination hS + h2 + (z0K k r s t : ℤ) * hYZ

theorem mmix_tot01 (h : Hyp k r s t) (hv₀ : lp v₀ = 0)
    (hY : ∀ v, lp v = 0 → Mixed k v 2 1 3 (wY v)) (hZ : Mixed k v₀ (-2) 3 1 wZ) :
    totS 0 1 (Mmix k r s t wY wZ v₀) =
      ((r * dlt s t - dK k r s t * PK k : ℕ) : ℤ) + 4 * (z0K k r s t : ℤ) := by
  have hs : (∑ v : Lab (k + 1), if lp v = 0 then
      (DvK k r s t v : ℤ) * totS 0 1 (cntZ (2 * k + 1) (wY v)) else 0) =
      ((∑ v : Lab (k + 1), if lp v = 0 then DvK k r s t v else 0 : ℕ) : ℤ) := by
    push_cast
    refine sum_congr rfl (fun v _ => ?_)
    by_cases hv : lp v = 0
    · simp only [hv, ite_true, (hY v hv).tab]; ring
    · simp [hv]
  rw [mm_tot_mmix, hs, sum_DvK h, (hY v₀ hv₀).tab, hZ.tab]
  ring

theorem mmix_tot02 (h : Hyp k r s t) (hv₀ : lp v₀ = 0)
    (hY : ∀ v, lp v = 0 → Mixed k v 2 1 3 (wY v)) (hZ : Mixed k v₀ (-2) 3 1 wZ) :
    totS 0 2 (Mmix k r s t wY wZ v₀) =
      3 * ((r * dlt s t - dK k r s t * PK k : ℕ) : ℤ) + 4 * (z0K k r s t : ℤ) := by
  have hs : (∑ v : Lab (k + 1), if lp v = 0 then
      (DvK k r s t v : ℤ) * totS 0 2 (cntZ (2 * k + 1) (wY v)) else 0) =
      3 * ((∑ v : Lab (k + 1), if lp v = 0 then DvK k r s t v else 0 : ℕ) : ℤ) := by
    push_cast
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun v _ => ?_)
    by_cases hv : lp v = 0
    · simp only [hv, ite_true, (hY v hv).tac]; ring
    · simp [hv]
  rw [mm_tot_mmix, hs, sum_DvK h, (hY v₀ hv₀).tac, hZ.tac]
  ring

theorem mmix_tot12 (h : Hyp k r s t) (hv₀ : lp v₀ = 0)
    (hY : ∀ v, lp v = 0 → Mixed k v 2 1 3 (wY v)) (hZ : Mixed k v₀ (-2) 3 1 wZ) :
    totS 1 2 (Mmix k r s t wY wZ v₀) = (2 * (k : ℤ) - 3) * (TK k r s t : ℤ) := by
  have hs : (∑ v : Lab (k + 1), if lp v = 0 then
      (DvK k r s t v : ℤ) * totS 1 2 (cntZ (2 * k + 1) (wY v)) else 0) =
      (2 * (k : ℤ) - 3) * ((∑ v : Lab (k + 1), if lp v = 0 then DvK k r s t v else 0 : ℕ) : ℤ) := by
    push_cast
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun v _ => ?_)
    by_cases hv : lp v = 0
    · simp only [hv, ite_true, (hY v hv).tbc]; ring
    · simp [hv]
  rw [mm_tot_mmix, hs, sum_DvK h, (hY v₀ hv₀).tbc, hZ.tbc]
  simp only [TK, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Every mixed word has `2k + 1` sides, counted twice in the norm. -/
theorem mmix_nrm (h : Hyp k r s t) :
    nrm (Mmix k r s t wY wZ v₀) ≤ 2 * (2 * k + 1) * TK k r s t := by
  have h1 := nrm_add_le
    (fun x y => ∑ v : Lab (k + 1),
      if lp v = 0 then (DvK k r s t v : ℤ) * cntZ (2 * k + 1) (wY v) x y else 0)
    (fun x y => (z0K k r s t : ℤ) * (cntZ (2 * k + 1) (wY v₀) x y + cntZ (2 * k + 1) wZ x y))
  have h2 : nrm (fun x y => ∑ v : Lab (k + 1),
      if lp v = 0 then (DvK k r s t v : ℤ) * cntZ (2 * k + 1) (wY v) x y else 0) ≤
      ∑ v : Lab (k + 1), (if lp v = 0 then DvK k r s t v else 0) * (2 * (2 * k + 1)) := by
    refine (nrm_sum_le univ (fun v x y =>
      if lp v = 0 then (DvK k r s t v : ℤ) * cntZ (2 * k + 1) (wY v) x y else 0)).trans ?_
    refine sum_le_sum (fun v _ => ?_)
    by_cases hv : lp v = 0
    · simp only [hv, ite_true]
      rw [nrm_smul, Int.natAbs_natCast]
      exact Nat.mul_le_mul_left _ (nrm_cntZ_le _ _)
    · simp [hv, nrm]
  have h3 : nrm (fun x y => (z0K k r s t : ℤ) *
      (cntZ (2 * k + 1) (wY v₀) x y + cntZ (2 * k + 1) wZ x y)) ≤
      z0K k r s t * (2 * (2 * k + 1) + 2 * (2 * k + 1)) := by
    rw [nrm_smul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _
      ((nrm_add_le _ _).trans (Nat.add_le_add (nrm_cntZ_le _ _) (nrm_cntZ_le _ _)))
  have h4 : ∑ v : Lab (k + 1), (if lp v = 0 then DvK k r s t v else 0) * (2 * (2 * k + 1)) =
      (r * dlt s t - dK k r s t * PK k) * (2 * (2 * k + 1)) := by
    rw [← Finset.sum_mul, sum_DvK h]
  calc nrm (Mmix k r s t wY wZ v₀) ≤ _ := h1.trans (Nat.add_le_add h2 h3)
    _ = 2 * (2 * k + 1) * TK k r s t := by
      rw [h4]; unfold TK
      generalize r * dlt s t - dK k r s t * PK k = S
      ring

end mixed

end TripartiteOdd
