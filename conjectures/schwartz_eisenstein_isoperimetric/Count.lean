import Mathlib

/-!
# The counting of PROOF.md "Proof of Theorem 2", abstractly

A finite set `K` (the folds) and `3n` sets `R X r` (`X : Fin 3`, `r < n`; the rings). If each
`K ∩ R X r` has an even number `≥ 2` of elements ("clean" if exactly `2`), every element of
`K` lies in at most two rings, the sets `R X 0` are `2`-element subsets of `K` whose elements
lie in only one ring, and (pair rule) for `X ≠ Y`, `1 ≤ r ≤ n - 1` the rings `R X r` and
`R Y (n - r)` are not both clean, then `2 |K| ≥ 9n + 3`, and `≥ 9n + 4` for even `n`.

Proof: `2|K| ≥ Σ_{x ∈ K} m(x) + 6 = Σ_{X,r} |K ∩ R X r| + 6 ≥ 12 n - 2 #clean + 6`, and
`#clean ≤ 3 + 3 ⌊(n - 1)/2⌋ + [n even]` (for `1 ≤ r < n - r` the six rings
`{0,1,2} × {r, n - r}` form a 6-cycle of the pair rule, so at most 3 are clean; for
`r = n - r` at most one of the three is clean). No geometry.
-/

namespace Schwartz

/-- Six rings `{0,1,2} × {r, n - r}`: at most three clean. -/
theorem count_six (a b : Fin 3 → Prop) [DecidablePred a] [DecidablePred b]
    (h : ∀ X Y : Fin 3, X ≠ Y → ¬ (a X ∧ b Y)) :
    (∑ X : Fin 3, if a X then 1 else 0) + (∑ X : Fin 3, if b X then 1 else 0) ≤ 3 := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h10 := h 1 0 (by decide)
  have h12 := h 1 2 (by decide)
  have h20 := h 2 0 (by decide)
  have h21 := h 2 1 (by decide)
  simp only [Fin.sum_univ_three]
  split_ifs <;> first | omega | tauto

/-- Three rings `{0,1,2} × {n/2}`: at most one clean. -/
theorem count_three (a : Fin 3 → Prop) [DecidablePred a]
    (h : ∀ X Y : Fin 3, X ≠ Y → ¬ (a X ∧ a Y)) :
    (∑ X : Fin 3, if a X then 1 else 0) ≤ 1 := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h12 := h 1 2 (by decide)
  simp only [Fin.sum_univ_three]
  split_ifs <;> first | omega | tauto

theorem count_le_three (a : Fin 3 → Prop) [DecidablePred a] :
    (∑ X : Fin 3, if a X then 1 else 0) ≤ 3 := by
  simp only [Fin.sum_univ_three]
  split_ifs <;> omega

/-- The bound on the number of clean rings, abstractly (`W r` = number of clean rings at
level `r`). -/
theorem count_clean (n : ℕ) (hn : 1 ≤ n) (W : ℕ → ℕ) (h0 : W 0 ≤ 3)
    (hpairW : ∀ r, 1 ≤ r → r < n → W r + W (n - r) ≤ 3)
    (hmid : ∀ r, 1 ≤ r → 2 * r = n → W r ≤ 1) :
    2 * ∑ r ∈ Finset.range n, W r ≤ 3 * n + 3 ∧
      (Even n → 2 * ∑ r ∈ Finset.range n, W r ≤ 3 * n + 2) := by
  have hsplit : ∑ r ∈ Finset.range n, W r = W 0 + ∑ r ∈ Finset.Ico 1 n, W r := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have hrefl : ∑ r ∈ Finset.Ico 1 n, W (n - r) = ∑ r ∈ Finset.Ico 1 n, W r := by
    apply Finset.sum_nbij' (fun r => n - r) (fun r => n - r)
    · intro a ha
      simp only [Finset.mem_Ico] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha ⊢
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      omega
    · intro a ha
      simp only [Finset.mem_Ico] at ha
      omega
    · intro a _
      rfl
  have hle : ∑ r ∈ Finset.Ico 1 n, (W r + W (n - r) + if 2 * r = n then 1 else 0) ≤
      ∑ r ∈ Finset.Ico 1 n, 3 := by
    apply Finset.sum_le_sum
    intro r hr
    simp only [Finset.mem_Ico] at hr
    split_ifs with h
    · have h1 := hmid r hr.1 h
      have h2 : n - r = r := by omega
      rw [h2]
      omega
    · have := hpairW r hr.1 hr.2
      omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hrefl, Finset.sum_const,
    Nat.card_Ico, smul_eq_mul] at hle
  refine ⟨?_, ?_⟩
  · rw [hsplit]
    have : 3 ≤ 3 * n := by omega
    have h3 : (n - 1) * 3 = 3 * n - 3 := by omega
    omega
  · intro he
    obtain ⟨k, hk⟩ := he
    have hmem : k ∈ Finset.Ico 1 n := by
      simp only [Finset.mem_Ico]
      omega
    have h1 : (if 2 * k = n then 1 else 0) ≤
        ∑ r ∈ Finset.Ico 1 n, if 2 * r = n then 1 else 0 :=
      Finset.single_le_sum (f := fun r => if 2 * r = n then 1 else 0)
        (fun _ _ => Nat.zero_le _) hmem
    have h2 : (if 2 * k = n then 1 else 0) = 1 := by
      simp [show 2 * k = n by omega]
    rw [h2] at h1
    rw [hsplit]
    have h3 : (n - 1) * 3 = 3 * n - 3 := by omega
    omega

/-- Double counting of the incidences (fold, ring). -/
theorem count_double {α : Type*} [DecidableEq α] (n : ℕ) (K : Finset α)
    (R : Fin 3 → ℕ → Finset α) :
    ∑ r ∈ Finset.range n, ∑ X : Fin 3, (K ∩ R X r).card =
      ∑ x ∈ K, ((Finset.univ ×ˢ Finset.range n).filter
        (fun Xr : Fin 3 × ℕ => x ∈ R Xr.1 Xr.2)).card := by
  have h1 : ∀ X r, (K ∩ R X r).card = ∑ x ∈ K, if x ∈ R X r then 1 else 0 := by
    intro X r
    rw [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
  simp_rw [h1, Finset.card_filter]
  rw [Finset.sum_comm (s := Finset.range n), ← Finset.sum_product']
  rw [Finset.sum_comm]

/-- The cone points: `Σ_{x ∈ K} m(x) + 6 ≤ 2 |K|`. -/
theorem count_cone {α : Type*} [DecidableEq α] (n : ℕ) (hn : 1 ≤ n) (K : Finset α)
    (R : Fin 3 → ℕ → Finset α)
    (hmult : ∀ x ∈ K,
      ((Finset.univ ×ˢ Finset.range n).filter (fun Xr : Fin 3 × ℕ => x ∈ R Xr.1 Xr.2)).card ≤ 2)
    (hcone : ∀ X, R X 0 ⊆ K ∧ (R X 0).card = 2)
    (hconeM : ∀ X, ∀ x ∈ R X 0,
      ((Finset.univ ×ˢ Finset.range n).filter (fun Xr : Fin 3 × ℕ => x ∈ R Xr.1 Xr.2)).card ≤ 1) :
    (∑ x ∈ K, ((Finset.univ ×ˢ Finset.range n).filter
        (fun Xr : Fin 3 × ℕ => x ∈ R Xr.1 Xr.2)).card) + 6 ≤ 2 * K.card := by
  set m : α → ℕ := fun x => ((Finset.univ ×ˢ Finset.range n).filter
        (fun Xr : Fin 3 × ℕ => x ∈ R Xr.1 Xr.2)).card with hm
  have hdisj : ∀ X Y : Fin 3, X ≠ Y → Disjoint (R X 0) (R Y 0) := by
    intro X Y hXY
    rw [Finset.disjoint_left]
    intro x hX hY
    have h := hconeM X x hX
    have hsub : ({(X, 0), (Y, 0)} : Finset (Fin 3 × ℕ)) ⊆
        (Finset.univ ×ˢ Finset.range n).filter (fun Xr : Fin 3 × ℕ => x ∈ R Xr.1 Xr.2) := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp [hX]; omega
      · simp [hY]; omega
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair (by simp [hXY])] at h2
    omega
  set C := R 0 0 ∪ R 1 0 ∪ R 2 0 with hC
  have hCcard : C.card = 6 := by
    rw [hC, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (hdisj 0 1 (by decide)),
      (hcone 0).2, (hcone 1).2, (hcone 2).2]
    rw [Finset.disjoint_union_left]
    exact ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩
  have hCK : C ⊆ K := by
    rw [hC]
    exact Finset.union_subset (Finset.union_subset (hcone 0).1 (hcone 1).1) (hcone 2).1
  have hCm : ∀ x ∈ C, m x ≤ 1 := by
    intro x hx
    rw [hC, Finset.mem_union, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact hconeM 0 x hx
    · exact hconeM 1 x hx
    · exact hconeM 2 x hx
  change ∑ x ∈ K, m x + 6 ≤ 2 * K.card
  rw [← Finset.sum_sdiff hCK]
  have hA : ∑ x ∈ K \ C, m x ≤ ∑ x ∈ K \ C, 2 :=
    Finset.sum_le_sum (fun x hx => hmult x (Finset.mem_sdiff.1 hx).1)
  have hB : ∑ x ∈ C, m x ≤ ∑ x ∈ C, 1 := Finset.sum_le_sum hCm
  rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hCK] at hA
  rw [Finset.sum_const, smul_eq_mul, hCcard] at hB
  have hK : 6 ≤ K.card := hCcard ▸ Finset.card_le_card hCK
  omega

theorem count_main {α : Type*} [DecidableEq α] (n : ℕ) (hn : 1 ≤ n) (K : Finset α)
    (R : Fin 3 → ℕ → Finset α)
    (heven : ∀ X r, r < n → Even (K ∩ R X r).card)
    (hpos : ∀ X r, r < n → 2 ≤ (K ∩ R X r).card)
    (hmult : ∀ x ∈ K,
      ((Finset.univ ×ˢ Finset.range n).filter (fun Xr : Fin 3 × ℕ => x ∈ R Xr.1 Xr.2)).card ≤ 2)
    (hcone : ∀ X, R X 0 ⊆ K ∧ (R X 0).card = 2)
    (hconeM : ∀ X, ∀ x ∈ R X 0,
      ((Finset.univ ×ˢ Finset.range n).filter (fun Xr : Fin 3 × ℕ => x ∈ R Xr.1 Xr.2)).card ≤ 1)
    (hpair : ∀ X Y : Fin 3, X ≠ Y → ∀ r, 1 ≤ r → r < n →
      ¬ ((K ∩ R X r).card = 2 ∧ (K ∩ R Y (n - r)).card = 2)) :
    9 * n + 3 ≤ 2 * K.card ∧ (Even n → 9 * n + 4 ≤ 2 * K.card) := by
  have hD := count_double n K R
  have hB := count_cone n hn K R hmult hcone hconeM
  set W : ℕ → ℕ := fun r => ∑ X : Fin 3, if (K ∩ R X r).card = 2 then 1 else 0 with hW
  have hC := count_clean n hn W (count_le_three _)
    (fun r h1 hr => count_six _ _ (fun X Y hXY => hpair X Y hXY r h1 hr))
    (fun r h1 h2 => count_three _ (fun X Y hXY => by
      have h := hpair X Y hXY r h1 (by omega)
      rwa [show n - r = r by omega] at h))
  have hL : ∑ r ∈ Finset.range n, ∑ X : Fin 3, 4 ≤
      ∑ r ∈ Finset.range n, ∑ X : Fin 3,
        ((K ∩ R X r).card + 2 * if (K ∩ R X r).card = 2 then 1 else 0) := by
    apply Finset.sum_le_sum
    intro r hr
    apply Finset.sum_le_sum
    intro X _
    rw [Finset.mem_range] at hr
    obtain ⟨k, hk⟩ := heven X r hr
    have := hpos X r hr
    split_ifs <;> omega
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hL
  rw [← hW] at hL
  rw [hD] at hL
  have hWeq : (Finset.range n).sum W = ∑ r ∈ Finset.range n, W r := rfl
  rw [hWeq] at hL
  refine ⟨by omega, fun he => ?_⟩
  have := hC.2 he
  omega

end Schwartz
