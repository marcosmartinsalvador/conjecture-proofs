import conjectures.hoffman_one_long.Statement

/-! Small facts that would fail if `HoffmanPacking` were defined wrongly. The first is the reason
for Hoffman's question: a packing gives the inequality between the two means. -/

open MeasureTheory

/-- a packing proves the inequality of the arithmetic and the geometric mean for the sides -/
theorem means_of_packing (n : ℕ) (s : Fin n → ℝ) (hs : ∀ i, 0 ≤ s i) (h : HoffmanPacking n s) :
    (n : ℝ) ^ n * ∏ i, s i ≤ (∑ i, s i) ^ n := by
  obtain ⟨p, σ, h1, h2⟩ := h
  have hS : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => hs i
  have hP : 0 ≤ ∏ i, s i := Finset.prod_nonneg fun i _ => hs i
  set B : Fin (n ^ n) → Set (Fin n → ℝ) := fun m => Set.univ.pi fun k => Set.Ioo (p m k) (p m k + s (σ m k))
  have hB : ∀ m, volume (B m) = ENNReal.ofReal (∏ i, s i) := by
    intro m
    simp only [B, Real.volume_pi_Ioo, add_sub_cancel_left]
    rw [Equiv.prod_comp (σ m) (fun i => ENNReal.ofReal (s i)), ENNReal.ofReal_prod_of_nonneg fun i _ => hs i]
  have hsub : (⋃ m, B m) ⊆ Set.univ.pi fun _ : Fin n => Set.Ioo 0 (∑ i, s i) := by
    intro q hq
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hq
    simp only [B, Set.mem_univ_pi, Set.mem_Ioo] at hm ⊢
    exact fun k => ⟨(h1 m k).1.trans_lt (hm k).1, (hm k).2.trans_le (h1 m k).2⟩
  have hv : volume (⋃ m, B m) = ∑ m, volume (B m) := by
    rw [measure_iUnion (fun m m' hmm => h2 m m' hmm)
      (fun m => MeasurableSet.univ_pi fun k => measurableSet_Ioo), tsum_fintype]
  have hle := measure_mono (μ := volume) hsub
  rw [hv, Finset.sum_congr rfl fun m _ => hB m, Real.volume_pi_Ioo] at hle
  simp only [sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.prod_const] at hle
  rw [← ENNReal.ofReal_pow hS, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  exact_mod_cast hle

/-- the boxes may not overlap: two equal boxes in the same place are not disjoint -/
example : ¬ Disjoint (Set.univ.pi fun _ : Fin 2 => Set.Ioo (0 : ℝ) (0 + 1)) (Set.univ.pi fun _ => Set.Ioo 0 (0 + 1)) := by
  rw [Set.not_disjoint_iff]
  exact ⟨fun _ => 1 / 2, by simp; norm_num, by simp; norm_num⟩
