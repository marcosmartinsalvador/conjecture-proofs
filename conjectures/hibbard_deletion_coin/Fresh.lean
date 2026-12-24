import conjectures.hibbard_deletion_coin.Start

/-! A lower bound for the average depth of a fresh random tree. -/

namespace BinaryTree

/-- The oldest key from one key to another one is above it. -/
lemma Heap.of_oldest {β : ℕ → ℕ} {t : BinaryTree ℕ} (hs : Sorted t) (h : Heap β t)
    (hβ : ∀ y ∈ t.keys, ∀ z ∈ t.keys, β y = β z → y = z) {x y : ℕ} (hx : x ∈ t.keys) (hy : y ∈ t.keys)
    (hne : x ≠ y) (hmin : ∀ z ∈ t.keys, min x y ≤ z → z ≤ max x y → β y ≤ β z) : (x, y) ∈ BinaryTree.above t := by
  induction t with
  | nil => simp [keys] at hx
  | node k l r ihl ihr =>
    rw [sorted_node] at hs
    obtain ⟨s1, s2, s3, s4⟩ := hs
    obtain ⟨g1, g2, g3, g4⟩ := h
    have hk : k ∈ (node k l r).keys := by simp [keys]
    have hl : ∀ z ∈ l.keys, z ∈ (node k l r).keys := fun z hz => mem_node.2 (Or.inr (Or.inl hz))
    have hr : ∀ z ∈ r.keys, z ∈ (node k l r).keys := fun z hz => mem_node.2 (Or.inr (Or.inr hz))
    have hkm : min x y ≤ k → k ≤ max x y → y = k := by
      intro h1 h2
      have h3 := hmin k hk h1 h2
      refine hβ y hy k hk (le_antisymm h3 ?_)
      rcases mem_node.1 hy with rfl | h | h
      · exact le_rfl
      · exact g1 y h
      · exact g2 y h
    simp only [BinaryTree.above, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
      List.mem_toFinset, List.mem_append]
    rcases mem_node.1 hx with rfl | hx1 | hx1
    · exact absurd (hkm (min_le_left _ _) (le_max_left _ _)).symm hne
    · rcases mem_node.1 hy with rfl | hy1 | hy1
      · exact Or.inl ⟨Or.inl hx1, rfl⟩
      · exact Or.inr (Or.inl (ihl s1 g3 (fun a ha b hb => hβ a (hl a ha) b (hl b hb)) hx1 hy1
          fun z hz => hmin z (hl z hz)))
      · have a1 := s3 x hx1
        have a2 := s4 y hy1
        exact Or.inl ⟨Or.inl hx1, hkm (by omega) (by omega)⟩
    · rcases mem_node.1 hy with rfl | hy1 | hy1
      · exact Or.inl ⟨Or.inr hx1, rfl⟩
      · have a1 := s4 x hx1
        have a2 := s3 y hy1
        exact Or.inl ⟨Or.inr hx1, hkm (by omega) (by omega)⟩
      · exact Or.inr (Or.inr (ihr s2 g4 (fun a ha b hb => hβ a (hr a ha) b (hr b hb)) hx1 hy1
          fun z hz => hmin z (hr z hz)))

end BinaryTree

namespace Coin

open Finset Function

variable {n T : ℕ}

/-! ### The sum over the pairs -/

/-- How often the key `q` is above the key `p`. -/
noncomputable def pw (p q : ℕ) : ℝ := if p = q then 0 else ((max p q - min p q + 1 : ℕ) : ℝ)⁻¹

lemma pw_comm (p q : ℕ) : pw p q = pw q p := by
  unfold pw; rw [max_comm, min_comm]; simp only [eq_comm]

lemma pw_row (m : ℕ) : Real.log (m + 1) - 1 ≤ ∑ p ∈ range m, pw p m := by
  have h1 : ∑ p ∈ range m, pw p m = ∑ j ∈ range m, ((j + 2 : ℕ) : ℝ)⁻¹ := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    unfold pw
    rw [ite_eq_right (by omega)]
    congr 2
    omega
  have h2 := log_add_one_le_harmonic m
  have h3 : ((harmonic m : ℚ) : ℝ) ≤ ((harmonic (m + 1) : ℚ) : ℝ) := by
    rw [harmonic_succ]; push_cast
    have : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    linarith
  have h4 : ((harmonic (m + 1) : ℚ) : ℝ) = ∑ j ∈ range m, ((j + 2 : ℕ) : ℝ)⁻¹ + 1 := by
    unfold harmonic
    rw [sum_range_succ']
    push_cast
    norm_num
    refine sum_congr rfl fun j _ => ?_
    congr 1; ring
  rw [h1]
  push_cast at h2 h4 ⊢
  linarith

lemma pw_sum (n : ℕ) : 2 * (n * Real.log n) - 4 * n ≤ ∑ p ∈ range n, ∑ q ∈ range n, pw p q := by
  induction n with
  | zero => simp
  | succ m ih =>
    have h1 : ∑ p ∈ range (m + 1), ∑ q ∈ range (m + 1), pw p q =
        ∑ p ∈ range m, ∑ q ∈ range m, pw p q + 2 * ∑ p ∈ range m, pw p m := by
      rw [sum_range_succ, sum_range_succ, sum_congr rfl fun p _ => sum_range_succ _ _, sum_add_distrib]
      have e1 : pw m m = 0 := by simp [pw]
      have e2 : ∑ q ∈ range m, pw m q = ∑ p ∈ range m, pw p m := sum_congr rfl fun q _ => pw_comm _ _
      rw [e1, e2]; ring
    rw [h1]
    have h2 := pw_row m
    have h3 : (m : ℝ) * Real.log (m + 1) ≤ m * Real.log m + 1 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
        have h4 := Real.log_le_sub_one_of_pos (x := (m + 1 : ℝ) / m) (by positivity)
        rw [Real.log_div (by positivity) hm'.ne'] at h4
        have h5 : (m + 1 : ℝ) / m - 1 = 1 / m := by field_simp; ring
        rw [h5] at h4
        have h6 := mul_le_mul_of_nonneg_left h4 hm'.le
        rw [mul_one_div_cancel hm'.ne'] at h6
        linarith
    push_cast
    linarith

/-! ### The tree -/

/-- The sum of the depths of a fresh tree is at least the number of oldest keys. -/
lemma fresh_depth (σ : Equiv.Perm (Fin n)) :
    ((univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2 ∧ ∀ x ∈ Icc (min q.1 q.2) (max q.1 q.2),
      σ.symm q.2 ≤ σ.symm x).card : ℝ) ≤ (insertAll (ext fun k => (σ k : ℕ)) n).depthSum 0 := by
  have h := inv_start (fun k => (σ k : ℕ)) (Fin.val_injective.comp σ.injective)
  obtain ⟨β, hβ, hH⟩ := h.heap
  rw [← BinaryTree.card_above h.sorted, Nat.cast_le]
  refine card_le_card_of_injOn (fun q => ((q.1 : ℕ), (q.2 : ℕ))) ?_ ?_
  · rintro ⟨p, q⟩ hq
    rw [coe_filter] at hq
    obtain ⟨-, h1, h2⟩ := hq
    have hb : ∀ x : Fin n, β (x : ℕ) = σ.symm x := by
      intro x
      have := hβ (σ.symm x)
      simpa using this
    have hm : ∀ x : Fin n, (x : ℕ) ∈ (insertAll (ext fun k => (σ k : ℕ)) n).keys := fun x =>
      (h.mem _).2 ⟨σ.symm x, by simp⟩
    refine hH.of_oldest h.sorted ?_ (hm p) (hm q) (fun h3 => h1 (Fin.ext h3)) ?_
    · intro y hy z hz hyz
      obtain ⟨a, rfl⟩ := (h.mem y).1 hy
      obtain ⟨b, rfl⟩ := (h.mem z).1 hz
      have h4 : β (σ a : ℕ) = β (σ b : ℕ) := hyz
      rw [hβ a, hβ b] at h4
      rw [Fin.ext h4]
    · intro z hz h3 h4
      obtain ⟨a, rfl⟩ := (h.mem z).1 hz
      have h5 := h2 (σ a) (by
        rw [mem_Icc, Fin.le_def, Fin.le_def]
        simp only [Fin.val_min, Fin.val_max]
        exact ⟨h3, h4⟩)
      rw [hb]
      have h6 : β (σ a : ℕ) = _ := hb (σ a)
      rw [h6]
      exact h5
  · rintro ⟨p, q⟩ _ ⟨p', q'⟩ _ h1
    simp only [Prod.mk.injEq] at h1
    rw [Prod.mk.injEq]
    exact ⟨Fin.ext h1.1, Fin.ext h1.2⟩

lemma fresh_sum (n : ℕ) : (n.factorial : ℝ) * (2 * (n * Real.log n) - 4 * n) ≤
    ∑ σ : Equiv.Perm (Fin n), ((insertAll (ext fun k => (σ k : ℕ)) n).depthSum 0 : ℝ) := by
  classical
  refine le_trans ?_ (sum_le_sum fun σ _ => fresh_depth σ)
  have h1 : ∀ σ : Equiv.Perm (Fin n), ((univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2 ∧
      ∀ x ∈ Icc (min q.1 q.2) (max q.1 q.2), σ.symm q.2 ≤ σ.symm x).card : ℝ) =
      ∑ q : Fin n × Fin n, if q.1 ≠ q.2 ∧ ∀ x ∈ Icc (min q.1 q.2) (max q.1 q.2),
        σ.symm q.2 ≤ σ.symm x then (1 : ℝ) else 0 := by
    intro σ; rw [card_filter]; push_cast; rfl
  rw [sum_congr rfl fun σ _ => h1 σ, sum_comm]
  have h2 : ∀ q : Fin n × Fin n, (n.factorial : ℝ) * pw q.1 q.2 = ∑ σ : Equiv.Perm (Fin n),
      if q.1 ≠ q.2 ∧ ∀ x ∈ Icc (min q.1 q.2) (max q.1 q.2), σ.symm q.2 ≤ σ.symm x then (1 : ℝ) else 0 := by
    rintro ⟨p, q⟩
    simp only
    by_cases hpq : p = q
    · subst hpq; simp [pw]
    · have h3 : (∑ σ : Equiv.Perm (Fin n), if p ≠ q ∧ ∀ x ∈ Icc (min p q) (max p q),
          σ.symm q ≤ σ.symm x then (1 : ℝ) else 0) = ∑ τ : Equiv.Perm (Fin n),
          if ∀ x ∈ Icc (min p q) (max p q), τ q ≤ τ x then (1 : ℝ) else 0 := by
        rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
        refine sum_congr rfl fun σ _ => if_congr ?_ rfl rfl
        simp only [ne_eq, hpq, not_false_eq_true, true_and]
        exact Iff.rfl
      have h4 := smallest (Icc (min p q) (max p q)) (a := q) (mem_Icc.2 ⟨min_le_right _ _, le_max_right _ _⟩)
      have h5 : (Icc (min p q) (max p q)).card = max (p : ℕ) q - min (p : ℕ) q + 1 := by
        rw [Fin.card_Icc, Fin.val_min, Fin.val_max]
        omega
      have h6 : (∑ τ : Equiv.Perm (Fin n), if ∀ x ∈ Icc (min p q) (max p q), τ q ≤ τ x then (1 : ℝ) else 0) =
          (univ.filter fun τ : Equiv.Perm (Fin n) => ∀ x ∈ Icc (min p q) (max p q), τ q ≤ τ x).card := by
        rw [card_filter]; push_cast; rfl
      rw [h3, h6, ← h4, h5]
      unfold pw
      rw [ite_eq_right (fun h => hpq (Fin.ext h))]
      have h7 : ((max (p : ℕ) q - min (p : ℕ) q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul]
      field_simp
  rw [← sum_congr rfl fun q _ => h2 q, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ((pw_sum n).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
  rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range (fun p => ∑ q ∈ range n, pw p q)]
  refine sum_congr rfl fun p _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun q => pw p q)]

/-- The average depth of a fresh tree. -/
theorem fresh_ge (join : Bool → BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (side : ℕ → Bool)
    (hn : 0 < n) : 2 * Real.log n - 4 ≤ averageDepth join side n 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := fresh_sum n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : averageDepth join side n 0 = (∑ σ : Equiv.Perm (Fin n),
      ((insertAll (ext fun k => (σ k : ℕ)) n).depthSum 0 : ℝ)) / n / n.factorial := by
    unfold averageDepth
    have e : (Fintype.card (Equiv.Perm (Fin (n + 0))) : ℝ) * Fintype.card (Fin 0 → Fin n) = n.factorial := by
      rw [Fintype.card_perm]; simp
    have e2 : ∀ F : (Fin 0 → Fin n) → ℝ, ∑ d, F d = F default := fun F => Fintype.sum_unique F
    rw [e]
    simp only [e2, sum_div]
    rfl
  rw [h2, le_div_iff₀ hf, le_div_iff₀ hn']
  linarith

theorem fresh_ge_coin (join : Bool → BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ)
    (hn : 0 < n) : 2 * Real.log n - 4 ≤ averageDepthCoin join n 0 := by
  have h : averageDepthCoin join n 0 = averageDepth join (fun _ => false) n 0 := by
    unfold averageDepthCoin
    rw [Fintype.card_unique, Nat.cast_one, div_one]
    have e2 : ∀ F : (Fin 0 → Bool) → ℝ, ∑ d, F d = F fun j => j.elim0 := fun F => by
      rw [Fintype.sum_unique]; congr 1
    rw [e2]
    congr 1
  rw [h]
  exact fresh_ge join _ hn

end Coin
