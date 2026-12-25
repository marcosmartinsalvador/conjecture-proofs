import conjectures.ethernet_backoff_stability.Pick

/-! The potential, and how the sending part of a step changes it. -/

namespace EthernetBackoff

variable {n : ℕ}

/-- sum of a station function over all stations -/
noncomputable def tot (g : ℕ × ℕ → ℝ) (x : State n) : ℝ := ∑ i, g (x i)

noncomputable def gA (s : ℕ × ℕ) : ℝ := if s.1 = 0 then 0 else 1
noncomputable def gB (s : ℕ × ℕ) : ℝ := if s.1 = 0 then 0 else 2 ^ s.2
noncomputable def gQ (s : ℕ × ℕ) : ℝ := ((s.1 - 1 : ℕ) : ℝ)
noncomputable def gU (k : ℕ) (s : ℕ × ℕ) : ℝ := if s.1 = 0 then 0 else ((min s.2 k : ℕ) : ℝ)

/-- the part of the potential without the powers of two -/
noncomputable def rest (k : ℕ) (x : State n) : ℝ :=
  (2 * n * (k + 1) + 1) * tot gQ x + (2 * k + 1) * (tot gA x ^ 2 + tot gA x)
    - 2 * tot gA x * tot (gU k) x

/-- the potential -/
noncomputable def W (k : ℕ) (x : State n) : ℝ := tot gB x + rest k x

theorem gA_nonneg (s) : 0 ≤ gA s := by unfold gA; split_ifs <;> norm_num
theorem gA_le (s) : gA s ≤ 1 := by unfold gA; split_ifs <;> norm_num
theorem gU_nonneg (k s) : 0 ≤ gU k s := by unfold gU; split_ifs <;> positivity
theorem gU_le (k s) : gU k s ≤ k * gA s := by
  unfold gU gA; split_ifs
  · simp
  · rw [mul_one]; exact_mod_cast min_le_right _ _

theorem totA_nonneg (x : State n) : 0 ≤ tot gA x := Finset.sum_nonneg fun _ _ => gA_nonneg _
theorem totA_le (x : State n) : tot gA x ≤ n := by
  calc tot gA x ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ => gA_le _
    _ = n := by simp
theorem totU_nonneg (k) (x : State n) : 0 ≤ tot (gU k) x :=
  Finset.sum_nonneg fun _ _ => gU_nonneg _ _
theorem totU_le (k) (x : State n) : tot (gU k) x ≤ k * tot gA x := by
  unfold tot; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => gU_le _ _

theorem totA_eq_card (x : State n) :
    tot gA x = ((Finset.univ.filter fun i => (x i).1 ≠ 0).card : ℝ) := by
  unfold tot gA
  rw [Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun i _ => by by_cases h : (x i).1 = 0 <;> simp [h]

theorem W_nonneg (k) (x : State n) : 0 ≤ W k x := by
  have h1 : 0 ≤ tot gB x := Finset.sum_nonneg fun _ _ => by unfold gB; split_ifs <;> positivity
  have h2 : 0 ≤ tot gQ x := Finset.sum_nonneg fun _ _ => by unfold gQ; positivity
  have h3 := totA_nonneg x
  have h4 := totU_le k x
  have h5 : 0 ≤ (2 * (n : ℝ) * (k + 1) + 1) * tot gQ x := by positivity
  unfold W rest
  nlinarith [mul_le_mul_of_nonneg_left h4 h3, sq_nonneg (tot gA x),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) h3]

/-- how a sum over stations changes when the stations in `S` send -/
theorem tot_resolve (g : ℕ × ℕ → ℝ) (y : State n) (S : Finset (Fin n)) :
    tot g (resolve y S) = tot g y + ∑ i ∈ S, (g (resolve y S i) - g (y i)) := by
  unfold tot
  have : ∑ i ∈ S, (g (resolve y S i) - g (y i)) = ∑ i, (g (resolve y S i) - g (y i)) := by
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    simp [resolve, hi]
  rw [this, Finset.sum_sub_distrib]; ring

/-- the number of senders whose counter is at least `k` -/
noncomputable def high (k : ℕ) (y : State n) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, if k ≤ (y i).2 then 1 else 0

/-- 1 if one station sends alone and keeps a message -/
noncomputable def kept (y : State n) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, if S = {i} ∧ 2 ≤ (y i).1 then 1 else 0

/-- the outcome by outcome bound for the rest of the potential -/
theorem rest_resolve (k : ℕ) (y : State n) (S : Finset (Fin n)) (hS : ∀ i ∈ S, (y i).1 ≠ 0) :
    rest k (resolve y S) - rest k y + 2 * tot gA y * S.card + kept y S
      ≤ 2 * tot gA y * high k y S := by
  have hA0 := totA_nonneg y
  have hAn := totA_le y
  have hU0 := totU_nonneg k y
  have hUk := totU_le k y
  by_cases h1 : ∃ j, S = {j}
  · obtain ⟨j, rfl⟩ := h1
    have hj : (y j).1 ≠ 0 := hS j (by simp)
    have hh : 0 ≤ high k y {j} := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hh' : 0 ≤ 2 * tot gA y * high k y {j} := by positivity
    have eA := tot_resolve gA y {j}
    have eQ := tot_resolve gQ y {j}
    have eU := tot_resolve (gU k) y {j}
    simp only [Finset.sum_singleton, resolve, Finset.mem_singleton, ite_true] at eA eQ eU
    have uj0 := gU_nonneg k (y j)
    have ujk : gU k (y j) ≤ k := by simpa [gA, hj] using gU_le k (y j)
    -- the other stations
    have hrest : tot (gU k) y - gU k (y j) ≤ k * (tot gA y - 1) := by
      have e1 : tot (gU k) y - gU k (y j) = ∑ i ∈ Finset.univ.erase j, gU k (y i) := by
        unfold tot; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; ring
      have e2 : tot gA y - 1 = ∑ i ∈ Finset.univ.erase j, gA (y i) := by
        unfold tot; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; simp [gA, hj]
      rw [e1, e2, Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ => gU_le _ _
    have hA1 : 1 ≤ tot gA y := by
      have : gA (y j) ≤ tot gA y :=
        Finset.single_le_sum (f := fun i => gA (y i)) (fun _ _ => gA_nonneg _) (Finset.mem_univ j)
      simpa [gA, hj] using this
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    by_cases h2 : 2 ≤ (y j).1
    · have a1 : gA ((y j).1 - 1, 0) = 1 := by simp [gA]; omega
      have a2 : gA (y j) = 1 := by simp [gA, hj]
      have a3 : gQ ((y j).1 - 1, 0) - gQ (y j) = -1 := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h2
        simp only [gQ, hm]
        have : 2 + m - 1 - 1 = m := by omega
        have h' : 2 + m - 1 = m + 1 := by omega
        rw [this, h']; push_cast; ring
      have a4 : gU k ((y j).1 - 1, 0) = 0 := by simp [gU]
      have a5 : kept y {j} = 1 := by unfold kept; rw [Finset.sum_singleton]; simp [h2]
      rw [a1, a2] at eA; rw [a3] at eQ; rw [a4] at eU
      unfold rest
      rw [eA, eQ, eU, a5, Finset.card_singleton]
      have : tot gA y * gU k (y j) ≤ n * k := by
        exact mul_le_mul hAn ujk uj0 (Nat.cast_nonneg n)
      push_cast
      nlinarith
    · have h3 : (y j).1 = 1 := by omega
      have a1 : gA ((y j).1 - 1, 0) = 0 := by simp [gA, h3]
      have a2 : gA (y j) = 1 := by simp [gA, hj]
      have a3 : gQ ((y j).1 - 1, 0) - gQ (y j) = 0 := by simp [gQ, h3]
      have a4 : gU k ((y j).1 - 1, 0) = 0 := by simp [gU]
      have a5 : kept y {j} = 0 := by unfold kept; rw [Finset.sum_singleton]; simp [h3]
      rw [a1, a2] at eA; rw [a3] at eQ; rw [a4] at eU
      unfold rest
      rw [eA, eQ, eU, a5, Finset.card_singleton]
      have : tot gA y * gU k (y j) ≤ tot gA y * k := mul_le_mul_of_nonneg_left ujk hA0
      push_cast
      nlinarith
  · -- nobody sends, or at least two stations send
    have hne : ∀ i ∈ S, S ≠ {i} := fun i _ h => h1 ⟨i, h⟩
    have eA : tot gA (resolve y S) = tot gA y := by
      rw [tot_resolve, Finset.sum_eq_zero, add_zero]
      intro i hi; simp [resolve, hi, hne i hi, gA]
    have eQ : tot gQ (resolve y S) = tot gQ y := by
      rw [tot_resolve, Finset.sum_eq_zero, add_zero]
      intro i hi; simp [resolve, hi, hne i hi, gQ]
    have eU : tot (gU k) (resolve y S) = tot (gU k) y + S.card - high k y S := by
      rw [tot_resolve]
      have : ∑ i ∈ S, (gU k (resolve y S i) - gU k (y i))
          = ∑ i ∈ S, ((1 : ℝ) - if k ≤ (y i).2 then 1 else 0) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [resolve, hi, hne i hi, ite_true, ite_false, gU, hS i hi]
        by_cases hk : k ≤ (y i).2
        · rw [min_eq_right hk, min_eq_right (by omega)]; simp [hk]
        · rw [min_eq_left (by omega), min_eq_left (by omega)]; simp [hk]
      rw [this, Finset.sum_sub_distrib]; simp [high]; ring
    have e5 : kept y S = 0 := Finset.sum_eq_zero fun i hi => by simp [hne i hi]
    unfold rest
    rw [eA, eQ, eU, e5]
    apply le_of_eq; ring

end EthernetBackoff
