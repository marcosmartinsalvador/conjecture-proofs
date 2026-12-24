import conjectures.hibbard_deletion_coin.Pair

/-! A hop is long with positive chance. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M] {ι : Type*} [Fintype ι]

lemma le_dist (c : Fin n → Fin M) (p e : ℤ) (Z : ℕ) (k : ℕ) : ∀ z : ℕ, Z ≤ z + k →
    (∀ y : ℕ, z ≤ y → y < Z → c (slot n (p + e * y)) ≠ lev n M (p + e * y)) →
    Z ≤ dist c p e k z := by
  induction k with
  | zero => intro z h _; simpa [dist] using h
  | succ k ih =>
    intro z h hy
    rw [dist]
    split_ifs with hq
    · by_contra hc
      exact hy z le_rfl (by omega) hq
    · exact ih _ (by omega) fun y h1 h2 => hy y (by omega) h2

/-- The levels of slot `i` among the first places. -/
noncomputable def win (n M : ℕ) [NeZero n] [NeZero M] (p e : ℤ) (Z : ℕ) (i : Fin n) :
    Finset (Fin M) :=
  ((Ico 1 Z).filter fun y : ℕ => slot n (p + e * y) = i).image fun y : ℕ => lev n M (p + e * y)

lemma card_win (p : ℤ) (b : Bool) (Z : ℕ) (i : Fin n) :
    (win n M p (sg b) Z i).card ≤ Z / n + 1 := by
  have hn : 0 < n := Nat.pos_of_neZero n
  refine card_image_le.trans ?_
  rw [← card_range (Z / n + 1)]
  refine card_le_card_of_injOn (fun y => y / n) ?_ ?_
  · intro y hy
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hy
    simp only [coe_range, Set.mem_Iio]
    have := Nat.div_le_div_right (c := n) hy.1.2.le
    omega
  · intro y hy y' hy' h
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq] at hy hy'
    have h1 : slot n (p + sg b * y) = slot n (p + sg b * y') := hy.2.trans hy'.2.symm
    rw [slot_eq_iff] at h1
    have h2 : (n : ℤ) ∣ (y : ℤ) - y' := by
      have e : p + sg b * y - (p + sg b * y') = sg b * ((y : ℤ) - y') := by ring
      rw [e] at h1
      cases b
      · simp only [sg, Bool.false_eq_true, if_false, neg_mul, one_mul, dvd_neg] at h1
        exact h1
      · simpa [sg] using h1
    have h3 : y % n = y' % n := by
      have h4 := (Int.emod_eq_emod_iff_emod_sub_eq_zero).2 (Int.emod_eq_zero_of_dvd h2)
      exact_mod_cast h4
    have h4 := Nat.div_add_mod y n
    have h5 := Nat.div_add_mod y' n
    simp only at h
    rw [h, h3] at h4
    omega

lemma one_sub_ge {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : Real.exp (-(2 * t)) ≤ 1 - t := by
  have h2 := Real.add_one_le_exp (2 * t)
  have h3 : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-(2 * t))
  nlinarith

/-- With positive chance a hop is long. -/
lemma jump {L : ℕ} (hL : 4 * L + 4 ≤ n) (hnM : n ≤ M) (p : ℤ) (b : Bool)
    {A : Fin n → Finset (Fin M)} (hA : ∀ i, (A i).Nonempty)
    (h0 : A (slot n p) = {lev n M p}) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, ∀ y : ℕ, 1 ≤ y → y < L * M → slot n (p + sg b * y) = i →
      lev n M (p + sg b * y) ∉ A i)
    (hS' : ∀ i ∉ S, (M : ℝ) / 2 ≤ (A i).card) :
    Real.exp (-(4 * L + 4)) ≤ hopE p b A (fun _ z => if L * M ≤ z then 1 else 0) := by
  have hM := M_pos' (M := M)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  set W := win n M p (sg b) (L * M) with hW
  have h1 : ∏ i, (((A i \ W i).card : ℝ) / (A i).card) ≤
      cav A (fun c => if L * M ≤ dist c p (sg b) (n * M) 1 then 1 else 0) := by
    have e : ∏ i, (((A i \ W i).card : ℝ) / (A i).card) =
        (∑ c ∈ Fintype.piFinset fun i => A i \ W i, (1 : ℝ)) / ∏ i, ((A i).card : ℝ) := by
      rw [sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset, prod_div_distrib]
      push_cast; rfl
    rw [e]
    unfold cav
    gcongr
    have hsub : (Fintype.piFinset fun i => A i \ W i) ⊆ Fintype.piFinset A :=
      Fintype.piFinset_subset _ _ fun i => sdiff_subset
    refine le_trans (sum_le_sum fun c hc => ?_)
      (sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => by split_ifs <;> norm_num)
    rw [Fintype.mem_piFinset] at hc
    rw [if_pos]
    refine le_dist c p (sg b) _ _ _ ?_ fun y y1 y2 h2 => ?_
    · have : L * M ≤ n * M := Nat.mul_le_mul_right _ (by omega)
      omega
    · have h3 := (mem_sdiff.1 (hc (slot n (p + sg b * y)))).2
      apply h3
      rw [h2, hW]
      unfold win
      exact mem_image.2 ⟨y, by simp [y1, y2], rfl⟩
  have h2 : cav A (fun c => if L * M ≤ dist c p (sg b) (n * M) 1 then (1 : ℝ) else 0) =
      hopE p b A (fun _ z => if L * M ≤ z then 1 else 0) := by
    rw [cav_hop p b A (fun _ z => if L * M ≤ z then (1 : ℝ) else 0)]
    exact hopE_congr (by omega) hA h0 fun A' z hl => cav_const hl.ne _
  rw [← h2]
  refine le_trans ?_ h1
  set t : ℝ := (2 * L + 2) / n with ht
  have hLn : (4 * L + 4 : ℝ) ≤ n := by exact_mod_cast hL
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by rw [ht, div_le_iff₀ hn0]; linarith
  have h3 : Real.exp (-(4 * L + 4)) = ∏ _i : Fin n, Real.exp (-(2 * t)) := by
    rw [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1
    rw [ht]; field_simp; ring
  rw [h3]
  refine prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun i _ => ?_
  have hc : (0 : ℝ) < (A i).card := by exact_mod_cast (hA i).card_pos
  by_cases hi : i ∈ S
  · have : A i \ W i = A i := by
      refine sdiff_eq_self_of_disjoint (disjoint_right.2 ?_)
      intro a ha
      rw [hW] at ha
      unfold win at ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
      rw [mem_filter, mem_Ico] at hy
      exact hS i hi y hy.1.1 hy.1.2 hy.2
    rw [this, div_self hc.ne']
    exact Real.exp_le_one_iff.2 (by linarith)
  · refine (one_sub_ge ht0 ht1).trans ?_
    rw [le_div_iff₀ hc]
    have h4 : ((A i).card : ℝ) - (W i).card ≤ (A i \ W i).card := by
      have := le_card_sdiff (W i) (A i)
      have h5 : (A i).card ≤ (A i \ W i).card + (W i).card := by omega
      have h6 : ((A i).card : ℝ) ≤ (A i \ W i).card + (W i).card := by exact_mod_cast h5
      linarith
    have h5 : ((W i).card : ℝ) ≤ L * M / n + 1 := by
      have h6 := card_win (M := M) p b (L * M) i
      have h7 : ((W i).card : ℝ) ≤ ((L * M / n : ℕ) : ℝ) + 1 := by exact_mod_cast h6
      have h8 : ((L * M / n : ℕ) : ℝ) ≤ ((L * M : ℕ) : ℝ) / n := Nat.cast_div_le
      push_cast at h8
      linarith
    have h6 := hS' i hi
    have h7 : (L * M / n + 1 : ℝ) ≤ t * (M / 2) := by
      have : (n : ℝ) ≤ M := by exact_mod_cast hnM
      have h9 : t * (M / 2) = L * M / n + M / n := by rw [ht]; field_simp
      rw [h9]
      have : (1 : ℝ) ≤ M / n := by rw [le_div_iff₀ hn0]; linarith
      linarith
    have h8 : t * (M / 2) ≤ t * (A i).card := by gcongr
    linarith

end Coin
