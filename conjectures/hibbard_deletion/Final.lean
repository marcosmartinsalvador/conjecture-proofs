import conjectures.hibbard_deletion.Keys

/-! The bounds for the average depth. -/

namespace HD

open Finset Function

variable {n T : ℕ} {join : BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ}

lemma good_of {M : ℕ} {K : Fin (n + T) → ℕ} (hK : K ∈ distinct (n + T) M) (i : Fin T → Fin n) :
    (∀ k, fst K k ∈ Icc 1 M) ∧ Fits M (snd K i) ∧ Good (fst K) (snd K i) := by
  rw [mem_distinct] at hK
  refine ⟨fun k => hK.2 _, fun p hp => ?_, (fresh_of hK.1).good i⟩
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hp
  exact hK.2 _

lemma length_deep (hj : BinaryTree.Keeps join) {M : ℕ} {K : Fin (n + T) → ℕ}
    (hK : K ∈ distinct (n + T) M) (i : Fin T → Fin n) :
    (trun join (start (fst K)) (fst K) (snd K i)).keys.length = n := by
  have h := (good_of hK i).2.2
  have h0 : Injective (fst K) := (fresh_of (mem_distinct.1 hK).1).inj
  exact keys_length (inv_run hj (inv_start _ h0) h) (good_run h)

lemma total_const (a : ℝ) (K : Fin (n + T) → ℕ) :
    total (fun _ _ => a) K = (n : ℝ) ^ T * a := by
  unfold total
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma average_le (hj : BinaryTree.Keeps join) (hb : BinaryTree.Blind join) (hn : 0 < n) {M : ℕ}
    (hM : 2 * (n + T) ^ 2 ≤ M) {a : ℝ}
    (h : ∑ K ∈ distinct (n + T) M, total (deep join) K ≤
      (distinct (n + T) M).card * (n : ℝ) ^ T * a) : averageDepth join n T * n ≤ a := by
  have h1 := card_distinct (N := n + T) (by omega) hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le (by positivity) hM
  have h2 : (0 : ℝ) < (distinct (n + T) M).card := by
    have : (0 : ℝ) < (M : ℝ) ^ (n + T) := by positivity
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← average_eq hj hb hn] at h
  have h3 : (0 : ℝ) < (distinct (n + T) M).card * (n : ℝ) ^ T := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  calc _ = averageDepth join n T * ((distinct (n + T) M).card * (n : ℝ) ^ T * n) := by ring
    _ ≤ _ := h

lemma le_average (hj : BinaryTree.Keeps join) (hb : BinaryTree.Blind join) (hn : 0 < n) {M : ℕ}
    (hM : 2 * (n + T) ^ 2 ≤ M) {a : ℝ}
    (h : (distinct (n + T) M).card * (n : ℝ) ^ T * a ≤
      ∑ K ∈ distinct (n + T) M, total (deep join) K) : a ≤ averageDepth join n T * n := by
  have h1 := card_distinct (N := n + T) (by omega) hM
  have hM0 : (0 : ℝ) < M := by exact_mod_cast lt_of_lt_of_le (by positivity) hM
  have h2 : (0 : ℝ) < (distinct (n + T) M).card := by
    have : (0 : ℝ) < (M : ℝ) ^ (n + T) := by positivity
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← average_eq hj hb hn] at h
  have h3 : (0 : ℝ) < (distinct (n + T) M).card * (n : ℝ) ^ T := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  calc _ ≤ averageDepth join n T * ((distinct (n + T) M).card * (n : ℝ) ^ T * n) := h
    _ = _ := by ring

/-- A bound that holds for every tree. -/
lemma average_small (hj : BinaryTree.Keeps join) (hb : BinaryTree.Blind join) (hn : 0 < n) :
    averageDepth join n T ≤ n ∧ (n : ℝ) - 1 ≤ averageDepth join n T * n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set M := 2 * (n + T) ^ 2 with hM
  constructor
  · have := average_le (a := (n : ℝ) ^ 2) hj hb hn hM.ge (by
      calc _ ≤ ∑ K ∈ distinct (n + T) M, total (fun _ _ => (n : ℝ) ^ 2) K := by
            refine sum_le_sum fun K hK => sum_le_sum fun i _ => ?_
            have h1 := BinaryTree.depthSum_le_sq (trun join (start (fst K)) (fst K) (snd K i))
            rw [length_deep hj hK i] at h1
            have h2 : ((trun join (start (fst K)) (fst K) (snd K i)).depthSum 0 : ℝ) ≤
                (n : ℝ) ^ 2 := by exact_mod_cast h1
            exact h2
        _ = _ := by simp only [total_const, sum_const, nsmul_eq_mul]; ring)
    refine le_of_mul_le_mul_right ?_ hn'
    linarith [this, sq (n : ℝ)]
  · refine le_average (a := (n : ℝ) - 1) hj hb hn hM.ge ?_
    calc _ = ∑ K ∈ distinct (n + T) M, total (fun _ _ => (n : ℝ) - 1) K := by
          simp only [total_const, sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
          refine sum_le_sum fun K hK => sum_le_sum fun i _ => ?_
          have h1 := BinaryTree.le_depthSum (trun join (start (fst K)) (fst K) (snd K i))
          rw [length_deep hj hK i] at h1
          unfold deep
          have : (n : ℝ) ≤ ((trun join (start (fst K)) (fst K) (snd K i)).depthSum 0 : ℝ) + 1 := by
            exact_mod_cast h1
          linarith

/-- The upper bound, for both rules. -/
theorem upper (hj : BinaryTree.Keeps join) (hb : BinaryTree.Blind join) (hw : Walks join)
    (hadd : Adds join) (hn : 2 ≤ n) (hT : n ^ 2 ≤ T) :
    averageDepth join n T ≤ 12400000 * √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn'.le
  have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  by_cases h16 : n < 8192 ^ 2
  · have h1 := (average_small (T := T) hj hb (by omega : 0 < n)).1
    have h2 : √(n : ℝ) ≤ 8192 := by
      rw [Real.sqrt_le_left (by norm_num)]
      exact_mod_cast h16.le
    nlinarith
  · have hq1 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
    have hq0 : 8192 ≤ Nat.sqrt n := Nat.le_sqrt'.2 (by omega)
    have hq3 : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' n
    set q := Nat.sqrt n + 1 with hq
    have hq2 : q ^ 2 ≤ 4 * n := by nlinarith
    have hL : 0 < 2 * (n + T) ^ 2 := by positivity
    have hM : 2 * (n + T) ^ 2 ≤ q * (2 * (n + T) ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
    have hM' : n ^ 2 ≤ q * (2 * (n + T) ^ 2) := by
      nlinarith [Nat.zero_le (n * T), Nat.zero_le (T ^ 2)]
    have h1 := upper_model (T := T) hj hw hadd (by omega) hq1.le hq2 hL rfl hM' (by omega) hT
      start inv_start
    have h2 := average_le hj hb (by omega) hM
      (sum_distinct_le (F := deep join) (by omega) hM fun c l => by unfold deep; positivity)
    have h3 : EE n (q * (2 * (n + T) ^ 2)) T (deep join) ≤ 6200000 * (n * √n) := h1
    refine le_of_mul_le_mul_right ?_ hn'
    linarith

/-- The lower bound, for both rules. -/
theorem lower (hj : BinaryTree.Keeps join) (hb : BinaryTree.Blind join) (hw : Walks join)
    (hn : 2 ≤ n) (hT : n ^ 2 ≤ T) : 1 / 10000 * √n ≤ averageDepth join n T := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h16 : n < 320000
  · have h1 := (average_small (T := T) hj hb (by omega : 0 < n)).2
    have h2 : √(n : ℝ) ≤ 1000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : (n : ℝ) < 320000 := by exact_mod_cast h16
      linarith
    have h3 : (1 : ℝ) / 2 ≤ averageDepth join n T := by
      refine le_of_mul_le_mul_right ?_ hn'
      linarith
    linarith
  · set m := n / 320000 with hm
    have hm1 : 1 ≤ m := by omega
    have hm2 : 320000 * m ≤ n := by omega
    have hm3 : n < 320000 * (m + 1) := by omega
    have hR1 : m < (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
    have hR0 : 1 ≤ Nat.sqrt m := Nat.le_sqrt'.2 (by omega)
    have hR3 : Nat.sqrt m ^ 2 ≤ m := Nat.sqrt_le' m
    set R := Nat.sqrt m with hR
    have hRn : 320000 * R ^ 2 ≤ n := by omega
    have hnR : n ≤ (1200 * R) ^ 2 := by nlinarith
    have hM : 2 * (n + T) ^ 2 ≤ 4 * R * (2 * (n + T) ^ 2) := Nat.le_mul_of_pos_left _ (by omega)
    have hM' : n ^ 2 ≤ 4 * R * (2 * (n + T) ^ 2) := by
      nlinarith [Nat.zero_le (n * T), Nat.zero_le (T ^ 2)]
    set M := 4 * R * (2 * (n + T) ^ 2) with hMdef
    obtain ⟨B, hB0, hB, hdeep⟩ := lower_model (n := n) (T := T) (by omega) hRn hMdef hM' hT
    have h1 := sum_distinct_le (n := n) (T := T) (by omega) hM hB0
    have hsqrt : √(n : ℝ) ≤ 1200 * R := by
      rw [Real.sqrt_le_left (by positivity)]
      exact_mod_cast hnR
    have hD : (0 : ℝ) ≤ (distinct (n + T) M).card * (n : ℝ) ^ T := by positivity
    have h2 : (n : ℝ) * R / 8 ≤ averageDepth join n T * n := by
      refine le_average hj hb (by omega) hM ?_
      have h3 : ∑ K ∈ distinct (n + T) M, (total (fun _ _ => (n * R / 4 : ℝ)) K - total B K) ≤
          ∑ K ∈ distinct (n + T) M, total (deep join) K := by
        refine sum_le_sum fun K hK => ?_
        unfold total
        rw [← sum_sub_distrib]
        refine sum_le_sum fun i _ => ?_
        obtain ⟨g1, g2, g3⟩ := good_of hK i
        exact hdeep join _ _ _ hj hw (inv_start _ (fresh_of (mem_distinct.1 hK).1).inj) g1 g2 g3
      rw [sum_sub_distrib] at h3
      simp only [total_const, sum_const, nsmul_eq_mul] at h3
      have h4 : ((distinct (n + T) M).card * (n : ℝ) ^ T) * (2 * EE n M T B) ≤
          ((distinct (n + T) M).card * (n : ℝ) ^ T) * (n * R / 8) := by
        refine mul_le_mul_of_nonneg_left ?_ hD
        linarith
      nlinarith
    refine le_of_mul_le_mul_right ?_ hn'
    calc 1 / 10000 * √(n : ℝ) * n ≤ 1 / 10000 * (1200 * R) * n := by gcongr
      _ ≤ n * R / 8 := by
        have : (0 : ℝ) ≤ n * R := by positivity
        linarith
      _ ≤ _ := h2

end HD
