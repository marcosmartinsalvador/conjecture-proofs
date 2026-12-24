import conjectures.hibbard_deletion_coin.Recent
import conjectures.hibbard_deletion_coin.Fresh

/-! After many updates the trees are shorter than fresh random trees by a constant factor. -/

namespace Coin

open Finset Function

variable {n T M : ℕ}

/-- Most choices of keys are different. -/
lemma card_distinct' {N M : ℕ} (hN : 0 < N) (hM : 1000 * N ^ 2 ≤ M) :
    999 * (M : ℝ) ^ N ≤ 1000 * (distinct N M).card := by
  classical
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hNM : N ≤ M := by nlinarith
  have h1 : M.descFactorial N ≤ (distinct N M).card := by
    have h2 : Fintype.card (Fin N ↪ Fin M) = M.descFactorial N := by
      rw [Fintype.card_embedding_eq]; simp
    rw [← h2, ← card_univ]
    refine card_le_card_of_injOn (fun f k => f k) ?_ ?_
    · intro f _
      exact mem_distinct.2 f.injective
    · intro f _ g _ h
      ext k
      exact congrArg Fin.val (congrFun h k)
  have h2 := Nat.pow_sub_le_descFactorial M N
  have h3 : ((M + 1 - N : ℕ) : ℝ) ^ N ≤ (distinct N M).card := by exact_mod_cast h2.trans h1
  have h4 : (M : ℝ) * (1 - N / M) ≤ ((M + 1 - N : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), mul_sub, mul_one, mul_div_cancel₀ _ hM0'.ne']
    push_cast; linarith
  have hNM' : (N : ℝ) / M ≤ 1 := by rw [div_le_one hM0']; exact_mod_cast hNM
  have h5 : 1 + (N : ℝ) * (-(N / M)) ≤ (1 + -(N / M : ℝ)) ^ N :=
    one_add_mul_le_pow (by linarith) N
  have h6 : (N : ℝ) * (N / M) ≤ 1 / 1000 := by
    have : 1000 * (N : ℝ) ^ 2 ≤ M := by exact_mod_cast hM
    rw [mul_div_assoc', div_le_iff₀ hM0']; linarith
  have h7 : (999 : ℝ) / 1000 ≤ (1 - N / M) ^ N := by
    have : (1 + -(N / M : ℝ)) = 1 - N / M := by ring
    rw [this] at h5; linarith
  have h8 : (M : ℝ) ^ N * (999 / 1000) ≤ (distinct N M).card := by
    calc _ ≤ (M : ℝ) ^ N * (1 - N / M) ^ N := by gcongr
      _ = ((M : ℝ) * (1 - N / M)) ^ N := by rw [mul_pow]
      _ ≤ ((M + 1 - N : ℕ) : ℝ) ^ N :=
          pow_le_pow_left₀ (mul_nonneg hM0'.le (by linarith)) h4 _
      _ ≤ _ := h3
  linarith

/-- Sums over random orders are bounded by averages in the grid. -/
lemma total_le' [NeZero n] [NeZero M] (hM : 1000 * (n + T) ^ 2 ≤ M) (x : Bool) (o : Way)
    (P : ℕ → Prop) : total x o n T P ≤ all n T * (1000 / 999 * cav (fun _ => univ) (fun c : Fin n → Fin M =>
      lav n M o T (gone x P c))) := by
  classical
  have hn : 0 < n := Nat.pos_of_neZero n
  have h1 := sum_perm (N := n + T) (M := M) (fun κ => ∑ i : Fin T → Fin n, ∑ ε : Fin T → Bool,
    o.sq ε * (one x P κ i ε : ℝ)) (fun e he κ => by simp only [one_map he x])
  have h2 := card_distinct' (N := n + T) (by omega) hM
  have h3 : ∑ K ∈ distinct (n + T) M, ∑ i : Fin T → Fin n, ∑ ε : Fin T → Bool,
      o.sq ε * (one x P (fun k => (K k : ℕ)) i ε : ℝ) ≤ ∑ K : Fin (n + T) → Fin M, ∑ i : Fin T → Fin n,
        ∑ ε : Fin T → Bool, o.sq ε * gone x P (gfst K) (glst K i ε) := by
    calc _ = ∑ K ∈ distinct (n + T) M, ∑ i : Fin T → Fin n, ∑ ε : Fin T → Bool,
          o.sq ε * gone x P (gfst K) (glst K i ε) :=
          sum_congr rfl fun K hK => sum_congr rfl fun i _ => sum_congr rfl fun ε _ => by
            rw [one_grid (mem_distinct.1 hK) x P i ε]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun K _ _ =>
          sum_nonneg fun i _ => sum_nonneg fun ε _ =>
            mul_nonneg (o.sq_nonneg ε) (by unfold gone; positivity)
  rw [sum_all o] at h3
  set E := cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M o T (gone x P c)) with hE
  have hE0 : 0 ≤ E := by
    refine cav_nonneg fun c _ => ?_
    have := lav_mono (n := n) (M := M) (o := o) (w := T) (G := fun _ => 0) (H := gone x P c)
      fun l _ => by unfold gone; positivity
    rwa [lav_const] at this
  have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  have h4 : (0 : ℝ) < (distinct (n + T) M).card := by
    have : (0 : ℝ) < (M : ℝ) ^ (n + T) := by positivity
    linarith
  refine le_of_mul_le_mul_left ?_ h4
  change ((distinct (n + T) M).card : ℝ) * ∑ σ : Equiv.Perm (Fin (n + T)), _ ≤ _
  rw [← h1]
  calc _ ≤ ((n + T).factorial : ℝ) * ((M : ℝ) ^ (n + T) * (n : ℝ) ^ T * E) := by gcongr
    _ ≤ ((n + T).factorial : ℝ) * (1000 / 999 * (distinct (n + T) M).card * (n : ℝ) ^ T * E) := by
        gcongr
        linarith
    _ = _ := by unfold all; ring

/-- The upper bound with the sharp constant, for the first rule. -/
theorem upper_sharp : ∃ C : ℝ, ∃ n1 : ℕ, 0 < C ∧ ∀ (o : Way) (n T : ℕ), n1 ≤ n → n ^ 3 ≤ T →
    avg false o n T ≤ 1878 / 1000 * Real.log n + C := by
  obtain ⟨C, N1, hC, H⟩ := pairs_small (ε := 1 / 1000) (by norm_num) (by norm_num)
  refine ⟨2 * C, max N1 1, by positivity, fun o n T hn hT => ?_⟩
  have hn1 : N1 ≤ n := (le_max_left _ _).trans hn
  have hn0 : 0 < n := (le_max_right _ _).trans hn
  haveI : NeZero n := ⟨by omega⟩
  set M := 1000 * (n + T) ^ 2 with hM
  haveI : NeZero M := ⟨by positivity⟩
  have hnM : n ≤ M := by rw [hM]; nlinarith [Nat.zero_le T]
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn0
  have hall := all_pos (T := T) hn0
  have h1 := average_le (T := T) false o hn0
  have h2 := total_le' (n := n) (T := T) (M := M) le_rfl false o (fun _ => True)
  have h3 := total_le' (n := n) (T := T) (M := M) le_rfl false o.sw (fun _ => True)
  have h4 := H n M hn1 hnM o T hT
  unfold av at h4
  set a := cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M o T (gone false (fun _ => True) c)) with ha
  set b := cav (fun _ => univ) (fun c : Fin n → Fin M => lav n M o.sw T (gone false (fun _ => True) c)) with hb
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h7 : 0 < all n T * n := by positivity
  refine le_of_mul_le_mul_right ?_ h7
  calc avg false o n T * (all n T * n) ≤ all n T * (1000 / 999 * (a + b)) := by linarith
    _ ≤ all n T * (n * (1878 / 1000 * Real.log n + 2 * C)) := by
        refine mul_le_mul_of_nonneg_left ?_ hall.le
        have g1 : 0 ≤ n * Real.log n := by positivity
        have g2 : 0 ≤ C * n := by positivity
        linarith
    _ = _ := by ring

/-- After `n ^ 3` updates or more, the average depth is at least 6% below that of a fresh tree. -/
theorem shorter : ∃ N : ℕ, ∀ (o : Way) (n T : ℕ), N ≤ n → n ^ 3 ≤ T →
    0 < n ∧ avg false o n T ≤ 94 / 100 * (2 * Real.log n - 4) := by
  obtain ⟨C, n1, hC, H⟩ := upper_sharp
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.exp (500 * (C + 4)))
  refine ⟨max n1 N, fun o n T hn hT => ?_⟩
  have h1 : Real.exp (500 * (C + 4)) ≤ n := hN.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have h2 : (0 : ℝ) < n := (Real.exp_pos _).trans_le h1
  have h3 : 500 * (C + 4) ≤ Real.log n := (Real.le_log_iff_exp_le h2).2 h1
  have h4 := H o n T ((le_max_left _ _).trans hn) hT
  exact ⟨by exact_mod_cast h2, by linarith⟩

end Coin
