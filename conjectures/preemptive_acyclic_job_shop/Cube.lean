import conjectures.preemptive_acyclic_job_shop.Pull

/-!
# Nearly invariant weights in a cube, and the Komlos theorem

Lemma 1.5 of S. Karingula and S. Lovett, "An elementary proof of the Komlos conjecture"
(arXiv:2609.20979), done here on the grid of integers from the start: the weights are squares of
products of tents. The Komlos conjecture itself was first proved by S. Guo, E. X. Fang and J. Lu
(arXiv:2609.11189).
-/

namespace JobShop

open Function Finset

/-- A tent of height `M` over the integers from `-M` to `M`. -/
noncomputable def hat (M : ℕ) (t : ℤ) : ℝ := max 0 ((M : ℝ) - |(t : ℝ)|)

theorem hat_nonneg (M : ℕ) (t : ℤ) : 0 ≤ hat M t := le_max_left _ _

theorem hat_neg (M : ℕ) (t : ℤ) : hat M (-t) = hat M t := by simp [hat]

theorem hat_zero {M : ℕ} {t : ℤ} (h : t ∉ Icc (-(M : ℤ)) M) : hat M t = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  have h1 : (M : ℤ) ≤ |t| := by
    rcases h with h | h
    · have := neg_le_abs t; omega
    · have := le_abs_self t; omega
  have h2 : (M : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast h1
  exact max_eq_left (by linarith)

theorem hat_lip (M : ℕ) (s t : ℤ) : |hat M s - hat M t| ≤ |(s : ℝ) - t| := by
  unfold hat
  have h := abs_le.1 (abs_abs_sub_abs_le (s : ℝ) t)
  have h0 := abs_nonneg ((s : ℝ) - t)
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    refine max_le (by linarith [le_max_left 0 ((M : ℝ) - |(s : ℝ)|)]) ?_
    linarith [le_max_right 0 ((M : ℝ) - |(s : ℝ)|), h.2]
  · rw [sub_le_iff_le_add]
    refine max_le (by linarith [le_max_left 0 ((M : ℝ) - |(t : ℝ)|)]) ?_
    linarith [le_max_right 0 ((M : ℝ) - |(t : ℝ)|), h.1]

theorem hat_fin (M : ℕ) : (support (hat M)).Finite :=
  (Icc (-(M : ℤ)) M).finite_toSet.subset fun t ht => by
    by_contra h
    exact ht (hat_zero h)

/-- The sum of the squares of a tent. -/
noncomputable def hatSq (M : ℕ) : ℝ := ∑ t ∈ Icc (-(M : ℤ)) M, hat M t ^ 2

theorem hatSq_big (N : ℕ) : ((100 * N : ℕ) : ℝ) ^ 3 / 4 ≤ hatSq (100 * N) := by
  have h1 : ∑ t ∈ Icc (-(50 * N : ℤ)) (50 * N), ((50 : ℝ) * N) ^ 2 ≤ hatSq (100 * N) := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _)
    · intro t ht
      rw [mem_Icc] at ht
      have h2 : |t| ≤ 50 * N := abs_le.2 ht
      have h3 : |(t : ℝ)| ≤ 50 * N := by exact_mod_cast h2
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      refine le_max_of_le_right ?_
      push_cast; linarith
    · intro t ht
      rw [mem_Icc] at ht ⊢
      push_cast
      constructor <;> linarith [ht.1, ht.2]
  refine le_trans ?_ h1
  rw [sum_const, Int.card_Icc, nsmul_eq_mul]
  have : ((50 * (N : ℤ) + 1 - -(50 * N)).toNat : ℝ) = 100 * N + 1 := by
    have : (50 * (N : ℤ) + 1 - -(50 * N)).toNat = 100 * N + 1 := by omega
    rw [this]; push_cast; ring
  rw [this]
  push_cast
  nlinarith [sq_nonneg (N : ℝ)]

theorem tsum_hat (M : ℕ) (f : ℤ → ℝ) (h : ∀ t, hat M t = 0 → f t = 0) :
    ∑' t, f t = ∑ t ∈ Icc (-(M : ℤ)) M, f t :=
  tsum_eq_sum fun t ht => h t (hat_zero ht)

/-- A tent and its shift are close in mean square. -/
theorem hat_corr {N : ℕ} (hN : 0 < N) {w : ℤ} (hw : |w| ≤ (100 * N : ℕ)) :
    hatSq (100 * N) * (1 - 10 * (w : ℝ) ^ 2 / ((100 * N : ℕ) : ℝ) ^ 2) ≤
      ∑ t ∈ Icc (-((100 * N : ℕ) : ℤ)) (100 * N : ℕ), hat (100 * N) t * hat (100 * N) (t - w) := by
  have hB := hatSq_big N
  obtain ⟨M, hM⟩ : ∃ M, M = 100 * N := ⟨_, rfl⟩
  rw [← hM] at hB hw ⊢
  have hM0 : (0 : ℝ) < M := by rw [hM]; positivity
  have hf := hat_fin M
  have f1 : (support fun t => hat M t ^ 2).Finite := fin_of_le hf fun t ht => by simp [ht]
  have f2 : (support fun t => hat M (t - w) ^ 2).Finite := by
    refine (f1.image fun t => t + w).subset ?_
    intro t ht
    exact ⟨t - w, ht, by simp⟩
  have f3 : (support fun t => hat M t * hat M (t - w)).Finite := fin_mul hf _
  have s1 : ∑' t, hat M t ^ 2 = hatSq M := tsum_hat M _ fun t ht => by simp [ht]
  have s2 : ∑' t, hat M (t - w) ^ 2 = hatSq M := by
    rw [← s1, ← (Equiv.subRight w).tsum_eq fun t => hat M t ^ 2]
    rfl
  have s3 : ∑' t, hat M t * hat M (t - w) =
      ∑ t ∈ Icc (-(M : ℤ)) M, hat M t * hat M (t - w) := tsum_hat M _ fun t ht => by simp [ht]
  have s4 : ∑' t, (hat M t - hat M (t - w)) ^ 2 ≤ 5 * M * (w : ℝ) ^ 2 := by
    rw [tsum_eq_sum (s := Icc (-(2 * M : ℤ)) (2 * M))]
    · refine (sum_le_card_nsmul _ _ ((w : ℝ) ^ 2) ?_).trans ?_
      · intro t _
        have := hat_lip M t (t - w)
        rw [← sq_abs (hat M t - _), ← sq_abs (w : ℝ)]
        refine pow_le_pow_left₀ (abs_nonneg _) (this.trans ?_) 2
        push_cast
        rw [show (t : ℝ) - (t - w) = w by ring]
      · rw [Int.card_Icc, nsmul_eq_mul]
        have h1 : (2 * (M : ℤ) + 1 - -(2 * M)).toNat = 4 * M + 1 := by omega
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
        push_cast; linarith
    · intro t ht
      have h1 : t ∉ Icc (-(M : ℤ)) M := by
        intro h; apply ht; rw [mem_Icc] at h ⊢; omega
      have h2 : t - w ∉ Icc (-(M : ℤ)) M := by
        intro h; apply ht; rw [mem_Icc] at h ⊢
        have := abs_le.1 hw; omega
      rw [hat_zero h1, hat_zero h2]; norm_num
  have s5 : ∑' t, (hat M t - hat M (t - w)) ^ 2 =
      hatSq M + hatSq M - 2 * ∑' t, hat M t * hat M (t - w) := by
    rw [← s1, ← tsum_mul_left]
    nth_rw 2 [s1]
    rw [← s2, ← Summable.tsum_add (summable_of_fin f1) (summable_of_fin f2),
      ← Summable.tsum_sub (summable_of_fin (fin_add f1 f2)) (summable_of_fin (fin_mul' f3 _))]
    congr 1; funext t; ring
  rw [← s3]
  have h6 : 5 * M * (w : ℝ) ^ 2 / 2 ≤ hatSq M * (10 * (w : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
    calc 5 * M * (w : ℝ) ^ 2 / 2 = (M : ℝ) ^ 3 / 4 * (10 * (w : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
          field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)
  linarith

end JobShop
