import conjectures.meir_moser_squares.Round

/-!
The sum of the gap widths over all stages, for one window: at most `0.84`.
-/

namespace MeirMoser

open Finset

theorem q_real (i : ℕ) : (32768 : ℝ) ≤ q i ∧ 26 * (q i : ℝ) ≤ 25 * q (i + 1) ∧ 25 * (q (i + 1) : ℝ) ≤ 26 * q i + 24 := by
  refine ⟨by exact_mod_cast q_ge i, by exact_mod_cast (q_succ i).1, by exact_mod_cast (q_succ i).2⟩

theorem q_lt (i : ℕ) : q i + 1000 < q (i + 1) := by
  have := (q_succ i).1; have := q_ge i; omega

theorem q_mono : Monotone q := monotone_nat_of_le_succ fun i => by have := q_lt i; omega

/-- Cubes of the stage starts below a bound. -/
theorem sum_cubes {B : ℝ} (hB : 0 ≤ B) (n : ℕ) : ∑ i ∈ range n, (if (q i : ℝ) ^ 3 ≤ B then (q i : ℝ) ^ 3 else 0) ≤ 9.013 * B := by
  have key : ∀ n, ∑ i ∈ range n, (if (q i : ℝ) ^ 3 ≤ B then (q i : ℝ) ^ 3 else 0) ≤ 8.009 * min ((q n : ℝ) ^ 3) (1.12521 * B) := by
    intro n
    induction n with
    | zero => simp only [range_zero, sum_empty]; positivity
    | succ n ih =>
      rw [sum_range_succ]
      obtain ⟨h1, h2, h3⟩ := q_real n
      have h0 : (0 : ℝ) < q n := by linarith
      have h4 : (1.04 * (q n : ℝ)) ^ 3 ≤ (q (n + 1) : ℝ) ^ 3 := by gcongr; linarith
      have h5 : (q (n + 1) : ℝ) ^ 3 ≤ (1.04003 * (q n : ℝ)) ^ 3 := by gcongr; linarith
      have h6 : 0 < (q n : ℝ) ^ 3 := by positivity
      split_ifs with hc
      · have a1 : min ((q n : ℝ) ^ 3) (1.12521 * B) = (q n : ℝ) ^ 3 := min_eq_left (by linarith)
        have a2 : min ((q (n + 1) : ℝ) ^ 3) (1.12521 * B) = (q (n + 1) : ℝ) ^ 3 := min_eq_left (by nlinarith)
        rw [a1] at ih; rw [a2]; nlinarith
      · have : min ((q n : ℝ) ^ 3) (1.12521 * B) ≤ min ((q (n + 1) : ℝ) ^ 3) (1.12521 * B) := min_le_min (by nlinarith) le_rfl
        linarith
  refine (key n).trans ?_
  have := min_le_right ((q n : ℝ) ^ 3) (1.12521 * B)
  linarith

/-- Inverse cubes of the stage starts below a bound. -/
theorem sum_inv_cubes {B : ℝ} (hB : 0 ≤ B) (n : ℕ) : ∑ i ∈ range n, (if 1 / (q i : ℝ) ^ 3 ≤ B then 1 / (q i : ℝ) ^ 3 else 0) ≤ 9.01 * B := by
  have key : ∀ n, ∑ i ∈ range n, (if 1 / (q i : ℝ) ^ 3 ≤ B then 1 / (q i : ℝ) ^ 3 else 0) ≤ 9.01 * (B - min (1 / (q n : ℝ) ^ 3) B) := by
    intro n
    induction n with
    | zero =>
      simp only [range_zero, sum_empty]
      have := min_le_right (1 / (q 0 : ℝ) ^ 3) B
      linarith
    | succ n ih =>
      rw [sum_range_succ]
      obtain ⟨h1, h2, h3⟩ := q_real n
      have h0 : (0 : ℝ) < q n := by linarith
      have h4 : 1 / (q (n + 1) : ℝ) ^ 3 ≤ 1 / (1.04 * (q n : ℝ)) ^ 3 := by gcongr; linarith
      have h5 : 1 / (1.04 * (q n : ℝ)) ^ 3 = 1 / 1.124864 * (1 / (q n : ℝ) ^ 3) := by field_simp; norm_num
      have h6 : 0 < 1 / (q n : ℝ) ^ 3 := by positivity
      rw [h5] at h4
      have h7 := min_le_left (1 / (q (n + 1) : ℝ) ^ 3) B
      split_ifs with hc
      · rw [min_eq_left hc] at ih
        nlinarith
      · have : min (1 / (q (n + 1) : ℝ) ^ 3) B ≤ min (1 / (q n : ℝ) ^ 3) B := min_le_min (by linarith) le_rfl
        linarith
  refine (key n).trans ?_
  have : 0 ≤ min (1 / (q n : ℝ) ^ 3) B := le_min (by positivity) hB
  linarith

/-- The cubes of the bins in the window. -/
theorem sum_window_cubes {lo hi : ℝ} (n : ℕ) (c : ℕ → Prop) [DecidablePred c] (h1 : ∀ k, 2 ^ 15 ≤ k → c k → lo ≤ (k : ℝ) ^ 4 ∧ ((k : ℝ) + 1) ^ 4 ≤ hi) :
    ∑ k ∈ Ico (2 ^ 15) (q n), (if c k then (k : ℝ) ^ 3 else 0) ≤ max (hi - lo) 0 / 4 := by
  generalize hJ : 2 ^ 15 = J at h1 ⊢
  have key : ∀ N, J ≤ N → ∑ k ∈ Ico J N, (if c k then (k : ℝ) ^ 3 else 0) ≤ (max lo (min hi ((N : ℝ) ^ 4)) - lo) / 4 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [Ico_self, sum_empty]
      exact div_nonneg (sub_nonneg.2 (le_max_left _ _)) (by norm_num)
    | succ N h ih =>
      rw [sum_Ico_succ_top h]
      have h0 : (0 : ℝ) ≤ N := by positivity
      have h2 : (N : ℝ) ^ 4 ≤ ((N + 1 : ℕ) : ℝ) ^ 4 := by push_cast; gcongr; linarith
      split_ifs with hc
      · obtain ⟨a1, a2⟩ := h1 N h hc
        have b1 : max lo (min hi ((N : ℝ) ^ 4)) = (N : ℝ) ^ 4 := by
          rw [min_eq_right (by push_cast at h2; linarith), max_eq_right a1]
        have b2 : max lo (min hi (((N + 1 : ℕ) : ℝ) ^ 4)) = ((N + 1 : ℕ) : ℝ) ^ 4 := by
          rw [min_eq_right (by push_cast; linarith), max_eq_right (by linarith)]
        rw [b1] at ih; rw [b2]
        push_cast
        nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]
      · have : max lo (min hi ((N : ℝ) ^ 4)) ≤ max lo (min hi (((N + 1 : ℕ) : ℝ) ^ 4)) := max_le_max le_rfl (min_le_min le_rfl h2)
        linarith
  refine (key _ (hJ ▸ q_ge n)).trans ?_
  have : max lo (min hi ((q n : ℝ) ^ 4)) - lo ≤ max (hi - lo) 0 := by
    rcases le_total lo (min hi ((q n : ℝ) ^ 4)) with h | h
    · rw [max_eq_right h]
      exact (sub_le_sub_right (min_le_left _ _) _).trans (le_max_left _ _)
    · rw [max_eq_left h, sub_self]; exact le_max_right _ _
  linarith

/-- One label bin and one window. -/
theorem gk_le {k K : ℕ} (hk : 2 ^ 15 ≤ k) (hK : 266000 ≤ K) : ((K : ℝ) - 4) / 48 * gk k K ≤
    if 9 * ((K : ℝ) - 19) ^ 3 < (k : ℝ) ^ 4 ∧ (k : ℝ) ^ 4 ≤ 60.16 * ((K : ℝ) - 19) ^ 3 then
      1.0045 * ((k : ℝ) ^ 3 / ((K : ℝ) - 19) ^ 3) + 85.5 * (((K : ℝ) - 19) / (k : ℝ) ^ 3) else 0 := by
  have hk' : (32768 : ℝ) ≤ k := by exact_mod_cast hk
  have hK' : (266000 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (K : ℝ) - 19 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (k : ℝ) - 19 := ⟨_, rfl⟩
  have hY1 : 265981 ≤ Y := by linarith
  have hy1 : 32749 ≤ y := by linarith
  have hY0 : 0 < Y := by linarith
  have hy0 : 0 < y := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have e1 : b (K - 19) = 4096 / Y ^ 3 := by rw [b, Nat.cast_sub (by omega), hY]; norm_num
  have e2 : b (K - 3) = 4096 / (Y + 16) ^ 3 := by rw [b, Nat.cast_sub (by omega), hY]; push_cast; congr 2; ring
  rw [← hY]
  unfold gk
  by_cases hc : 36864 / (k : ℝ) ^ 4 < b (K - 19) ∧ b (K - 3) < 245760 / ((k : ℝ) - 19) ^ 4
  · rw [ite_eq_left hc]
    obtain ⟨c1, c2⟩ := hc
    rw [e1, div_lt_div_iff₀ (by positivity) (by positivity)] at c1
    rw [e2, ← hy, div_lt_div_iff₀ (by positivity) (by positivity)] at c2
    have r1 : 9 * Y ^ 3 < (k : ℝ) ^ 4 := by linarith
    have r2 : (k : ℝ) ^ 4 ≤ 60.16 * Y ^ 3 := by
      have h1 : (k : ℝ) ≤ 1.000581 * y := by linarith
      have h2 : (k : ℝ) ^ 4 ≤ (1.000581 * y) ^ 4 := by gcongr
      have h3 : Y + 16 ≤ 1.0000602 * Y := by linarith
      have h4 : (Y + 16) ^ 3 ≤ (1.0000602 * Y) ^ 3 := by gcongr
      nlinarith [pow_pos hY0 3, pow_pos hy0 4]
    rw [ite_eq_left ⟨r1, r2⟩]
    have f1 : b (K - 19) - b (K - 3) ≤ 196608 / Y ^ 4 := by
      have := b_sub_le (i := K - 19) (d := 16) (by omega)
      rw [show K - 19 + 16 = K - 3 by omega, Nat.cast_sub (by omega)] at this
      push_cast at this
      rw [← hY] at this
      have e : (16 : ℝ) * (12288 / Y ^ 4) = 196608 / Y ^ 4 := by ring
      linarith
    have f2 : b (k - 15) ≤ 1.0014 * (4096 / (k : ℝ) ^ 3) := by
      rw [b, Nat.cast_sub (by omega)]; push_cast
      have h1 : (0 : ℝ) < k - 15 := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : 0.99954 * (k : ℝ) ≤ k - 15 := by linarith
      have h3 : (0.99954 * (k : ℝ)) ^ 3 ≤ (k - 15) ^ 3 := by gcongr
      nlinarith [pow_pos hk0 3]
    have f3 : b (k - 15) / b (k + 16) ^ 2 ≤ 1.00444 * ((k : ℝ) ^ 3 / 4096) := by
      have h4 : 0 < b (k + 16) := b_pos (by omega)
      rw [div_le_iff₀ (by positivity)]
      have h1 : 4096 / (1.0004883 * (k : ℝ)) ^ 3 ≤ b (k + 16) := by
        rw [b]; push_cast; gcongr; linarith
      have h2 : (4096 / (1.0004883 * (k : ℝ)) ^ 3) ^ 2 ≤ b (k + 16) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : 1.0014 * (4096 / (k : ℝ) ^ 3) ≤ 1.00444 * ((k : ℝ) ^ 3 / 4096) * (4096 / (1.0004883 * (k : ℝ)) ^ 3) ^ 2 := by
        have : 1.00444 * ((k : ℝ) ^ 3 / 4096) * (4096 / (1.0004883 * (k : ℝ)) ^ 3) ^ 2 = 1.00444 / 1.0004883 ^ 6 * (4096 / (k : ℝ) ^ 3) := by
          field_simp
        rw [this]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        norm_num
      calc _ ≤ _ := f2
        _ ≤ _ := h3
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hbk : 0 < b (k - 15) := b_pos (by omega)
    have hf : 0 ≤ ((K : ℝ) - 4) / 48 := div_nonneg (by linarith) (by norm_num)
    have hK4 : (K : ℝ) - 4 = Y + 15 := by linarith
    have e3 : ((K : ℝ) - 4) / 48 * (b (k - 15) * ((b (K - 19) - b (K - 3)) / b (k + 16) ^ 2 + 1)) =
        ((K : ℝ) - 4) / 48 * (b (K - 19) - b (K - 3)) * (b (k - 15) / b (k + 16) ^ 2) + ((K : ℝ) - 4) / 48 * b (k - 15) := by ring
    rw [e3]
    refine add_le_add ?_ ?_
    · have h5 : 0 ≤ b (k - 15) / b (k + 16) ^ 2 := by positivity
      calc _ ≤ ((K : ℝ) - 4) / 48 * (196608 / Y ^ 4) * (1.00444 * ((k : ℝ) ^ 3 / 4096)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left f1 hf) f3 h5 (by positivity)
        _ = 1.00444 * ((Y + 15) / Y) * ((k : ℝ) ^ 3 / Y ^ 3) := by rw [hK4]; field_simp; norm_num
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [mul_div_assoc', div_le_iff₀ hY0]; linarith
    · calc _ ≤ ((K : ℝ) - 4) / 48 * (1.0014 * (4096 / (k : ℝ) ^ 3)) := mul_le_mul_of_nonneg_left f2 hf
        _ = 1.0014 * 4096 / 48 * (Y + 15) / (k : ℝ) ^ 3 := by rw [hK4]; ring
        _ ≤ 85.5 * Y / (k : ℝ) ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
  · rw [ite_eq_right hc, mul_zero]
    split_ifs <;> positivity

end MeirMoser
