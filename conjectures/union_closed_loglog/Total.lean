import conjectures.union_closed_loglog.Sizes

/-! The sum of the sizes `t i` for one threshold `θ`: at most `140 (q / θ) (log (q + 1) + log (2 / θ))`. -/

namespace UCL
open Finset Real

section numbers

/-- sizes in groups `2 ^ j log 2 ≤ log (1 / t) < 2 ^ (j + 1) log 2` -/
lemma groups_le {S : Finset ℕ} {t : ℕ → ℝ} {Q m : ℝ} (hQ : 0 < Q) (ht : ∀ i ∈ S, 0 < t i)
    (ht2 : ∀ i ∈ S, t i ≤ 1 / 2) (hm : ∑ i ∈ S, t i ≤ m)
    (hL : ∀ S' ⊆ S, ∑ i ∈ S', t i * log (1 / t i) ≤ Q * log (S'.card + 1)) (R : ℕ) :
    ∑ i ∈ S.filter (fun i => log (1 / t i) < 2 ^ R * log 2), t i ≤
      Q * (2 * R + (2 - 2 * (1 / 2) ^ R) * (log (m + 1) / log 2)) := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hm0 : 0 ≤ m := le_trans (sum_nonneg fun i hi => (ht i hi).le) hm
  induction R with
  | zero =>
    rw [sum_eq_zero]
    · simp
    · intro i hi
      obtain ⟨h1, h2⟩ := mem_filter.1 hi
      have h3 : log 2 ≤ log (1 / t i) := by
        refine log_le_log (by norm_num) ?_
        rw [le_div_iff₀ (ht i h1)]; linarith [ht2 i h1]
      simp only [pow_zero, one_mul] at h2; linarith
  | succ R ih =>
    set I := S.filter fun i => 2 ^ R * log 2 ≤ log (1 / t i) ∧ log (1 / t i) < 2 ^ (R + 1) * log 2 with hI
    have hIS : I ⊆ S := filter_subset _ _
    have e1 : S.filter (fun i => log (1 / t i) < 2 ^ (R + 1) * log 2) =
        S.filter (fun i => log (1 / t i) < 2 ^ R * log 2) ∪ I := by
      ext i; simp only [hI, mem_union, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_or_ge (log (1 / t i)) (2 ^ R * log 2) with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h1, h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _, h2⟩)
        · refine ⟨h1, lt_of_lt_of_le h2 ?_⟩
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ R)) hl2.le
        · exact ⟨h1, h2⟩
    have hd : Disjoint (S.filter (fun i => log (1 / t i) < 2 ^ R * log 2)) I := by
      rw [disjoint_left]; intro i h1 h2
      have h1 := (mem_filter.1 h1).2
      have h2 := (mem_filter.1 h2).2.1
      linarith
    rw [e1, sum_union hd]
    obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 ^ R := ⟨_, rfl⟩
    have hp0 : 0 < p := by rw [hp]; positivity
    -- the new group
    have h1 : p * log 2 * ∑ i ∈ I, t i ≤ Q * log (I.card + 1) := by
      refine le_trans ?_ (hL I hIS)
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h2, h3, _⟩ := mem_filter.1 hi
      rw [mul_comm, hp]; exact mul_le_mul_of_nonneg_left h3 (ht i h2).le
    have h2 : log ((I.card : ℝ) + 1) ≤ log (m + 1) + 2 * p * log 2 := by
      have h3 : (I.card : ℝ) * exp (-(2 * p * log 2)) ≤ m := by
        rw [← nsmul_eq_mul]
        refine le_trans (card_nsmul_le_sum _ _ _ fun i hi => ?_)
          (le_trans (sum_le_sum_of_subset_of_nonneg hIS fun i hi _ => (ht i hi).le) hm)
        obtain ⟨h4, _, h5⟩ := mem_filter.1 hi
        rw [← le_log_iff_exp_le (ht i h4)]
        rw [one_div, log_inv, pow_succ, ← hp] at h5; linarith
      have h4 : 1 ≤ exp (2 * p * log 2) := one_le_exp (by positivity)
      have h5 : (I.card : ℝ) ≤ m * exp (2 * p * log 2) := by
        have := mul_le_mul_of_nonneg_right h3 (exp_pos (2 * p * log 2)).le
        rwa [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
      calc _ ≤ log ((m + 1) * exp (2 * p * log 2)) := log_le_log (by positivity) (by linarith)
        _ = _ := by rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
    have h3 : ∑ i ∈ I, t i ≤ Q * (2 + 1 / p * (log (m + 1) / log 2)) := by
      have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 hQ.le)
      have h5 : Q * (log (m + 1) + 2 * p * log 2) =
          p * log 2 * (Q * (2 + 1 / p * (log (m + 1) / log 2))) := by field_simp; ring
      rw [h5] at h4
      exact le_of_mul_le_mul_left h4 (by positivity)
    have h6 : (1 / 2 : ℝ) ^ R = 1 / p := by rw [hp, one_div, one_div, inv_pow]
    have h7 : (1 / 2 : ℝ) ^ (R + 1) = 1 / p / 2 := by rw [pow_succ, h6]; ring
    rw [h6] at ih
    rw [h7]; push_cast
    calc _ ≤ _ := add_le_add ih h3
      _ = _ := by ring

/-- the last estimate: from an inequality for `m` that has `log m` on the right -/
lemma solve_le {Q m a : ℝ} (hQ : 1 ≤ Q) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (h : m ≤ Q * (a + 3 * log Q + 6 * log (m + 1))) : m ≤ Q * (2 * a + 20 + 15 * log Q) := by
  have hQ0 : 0 < Q := by linarith
  have h1 := log_le_sub_one_of_pos (show 0 < (m + 1) / (16 * Q) by positivity)
  rw [log_div (by positivity) (by positivity), log_mul (by norm_num) hQ0.ne',
    show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at h1
  have h2 := log_two_lt_d9
  have h3 : 6 * Q * log (m + 1) ≤ 6 * Q * ((m + 1) / (2 ^ 4 * Q) - 1 + (4 * 0.6931471808 + log Q)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast at h1; linarith
  have h4 : 6 * Q * ((m + 1) / (2 ^ 4 * Q) - 1 + (4 * 0.6931471808 + log Q)) =
      3 / 8 * (m + 1) + 6 * Q * (4 * 0.6931471808 - 1) + 6 * (Q * log Q) := by field_simp; ring
  have h5 : 0 ≤ log Q := log_nonneg hQ
  have h6 : 0 ≤ Q * log Q := by positivity
  have h7 : 0 ≤ Q * a := by positivity
  nlinarith

end numbers

variable {ι : Type} [DecidableEq ι] {A : Finset ι} {X : ι → ℕ → Bool} {n q : ℕ} {θ : ℝ} {S : Finset ℕ} {t : ℕ → ℝ}

theorem total_le (hq : 1 ≤ q) (hA : A.Nonempty)
    (hM : ∀ (s : Fin (q + 1) → ℕ) (y : Fin (q + 1) → ι), (∀ j, s j < n) → (∀ j, y j ∈ A) →
      ¬ ∀ j k, (X (y j) (s k) = true ↔ j = k))
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hS : ∀ i ∈ S, i < n) (ht : ∀ i ∈ S, 0 < t i) (ht2 : ∀ i ∈ S, t i ≤ 1 / 2)
    (htA : ∀ i ∈ S, θ * A.card ≤ (A.filter fun x => t i ≤ w A X i x).card) :
    ∑ i ∈ S, t i ≤ 140 * (q / θ * (log (q + 1) + log (2 / θ))) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  have hl20 : 0 < log 2 := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∑ i ∈ S, t i := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact sum_nonneg fun i hi => (ht i hi).le
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = q / θ := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQ, le_div_iff₀ hθ]; linarith
  have hQ0 : 0 < Q := by linarith
  have hθ2 : (2 : ℝ) ≤ 2 / θ := by rw [le_div_iff₀ hθ]; linarith
  have hlθ : log 2 ≤ log (2 / θ) := log_le_log (by norm_num) hθ2
  have hlm : 0 ≤ log (2 * m + 1) := log_nonneg (by linarith)
  have hlm1 : 0 ≤ log (m + 1) := log_nonneg (by linarith)
  -- the threshold
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = log 2 + log (2 * m + 1) + 2 * q * log (2 / θ) := ⟨_, rfl⟩
  have hκ1 : log 2 ≤ κ := by
    have : 0 ≤ 2 * (q : ℝ) * log (2 / θ) := by
      have : 0 ≤ log (2 / θ) := by linarith
      positivity
    linarith
  have hκ0 : 0 < κ := by linarith
  have hsub : ∀ S' ⊆ S, ∑ i ∈ S', t i * log (1 / t i) ≤ Q * log (S'.card + 1) := fun S' hS' => by
    have := large_le (θ := θ) hA hM (fun i hi => hS i (hS' hi)) (fun i hi => ht i (hS' hi))
      (fun i hi => ht2 i (hS' hi)) (fun i hi => htA i (hS' hi))
    rw [hQ, div_mul_eq_mul_div, le_div_iff₀ hθ]; linarith
  -- small sizes
  have hsmall : ∑ i ∈ S.filter (fun i => t i ≤ exp (-κ) / 2), t i ≤ 64 * Q := by
    have h0 : exp (-κ) ≤ 1 / 2 := by
      calc _ ≤ exp (-log 2) := exp_le_exp.2 (by linarith)
        _ = _ := by rw [exp_neg, exp_log (by norm_num)]; norm_num
    have h1 := small_le (S := S.filter fun i => t i ≤ exp (-κ) / 2) hq hA hM hθ hθ1
      (fun i hi => hS i (mem_filter.1 hi).1) (fun i hi => ht i (mem_filter.1 hi).1)
      (fun i hi => htA i (mem_filter.1 hi).1) (exp_pos (-κ)) h0 (fun i hi => (mem_filter.1 hi).2)
    obtain ⟨m', hm'⟩ : ∃ m' : ℝ, m' = ∑ i ∈ S.filter (fun i => t i ≤ exp (-κ) / 2), t i := ⟨_, rfl⟩
    rw [← hm'] at h1 ⊢
    have hm1 : m' ≤ m := by
      rw [hm, hm']; exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => (ht i hi).le
    have hm2 : 0 ≤ m' := by rw [hm']; exact sum_nonneg fun i hi => (ht i (mem_filter.1 hi).1).le
    have h2 : log (1 / exp (-κ)) = κ := by rw [one_div, log_inv, log_exp, neg_neg]
    have h3 : log (2 * (2 * m' + 1) * (2 / θ) ^ (2 * q) / exp (-κ)) ≤ 2 * κ := by
      calc _ ≤ log (2 * (2 * m + 1) * (2 / θ) ^ (2 * q) / exp (-κ)) := by
            refine log_le_log (by positivity) ?_
            gcongr
        _ = 2 * κ := by
            rw [log_div (by positivity) (exp_pos _).ne', log_mul (by positivity) (by positivity),
              log_mul (by norm_num) (by positivity), log_pow, log_exp, hκ]
            push_cast; ring
    rw [h2] at h1
    have h4 : κ * (θ / 32 * m') ≤ κ * (2 * q) := by
      refine h1.trans ?_
      calc _ ≤ (q : ℝ) * (2 * κ) := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = _ := by ring
    have h5 := le_of_mul_le_mul_left h4 hκ0
    rw [hQ, ← mul_div_assoc, le_div_iff₀ hθ]; linarith
  -- large sizes
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℕ, κ + log 2 ≤ 2 ^ R * log 2 ∧ (R : ℝ) ≤ log (κ / log 2 + 1) / log 2 + 1 := by
    have h1 : 0 ≤ log (κ / log 2 + 1) := log_nonneg (by
      have : 0 ≤ κ / log 2 := by positivity
      linarith)
    refine ⟨⌈log (κ / log 2 + 1) / log 2⌉₊, ?_, (Nat.ceil_lt_add_one (by positivity)).le⟩
    have h2 : κ / log 2 + 1 ≤ 2 ^ ⌈log (κ / log 2 + 1) / log 2⌉₊ := by
      have h3 := Nat.le_ceil (log (κ / log 2 + 1) / log 2)
      rw [div_le_iff₀ (by linarith)] at h3
      have h4 : (0 : ℝ) < κ / log 2 + 1 := by positivity
      exact (log_le_log_iff h4 (by positivity)).1 (by rw [log_pow]; exact h3)
    have h5 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ log 2 by linarith)
    have h6 : (κ / log 2 + 1) * log 2 = κ + log 2 := by field_simp
    linarith
  have hlarge : ∑ i ∈ S.filter (fun i => ¬ t i ≤ exp (-κ) / 2), t i ≤
      Q * (2 * R + 2 * (log (m + 1) / log 2)) := by
    have h1 := groups_le hQ0 ht ht2 hm.ge hsub R
    have h2 : S.filter (fun i => ¬ t i ≤ exp (-κ) / 2) ⊆ S.filter (fun i => log (1 / t i) < 2 ^ R * log 2) := by
      intro i hi
      obtain ⟨h3, h4⟩ := mem_filter.1 hi
      refine mem_filter.2 ⟨h3, lt_of_lt_of_le ?_ hR1⟩
      have h5 := log_lt_log (by positivity) (not_le.1 h4)
      rw [log_div (exp_pos _).ne' (by norm_num), log_exp] at h5
      rw [one_div, log_inv]; linarith
    refine (sum_le_sum_of_subset_of_nonneg h2 fun i hi _ => (ht i (mem_filter.1 hi).1).le).trans (h1.trans ?_)
    have h3 : 0 ≤ (1 / 2 : ℝ) ^ R * (log (m + 1) / log 2) := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hQ0.le
    linarith
  have hsplit : m ≤ 64 * Q + Q * (2 * R + 2 * (log (m + 1) / log 2)) := by
    have := sum_filter_add_sum_filter_not S (fun i => t i ≤ exp (-κ) / 2) t
    rw [← hm] at this; linarith
  -- the number of groups
  have hinv : 1 / log 2 ≤ 3 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : log (κ / log 2 + 1) ≤ 3 * 0.6931471808 + log Q + log (m + 1) := by
    have h2 : κ / log 2 + 1 ≤ 8 * Q * (m + 1) := by
      have h3 : log (2 * m + 1) ≤ 2 * m := by
        have := log_le_sub_one_of_pos (show 0 < 2 * m + 1 by linarith); linarith
      have h4 : log (2 / θ) ≤ 2 / θ - 1 := log_le_sub_one_of_pos (by positivity)
      have h5 : 2 * q * log (2 / θ) ≤ 4 * Q - 2 * q := by
        calc _ ≤ 2 * (q : ℝ) * (2 / θ - 1) := mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = _ := by rw [hQ]; ring
      have h6 : κ / log 2 ≤ 1 + 3 / 2 * (2 * m + 4 * Q - 2) := by
        have : κ / log 2 = 1 + (log (2 * m + 1) + 2 * q * log (2 / θ)) * (1 / log 2) := by
          rw [hκ]; field_simp; ring
        rw [this]
        have h7 : 0 ≤ log (2 * m + 1) + 2 * q * log (2 / θ) := by
          have : 0 ≤ log (2 / θ) := by linarith
          positivity
        have h8 : log (2 * m + 1) + 2 * q * log (2 / θ) ≤ 2 * m + 4 * Q - 2 := by linarith
        have h9 : 0 < 1 / log 2 := by positivity
        nlinarith
      nlinarith [mul_nonneg hm0 (show 0 ≤ Q - 1 by linarith)]
    have h3 : (0 : ℝ) < κ / log 2 + 1 := by positivity
    refine (log_le_log h3 h2).trans ?_
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) hQ0.ne',
      show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    push_cast; linarith
  have hlQ : 0 ≤ log Q := log_nonneg hQ1
  have h2 : (R : ℝ) ≤ 5 + 3 / 2 * (log Q + log (m + 1)) := by
    have h3 : log (κ / log 2 + 1) / log 2 ≤ (3 * 0.6931471808 + log Q + log (m + 1)) * (3 / 2) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul h1 hinv (by positivity) (by positivity)
    linarith
  have h3 : log (m + 1) / log 2 ≤ 3 / 2 * log (m + 1) := by
    rw [div_eq_mul_one_div]; nlinarith
  have h4 : m ≤ Q * (74 + 3 * log Q + 6 * log (m + 1)) := by
    refine hsplit.trans ?_
    have : Q * (2 * R + 2 * (log (m + 1) / log 2)) ≤ Q * (10 + 3 * log Q + 6 * log (m + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hQ0.le
    linarith
  have h5 := solve_le hQ1 hm0 (by norm_num) h4
  have h6 : log Q ≤ log (q + 1) + log (2 / θ) := by
    rw [← log_mul (by positivity) (by positivity)]
    refine log_le_log hQ0 ?_
    rw [hQ, div_eq_mul_inv, div_eq_mul_inv]
    have : 0 < θ⁻¹ := by positivity
    nlinarith
  have h7 : log 2 ≤ log ((q : ℝ) + 1) := log_le_log (by norm_num) (by linarith)
  rw [← hm, ← hQ]
  calc m ≤ Q * (2 * 74 + 20 + 15 * log Q) := h5
    _ ≤ Q * (140 * (log (q + 1) + log (2 / θ))) := mul_le_mul_of_nonneg_left (by linarith) hQ0.le
    _ = _ := by ring

end UCL
