import conjectures.stanley_lmn_scd.Ratio

/-!
# Growth rates of the whole near its top levels
-/

namespace StanleyLmn

open Finset

/-- small levels are counted by binomial coefficients -/
theorem Q_choose (v : ℕ) : ∀ f s : ℕ, s ≤ v → Q v (f + 1) s = ((s + f).choose f : ℝ) := by
  intro f
  induction f with
  | zero => intro s hs; rw [Q_one, ite_eq_left (by omega)]; simp
  | succ f ih =>
    intro s
    induction s with
    | zero =>
      intro _
      rw [Q_succ, sum_eq_single_of_mem 0 (by simp) (fun j _ hj => Q_neg _ _ (by omega))]
      have := ih 0 (by omega)
      simpa using this
    | succ s ihs =>
      intro hs
      have h1 := Q_diff v (f + 1) s
      rw [Q_neg v (f + 1) (s := (s : ℤ) - v) (by omega), ihs (by omega)] at h1
      have h2 := ih (s + 1) hs
      push_cast at h2 ⊢
      rw [h2] at h1
      have h3 : (s + 1 + (f + 1)).choose (f + 1) = (s + 1 + f).choose f + (s + (f + 1)).choose (f + 1) := by
        have : s + 1 + (f + 1) = (s + 1 + f) + 1 := by ring
        rw [this, Nat.choose_succ_succ]; congr 2; ring
      rw [h3]; push_cast; linarith

theorem lip_k_sum (f : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ C > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k k' : ℤ, k ≤ k' →
    ε * v ≤ k → (k' : ℝ) ≤ (f + 3 - ε) * v →
    |gg v (f + 3) k - gg v (f + 3) k'| ≤ ((k' : ℝ) - k) * (C / (v : ℝ) ^ 2) := by
  obtain ⟨C, hC, v0, H⟩ := lip_k f ε hε
  refine ⟨C, hC, v0, fun v hv k k' hk h1 h2 => ?_⟩
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk)
  have hdR : (k' : ℝ) = k + d := by
    have : k' = k + d := by omega
    rw [this]; push_cast; ring
  have h := dist_le_Ico_sum_of_dist_le (f := fun i : ℕ => gg v (f + 3) (k + i)) (Nat.zero_le d)
    (d := fun _ => C / (v : ℝ) ^ 2) (by
      intro i _ hi2
      rw [Real.dist_eq]
      have a2 : (i : ℝ) + 1 ≤ d := by exact_mod_cast hi2
      have a3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have := H v hv (k + i) (by push_cast; linarith) (by push_cast; linarith)
      have e : k + ((i + 1 : ℕ) : ℤ) = k + i + 1 := by push_cast; ring
      rw [e]; exact this)
  rw [Real.dist_eq, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero] at h
  have e : k + (d : ℤ) = k' := by omega
  rw [e] at h
  simp only [Nat.cast_zero, add_zero] at h
  rw [hdR]
  convert h using 2; ring

theorem gg_at (f n : ℕ) (hn : 1 ≤ n) (hnf : 15 * f ≤ n) (hf : 4 ≤ f) :
    n * gg n (f + 1) (f * n) ≤ -(15 / 4) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h1 : Q (n' + 1) (f + 1) (f * (n' + 1 : ℕ)) = ((n' + 1 + f).choose f : ℝ) := by
    rw [← Q_choose (n' + 1) f (n' + 1) le_rfl, ← Q_symm]; congr 1; push_cast; ring
  have h2 : Q (n' + 1) (f + 1) (f * (n' + 1 : ℕ) + 1) = ((n' + f).choose f : ℝ) := by
    rw [← Q_choose (n' + 1) f n' (by omega), ← Q_symm]; congr 1; push_cast; ring
  have h3 : (n' + 1 + f).choose f * (n' + 1) = (n' + f).choose f * (n' + 1 + f) := by
    have a := Nat.add_one_mul_choose_eq (n' + f) n'
    have b : (n' + f).choose n' = (n' + f).choose f := by
      rw [← Nat.choose_symm_add]
    have c : (n' + f).succ.choose n'.succ = (n' + 1 + f).choose f := by
      have : (n' + f).succ = n' + 1 + f := by omega
      rw [this, ← Nat.choose_symm_add]
    rw [b, c] at a
    have d : n' + f + 1 = n' + 1 + f := by omega
    rw [d] at a
    linarith
  have h3' : ((n' + 1 + f).choose f : ℝ) * (n' + 1) = (n' + f).choose f * (n' + 1 + f) := by
    exact_mod_cast h3
  have h4 : (0 : ℝ) < (n' + 1 + f).choose f := by exact_mod_cast Nat.choose_pos (by omega)
  have hnf' : 15 * (f : ℝ) ≤ n' + 1 := by exact_mod_cast hnf
  have hf' : (4 : ℝ) ≤ f := by exact_mod_cast hf
  have h5 : ((n' + f).choose f : ℝ) / (n' + 1 + f).choose f = (n' + 1) / (n' + 1 + f) := by
    rw [div_eq_div_iff h4.ne' (by positivity)]; linarith
  unfold gg
  rw [h1, h2, h5]
  push_cast
  have h6 : ((n' : ℝ) + 1) * ((n' + 1) / (n' + 1 + f) - 1) = -(f * (n' + 1) / (n' + 1 + f)) := by
    field_simp; ring
  rw [h6, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  nlinarith

theorem top_gg (f : ℕ) (hf : 2 ≤ f) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℤ,
    (f + 2 - κ) * n ≤ k → (k : ℝ) ≤ (f + 2) * n → n * gg n (f + 3) k ≤ -(7 / 2) := by
  obtain ⟨C, hC, n1, H⟩ := lip_k_sum f (1 / 2) (by norm_num)
  have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  refine ⟨min (1 / 2) (1 / (4 * C)), by positivity, min_le_left _ _, max n1 (15 * (f + 2)), ?_⟩
  intro n hn k h1 h2
  have m1 : n1 ≤ n := le_trans (le_max_left _ _) hn
  have m2 : 15 * (f + 2) ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set κ := min (1 / 2 : ℝ) (1 / (4 * C)) with hκ
  have k1 : κ ≤ 1 / 2 := min_le_left _ _
  have k2 : κ * (4 * C) ≤ 1 := by
    have : κ ≤ 1 / (4 * C) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have h3 : k ≤ ((f + 2 : ℕ) : ℤ) * n := by
    have : (k : ℝ) ≤ (((f + 2 : ℕ) : ℤ) * (n : ℤ) : ℤ) := by push_cast; exact h2
    exact_mod_cast this
  have t0 : κ * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right k1 hnR.le
  have t1 : 0 ≤ (f : ℝ) * n := by positivity
  have h4 := H n m1 k (((f + 2 : ℕ) : ℤ) * n) h3 (by linarith) (by push_cast; linarith)
  have h5 := gg_at (f + 2) n (by omega) m2 (by omega)
  have h6 : ((((f + 2 : ℕ) : ℤ) * (n : ℤ) : ℤ) - (k : ℝ)) * (C / (n : ℝ) ^ 2) ≤ 1 / 4 / n := by
    calc _ ≤ κ * n * (C / (n : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast; linarith
      _ = κ * (4 * C) / 4 / n := by field_simp
      _ ≤ _ := by gcongr
  have h7 := (abs_le.1 (h4.trans h6)).2
  have h8 := mul_le_mul_of_nonneg_left h7 hnR.le
  have h9 : (n : ℝ) * (1 / 4 / n) = 1 / 4 := by field_simp
  rw [h9, mul_sub] at h8
  have e : ((f + 2 : ℕ) : ℤ) * (n : ℤ) = (((f + 2 : ℕ) : ℕ) : ℤ) * n := rfl
  linarith

theorem neg_gg (f : ℕ) (hf : 2 ≤ f) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ℤ,
    (f + 3 - 9 / 4 : ℝ) * n ≤ k → (k : ℝ) ≤ (f + 2) * n → n * gg n (f + 3) k ≤ -c := by
  obtain ⟨c0, hc0, n1, H⟩ := strictLC2 (f + 1) (1 / 2) (by norm_num)
  have hf0 : (2 : ℝ) ≤ f := by exact_mod_cast hf
  refine ⟨c0 / 2 / (2 * (2 ^ (f + 2)) ^ 2), by positivity, max n1 2, ?_⟩
  intro n hn k h1 h2
  have m1 : n1 ≤ n := le_trans (le_max_left _ _) hn
  have m2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast m2
  have hfn : 2 * (n : ℝ) ≤ f * n := mul_le_mul_of_nonneg_right hf0 (by linarith)
  have h3 : ((f + 3 : ℕ) : ℤ) * n - k ≤ k := by
    have : (((f + 3 : ℕ) : ℤ) * n - k : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  have h4 := H n m1 (((f + 3 : ℕ) : ℤ) * n - k) k h3 (by push_cast; linarith) (by push_cast; linarith)
  have e1 : ((f + 3 : ℕ) : ℤ) * n - k - 1 = ((f + 3 : ℕ) : ℤ) * n - (k + 1) := by ring
  have e2 : f + 1 + 2 = f + 3 := by ring
  rw [e1, e2, Q_symm, Q_symm] at h4
  have hk0 : 0 ≤ k := by
    have : (0 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hk1 : k ≤ ((f + 3 : ℕ) : ℤ) * n := by
    have : (k : ℝ) ≤ (((f + 3 : ℕ) : ℤ) * (n : ℤ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  set X := Q n (f + 3) k with hX
  set Y := Q n (f + 3) (k + 1) with hY
  have pX : 0 < X := Q_pos _ _ hk0 hk1
  have pY : 0 ≤ Y := Q_nonneg _ _ _
  have h5 : c0 / 2 * (n : ℝ) ^ (2 * f + 3) ≤ X * X - Y * Y := by
    refine le_trans ?_ h4
    push_cast
    have : (1 : ℝ) / 2 * n ≤ (k : ℝ) + 1 - ((f + 3) * n - k) := by linarith
    calc c0 / 2 * (n : ℝ) ^ (2 * f + 3) = c0 * (1 / 2 * n) * (n : ℝ) ^ (2 * (f + 1)) := by ring
      _ ≤ _ := by gcongr
  have hp : 0 < c0 / 2 * (n : ℝ) ^ (2 * f + 3) := by positivity
  have hYX : Y ≤ X := by nlinarith
  have hXM : X ≤ 2 ^ (f + 2) * (n : ℝ) ^ (f + 2) := Q_le2 n (f + 2) k (by omega)
  have h6 : gg n (f + 3) k = -((X * X - Y * Y) / (X * (X + Y))) := by
    unfold gg; rw [← hX, ← hY]; field_simp; ring
  have h7 : c0 / 2 / (2 * (2 ^ (f + 2)) ^ 2) / n ≤ (X * X - Y * Y) / (X * (X + Y)) := by
    rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : X * (X + Y) ≤ 2 * (2 ^ (f + 2) * (n : ℝ) ^ (f + 2)) ^ 2 := by nlinarith
    calc c0 * (X * (X + Y)) ≤ c0 * (2 * (2 ^ (f + 2) * (n : ℝ) ^ (f + 2)) ^ 2) := by gcongr
      _ = c0 / 2 * (n : ℝ) ^ (2 * f + 3) * (2 * (2 * (2 ^ (f + 2)) ^ 2 * n)) := by ring
      _ ≤ _ := by gcongr
  rw [h6]
  have h8 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ n by linarith)
  have h9 : (n : ℝ) * (c0 / 2 / (2 * (2 ^ (f + 2)) ^ 2) / n) = c0 / 2 / (2 * (2 ^ (f + 2)) ^ 2) := by
    field_simp
  linarith

end StanleyLmn
