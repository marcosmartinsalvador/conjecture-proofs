import conjectures.ethernet_backoff_stability.Arrive

/-! Foster's argument and the choice of the constants. -/

namespace EthernetBackoff

variable {n : ℕ}

theorem noReturn_succ (p : ℝ) (t : ℕ) (x : State n) :
    noReturn p (t + 1) x = next p (fun y => if y = 0 then 0 else noReturn p t y) x := rfl

theorem noReturn_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (t : ℕ) (x : State n) :
    0 ≤ noReturn p t x := by
  induction t generalizing x with
  | zero => simp [noReturn]
  | succ t ih =>
    refine Finset.sum_nonneg fun Z _ => mul_nonneg (pick_nonneg (fun _ => h0) (fun _ => h1) Z) ?_
    refine Finset.sum_nonneg fun S _ => mul_nonneg (pick_nonneg (send_nonneg _) (send_le _) S) ?_
    split_ifs
    · exact le_rfl
    · exact ih _

/-- the mean return time, cut off at `T` -/
noncomputable def cut (p : ℝ) (T : ℕ) (x : State n) : ℝ := ∑ t ∈ Finset.range T, noReturn p t x

theorem next_sum (p : ℝ) (s : Finset ℕ) (f : ℕ → State n → ℝ) (x : State n) :
    next p (fun y => ∑ t ∈ s, f t y) x = ∑ t ∈ s, next p (f t) x := by
  unfold next; simp only [EP_sum]

theorem cut_succ (p : ℝ) (T : ℕ) (x : State n) :
    cut p (T + 1) x = 1 + next p (fun y => if y = 0 then 0 else cut p T y) x := by
  unfold cut
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  simp only [noReturn_succ]
  rw [← next_sum]
  congr 1; funext y
  split_ifs <;> simp

theorem next_mul (p c : ℝ) (f : State n → ℝ) (x : State n) :
    next p (fun y => c * f y) x = c * next p f x := by
  unfold next; simp only [EP_mul]

/-- Foster: if the potential falls by `1/4` from every state but the empty one, the return time is finite -/
theorem stable_of_drift {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {V : State n → ℝ} (hV : ∀ x, 0 ≤ V x)
    (hd : ∀ x, Good x → x ≠ 0 → next p V x ≤ V x - 1 / 4) :
    Summable fun t => noReturn p t (0 : State n) := by
  have key : ∀ T (x : State n), Good x → (if x = 0 then 0 else cut p T x) ≤ 4 * V x := by
    intro T
    induction T with
    | zero => intro x _; simp only [cut, Finset.range_zero, Finset.sum_empty, ite_self]; linarith [hV x]
    | succ T ih =>
      intro x hx
      split_ifs with h
      · linarith [hV x]
      · rw [cut_succ]
        have := next_mono h0 h1 hx ih
        rw [next_mul] at this
        linarith [hd x hx h]
  refine summable_of_sum_range_le (c := 1 + 4 * next p V (0 : State n))
    (fun t => noReturn_nonneg h0 h1 t 0) fun T => ?_
  have hmono : cut p T (0 : State n) ≤ cut p (T + 1) (0 : State n) := by
    unfold cut; rw [Finset.sum_range_succ]; linarith [noReturn_nonneg h0 h1 T (0 : State n)]
  refine hmono.trans ?_
  rw [cut_succ]
  have := next_mono h0 h1 good_zero (key T)
  rw [next_mul] at this
  linarith

/-- the drift with a cut-off `k`, for a load of at most `1 / (24 k + 18)` -/
theorem stable_of_le {k : ℕ} (hn : 1 ≤ n) (hk : 8 * (n : ℝ) ≤ 2 ^ k) {lam : ℝ} (hl : 0 ≤ lam)
    (h : lam * (24 * k + 18) ≤ 1) : Stable n lam := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlk : 0 ≤ lam * k := mul_nonneg hl hk0
  have hl1 : lam ≤ 1 := by nlinarith
  have hp0 : 0 ≤ lam / n := by positivity
  have hple : lam / n ≤ lam := div_le_self hl hn1
  have hnp : n * (lam / n) = lam := by field_simp
  refine stable_of_drift hp0 (hple.trans hl1) (V := W k) (W_nonneg k) fun x hx h0 => ?_
  have hA := one_le_totA hx h0
  have d := next_W hk hp0 (hple.trans hl1) hx
  set A := tot gA x
  have e1 : (2 * (n : ℝ) * (k + 1) + 1) * (lam / n * A) = (2 * (k + 1) * lam + lam / n) * A := by
    have : (2 * (n : ℝ) * (k + 1) + 1) * (lam / n * A)
        = (2 * (k + 1) * (n * (lam / n)) + lam / n) * A := by ring
    rw [this, hnp]
  rw [e1, hnp] at d
  have hA0 : 0 ≤ A := by linarith
  have a1 : (lam / n) * A ≤ lam * A := mul_le_mul_of_nonneg_right hple hA0
  have a2 : lam ≤ lam * A := by nlinarith
  have a3 : lam * k ≤ lam * k * A := by nlinarith
  have a4 : lam * lam ≤ lam := by nlinarith
  have a5 : lam * k * lam ≤ lam * k := by nlinarith
  have a6 : lam * (24 * k + 18) * A ≤ 1 * A := mul_le_mul_of_nonneg_right h hA0
  nlinarith

end EthernetBackoff

open EthernetBackoff in
theorem result : Claim := by
  intro n hn lam hl h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : Real.log 2 ≤ Real.log (n + 1) := Real.log_le_log (by norm_num) (by linarith)
  have h2 := Real.log_two_gt_d9
  have hLpos : 0 < Real.log (n + 1) := by linarith
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 8 * n ≤ 2 ^ k ∧ 2 ^ k < 16 * n := by
    refine ⟨Nat.clog 2 (8 * n), Nat.le_pow_clog (by norm_num) _, ?_⟩
    have := Nat.pow_pred_clog_lt_self 2 (show 1 < 8 * n by omega)
    have h1 : 0 < Nat.clog 2 (8 * n) := Nat.clog_pos (by norm_num) (by omega)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
    rw [hm] at this ⊢
    simp only [Nat.pred_succ] at this
    rw [pow_succ]; omega
  refine stable_of_le hn (k := k) (by exact_mod_cast hk1) hl ?_
  have hk3 : (k : ℝ) * Real.log 2 ≤ 4 * Real.log 2 + Real.log (n + 1) := by
    have : (2 : ℝ) ^ k ≤ 2 ^ 4 * (n + 1) := by
      have : ((2 ^ k : ℕ) : ℝ) < ((16 * n : ℕ) : ℝ) := by exact_mod_cast hk2
      push_cast at this; linarith
    have := Real.log_le_log (by positivity) this
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at this
    exact_mod_cast this
  have hbound : (24 * (k : ℝ) + 18) ≤ 200 * Real.log (n + 1) := by
    nlinarith
  rw [le_div_iff₀ (by positivity)] at h
  calc lam * (24 * k + 18) ≤ lam * (200 * Real.log (n + 1)) := mul_le_mul_of_nonneg_left hbound hl
    _ ≤ 1 := h
