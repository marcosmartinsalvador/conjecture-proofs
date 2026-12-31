import conjectures.two_round_sorting.Cut

/-!
The numbers for the lower bound. `X` stands for `√(n log n)`.
-/

namespace TwoRound

open Real

/-- A small loss in each of `s` steps leaves enough. -/
lemma loss {n : ℕ} (hn : 256 ≤ n) {q s Δ : ℕ} (hq : (n : ℝ) / 16 ≤ q) (hq0 : 0 < q)
    (hs : (s : ℝ) ≤ √(n * log n) / 16) (hΔ : (Δ : ℝ) ≤ √(n * log n) / 16) :
    s * q ^ s ≤ q * (q - Δ) ^ s := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set L := log n with hL
  have hL0 : 0 < L := log_pos (by linarith)
  set X := √(n * L) with hX
  have hX2 : X ^ 2 = n * L := sq_sqrt (by positivity)
  have hX0 : 0 < X := sqrt_pos.mpr (by positivity)
  have hLn : L ≤ n / 4 := by
    have h1 : log (n / 16) ≤ n / 16 - 1 := log_le_sub_one_of_pos (by positivity)
    have h2 : log (n / 16) = L - log 16 := log_div (by positivity) (by norm_num)
    have h3 : log 16 = 4 * log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
    have := log_two_lt_d9
    linarith
  have hδ : X / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hX2]; nlinarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hΔq : (Δ : ℝ) / q ≤ X / n := by
    rw [div_le_div_iff₀ hq' hn0]
    nlinarith
  have hΔle : Δ ≤ q := by
    have : (Δ : ℝ) / q ≤ 1 := by linarith
    rw [div_le_one hq'] at this
    exact_mod_cast this
  -- one step
  have h1 : exp (-(2 * (X / n))) ≤ 1 - (Δ : ℝ) / q := by
    refine le_trans ?_ (show 1 - X / n ≤ 1 - (Δ : ℝ) / q by linarith)
    have a0 : 0 < 1 - X / n := by linarith
    have a1 : 0 ≤ X / n := by positivity
    rw [← le_log_iff_exp_le a0]
    have a2 := one_sub_inv_le_log_of_pos a0
    refine le_trans ?_ a2
    have a3 : (1 - X / n)⁻¹ ≤ 1 + 2 * (X / n) := by
      rw [inv_le_iff_one_le_mul₀ a0]
      nlinarith
    linarith
  have h2 : exp (-(L / 8)) ≤ (1 - (Δ : ℝ) / q) ^ s := by
    calc exp (-(L / 8)) ≤ exp (-(2 * (X / n))) ^ s := by
          rw [← exp_nat_mul, exp_le_exp]
          have a1 : (s : ℝ) * (X / n) ≤ L / 16 := by
            calc (s : ℝ) * (X / n) ≤ X / 16 * (X / n) := mul_le_mul_of_nonneg_right hs (by positivity)
              _ = X ^ 2 / (16 * n) := by ring
              _ = L / 16 := by rw [hX2]; field_simp
          linarith
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h1 s
  have h3 : (s : ℝ) / q ≤ exp (-(L / 8)) := by
    have a1 : (s : ℝ) / q ≤ X / n := by
      rw [div_le_div_iff₀ hq' hn0]; nlinarith
    refine a1.trans ?_
    refine abs_le_of_sq_le_sq' ?_ (exp_pos _).le |>.2
    have a2 : (n : ℝ) = exp L := (exp_log hn0).symm
    have a3 : (X / n) ^ 2 = L * exp (-L) := by
      rw [div_pow, hX2, exp_neg, ← a2]; field_simp
    rw [a3, ← exp_nat_mul]
    have a4 : L ≤ exp (3 * L / 4) := by
      have := quadratic_le_exp_of_nonneg (show 0 ≤ 3 * L / 4 by positivity)
      nlinarith [sq_nonneg (L - 1)]
    calc L * exp (-L) ≤ exp (3 * L / 4) * exp (-L) := mul_le_mul_of_nonneg_right a4 (exp_pos _).le
      _ = exp (((2 : ℕ) : ℝ) * -(L / 8)) := by rw [← exp_add]; congr 1; push_cast; ring
  have h4 : (s : ℝ) * q ^ s ≤ q * ((q : ℝ) - Δ) ^ s := by
    have a1 := h3.trans h2
    have a2 : (q : ℝ) - Δ = q * (1 - (Δ : ℝ) / q) := by field_simp
    rw [a2, mul_pow]
    rw [div_le_iff₀ hq'] at a1
    calc (s : ℝ) * q ^ s ≤ ((1 - (Δ : ℝ) / q) ^ s * q) * q ^ s := mul_le_mul_of_nonneg_right a1 (by positivity)
      _ = _ := by ring
  have h5 : ((q - Δ : ℕ) : ℝ) = (q : ℝ) - Δ := by push_cast [hΔle]; ring
  rw [← h5] at h4
  exact_mod_cast h4

/-- There is at least one question. -/
lemma one_le {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (h : SortsInTwoRounds n m) : 1 ≤ m := by
  obtain ⟨G, H, h1, h2, h3⟩ := h
  by_contra hcon
  have h4 : ∀ σ, G.edgeSet.ncard = 0 ∧ (H σ).edgeSet.ncard = 0 := by
    intro σ
    have a1 := h3 σ
    have a2 : ((G.edgeSet.ncard + (H σ).edgeSet.ncard : ℕ) : ℝ) < 1 := by push_cast; linarith
    have a3 : G.edgeSet.ncard + (H σ).edgeSet.ncard < 1 := by exact_mod_cast a2
    omega
  have h5 : ∀ K : SimpleGraph (Fin n), K.edgeSet.ncard = 0 → ∀ x y, ¬ K.Adj x y := by
    intro K hK x y hxy
    rw [Set.ncard_eq_zero (Set.toFinite _)] at hK
    have : s(x, y) ∈ K.edgeSet := hxy
    rw [hK] at this; exact this
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have h6 := h2 1 (Equiv.swap a b) (fun x y hxy => absurd hxy (h5 _ (h4 1).1 x y))
    (fun x y hxy => absurd hxy (h5 _ (h4 1).2 x y))
  have h7 := congrArg (fun σ : Equiv.Perm (Fin n) => σ a) h6
  simp [a, b] at h7

/-- The lower bound for large `n`. -/
lemma lower_big {n : ℕ} (hn : 256 ≤ n) {m : ℝ} (h : SortsInTwoRounds n m) :
    1 / 1024 * (n * √(n * log n)) ≤ m := by
  obtain ⟨G, H, h1, h2, h3⟩ := h
  by_contra hcon
  push Not at hcon
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hL1 : 1 ≤ log n := by
    rw [le_log_iff_exp_le hn0]
    have := exp_one_lt_d9; linarith
  set X := √(n * log n) with hX
  have hX2 : X ^ 2 = n * log n := sq_sqrt (by positivity)
  have hXn : X ≤ n := by
    refine abs_le_of_sq_le_sq' ?_ hn0.le |>.2
    rw [hX2, sq]
    exact mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hn0).trans (by linarith)) hn0.le
  have hX37 : 32 ≤ X := by
    have a1 : (4 : ℝ) ≤ log n := by
      rw [le_log_iff_exp_le hn0]
      have a2 : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      have a3 := exp_one_lt_d9
      have a4 : exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ (exp_pos _).le a3.le 4
      rw [a2]; refine a4.trans (le_trans (by norm_num) hn')
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [hX2]; nlinarith
  -- the numbers
  set q := n / 8 with hq
  have hq1 : (n : ℝ) / 16 ≤ q := by
    have : n ≤ 16 * q := by omega
    have : (n : ℝ) ≤ 16 * q := by exact_mod_cast this
    linarith
  have hq2 : 8 * q ≤ n := by omega
  have hq0 : 0 < q := by omega
  set s := ⌊X / 16⌋₊ with hs
  have hs1 : (s : ℝ) ≤ X / 16 := Nat.floor_le (by positivity)
  have hs2 : X / 32 ≤ s := by
    have := Nat.lt_floor_add_one (X / 16); rw [← hs] at this; linarith
  have hs0 : 0 < s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  have hsq : s ≤ q := by
    have : (s : ℝ) ≤ q := by linarith
    exact_mod_cast this
  set Δ := ⌈X / 32⌉₊ with hΔ
  have hΔ1 : X / 32 ≤ Δ := Nat.le_ceil _
  have hΔ2 : (Δ : ℝ) ≤ X / 16 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ X / 32 by positivity); rw [← hΔ] at this; linarith
  have he : 2 * G.edgeSet.ncard ≤ Δ * q := by
    have a1 := h3 1
    have a2 : (G.edgeSet.ncard : ℝ) ≤ 1 / 1024 * (n * X) := by
      have : (0 : ℝ) ≤ ((H 1).edgeSet.ncard : ℝ) := by positivity
      linarith
    have a3 : X / 32 * (n / 16) ≤ (Δ : ℝ) * q := mul_le_mul hΔ1 hq1 (by positivity) (by positivity)
    have a4 : ((2 * G.edgeSet.ncard : ℕ) : ℝ) ≤ ((Δ * q : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast a4
  set k := n / (4 * s) with hk
  have hk1 : 4 * s * k ≤ n := Nat.mul_div_le _ _
  have hk2 : n < 4 * s * (k + 1) := by
    have := Nat.lt_mul_div_succ n (show 0 < 4 * s by omega); simpa using this
  obtain ⟨σ, hσ⟩ := lower_comb h1 h2 Δ q s k hq0 hsq he (loss hn hq1 hq0 hs1 hΔ2) (by
    have : 2 * s * k * 2 = 4 * s * k := by ring
    omega)
  have h4 := h3 σ
  have h5 : ((k * s ^ 2 : ℕ) : ℝ) ≤ (H σ).edgeSet.ncard := by exact_mod_cast hσ
  have hk0 : 1 ≤ k := by
    rw [hk, Nat.one_le_div_iff (by omega)]; omega
  have h6 : (n : ℝ) ≤ 8 * s * k := by
    have : n ≤ 8 * s * k := by nlinarith
    exact_mod_cast this
  have h7 : (n : ℝ) * (X / 32) ≤ 8 * (k * s ^ 2) := by
    calc (n : ℝ) * (X / 32) ≤ (8 * s * k) * s := mul_le_mul h6 hs2 (by positivity) (by positivity)
      _ = _ := by ring
  push_cast at h5
  have : (0 : ℝ) ≤ G.edgeSet.ncard := by positivity
  nlinarith [mul_pos hn0 (show 0 < X by linarith)]

lemma size_eq {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ^ (3 / 2 : ℝ) * √(log n) = n * √(n * log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [sqrt_mul hn0.le, ← mul_assoc]
  congr 1
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hn0, rpow_one, sqrt_eq_rpow]

/-- The lower bound. -/
theorem lower {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (h : SortsInTwoRounds n m) :
    1 / 65536 * ((n : ℝ) ^ (3 / 2 : ℝ) * √(log n)) ≤ m := by
  rw [size_eq hn]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rcases le_or_gt 256 n with h1 | h1
  · have := lower_big h1 h
    have : 0 ≤ (n : ℝ) * √(n * log n) := by positivity
    linarith
  · have h2 := one_le hn h
    have h3 : (n : ℝ) ≤ 256 := by exact_mod_cast h1.le
    have h4 : √(n * log n) ≤ n := by
      rw [sqrt_le_left hn0.le, sq]
      exact mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hn0).trans (by linarith)) hn0.le
    have h5 : (n : ℝ) * √(n * log n) ≤ 256 * 256 :=
      mul_le_mul h3 (h4.trans h3) (sqrt_nonneg _) (by norm_num)
    linarith

end TwoRound
