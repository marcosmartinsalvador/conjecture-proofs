import conjectures.queue_by_stack.Ent6
import conjectures.queue_by_stack.S3Lim

/-!
# Section 3, second line of (3): recovery at `V`

`‖f - E_V f‖² ≤ 2 ε² + 8 ln 2 · H(X_k | V)` where `ε = 2π 2^r / 2^k` is the cost of
truncating `f = chi r` to the first `k` bits; with `k = a + 3L²` and inequality (4)
(`u = 3L²`, `v = L⁴`) the average tends to zero. Hence `R3b`.
-/

namespace QueueByStack.Analysis

open Finset Ent1 Ent2 Ent3 Ent4 Ent5 Ent6 S3Avg S3Lim

noncomputable section

namespace S3b

variable {m : ℕ}

/-- A phase has modulus one. -/
theorem norm_phase (k n : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (2 ^ k : ℂ))‖ = 1 := by
  have : 2 * Real.pi * Complex.I * (n : ℂ) / (2 ^ k : ℂ) =
      ((2 * Real.pi * n / 2 ^ k : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- Truncate to `X_k`, guess `X_k` by its mode on the fibres of `V`, and use that `E_V` is
the best approximation by functions of `V`. -/
theorem normSq_chi_sub_condExp_le {α : Type} [DecidableEq α] (V : Pt m → α) {k : ℕ}
    (hk : k ≤ m) (r : ℕ) :
    normSq (fun x => chi r x - condExp V (chi r) x) ≤
      2 * (2 * Real.pi * 2 ^ r / 2 ^ k) ^ 2 + 8 * Real.log 2 * condEnt (Xb k) V := by
  obtain ⟨g, hgV, hgc⟩ := exists_mode_guess (Xb k) V
  set ε : ℝ := 2 * Real.pi * 2 ^ r / 2 ^ k with hε
  let h : Pt m → ℂ := fun x =>
    Complex.exp (2 * Real.pi * Complex.I * ((2 ^ r * g x : ℕ) : ℂ) / (2 ^ k : ℂ))
  have hh : ∀ x y, V x = V y → h x = h y := by
    intro x y hxy; simp only [h, hgV x y hxy]
  refine (normSq_sub_condExp_le V (chi r) h hh).trans ?_
  refine (normSq_le_of_le _ (fun x => 2 * ε ^ 2 + 8 * (if Xb k x ≠ g x then (1 : ℝ) else 0))
    ?_).trans ?_
  · intro x
    have hε0 : 0 ≤ ε := by positivity
    by_cases hx : Xb k x = g x
    · have h1 := norm_chi_sub_trunc hk r x
      simp only [hx, ne_eq, not_true_eq_false, ite_false, mul_zero, add_zero]
      have h2 : ‖chi r x - h x‖ ≤ ε := by simpa [h, hx] using h1
      have h3 : 0 ≤ ‖chi r x - h x‖ := norm_nonneg _
      nlinarith
    · simp only [hx, ne_eq, not_false_eq_true, ite_true, mul_one]
      have h2 : ‖chi r x - h x‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_chi, norm_phase]; norm_num
      have h3 : 0 ≤ ‖chi r x - h x‖ := norm_nonneg _
      nlinarith [sq_nonneg ε]
  · have hs : ∑ x : Pt m, (2 * ε ^ 2 + 8 * (if Xb k x ≠ g x then (1 : ℝ) else 0)) =
        2 ^ m * (2 * ε ^ 2) + 8 * ((univ.filter fun x => Xb k x ≠ g x).card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.sum_boole]
      simp [Finset.card_univ, ZMod.card]
    rw [hs]
    have hpos : (0 : ℝ) < 2 ^ m := by positivity
    rw [add_div, mul_div_cancel_left₀ _ hpos.ne', mul_div_assoc]
    nlinarith [hgc]

/-- The truncation error for the frequencies of the window: `r ≤ a + 2L² - 1`, `k = a + 3L²`. -/
theorem trunc_sq_le (a L ρ : ℕ) (hρ : ρ < L ^ 2) :
    2 * (2 * Real.pi * 2 ^ (a + L ^ 2 + ρ) / 2 ^ (a + 3 * L ^ 2)) ^ 2 ≤
      2 * (2 * Real.pi) ^ 2 * (1 / 4 : ℝ) ^ (L ^ 2 + 1) := by
  have hx : (2 : ℝ) ^ (a + L ^ 2 + ρ) / 2 ^ (a + 3 * L ^ 2) ≤ (1 / 2 : ℝ) ^ (L ^ 2 + 1) := by
    rw [div_le_iff₀ (by positivity), one_div_pow, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hx0 : (0 : ℝ) ≤ 2 ^ (a + L ^ 2 + ρ) / 2 ^ (a + 3 * L ^ 2) := by positivity
  have hsq : ((2 : ℝ) ^ (a + L ^ 2 + ρ) / 2 ^ (a + 3 * L ^ 2)) ^ 2 ≤ (1 / 4 : ℝ) ^ (L ^ 2 + 1) := by
    have : (1 / 4 : ℝ) ^ (L ^ 2 + 1) = ((1 / 2 : ℝ) ^ (L ^ 2 + 1)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; exact pow_le_pow_left₀ hx0 hx 2
  rw [mul_div_assoc, mul_pow]
  have : (0 : ℝ) ≤ (2 * Real.pi) ^ 2 := by positivity
  nlinarith

/-- The averaged bound. -/
theorem avg_bound {c : ℕ} {S : Fin (64 * m) → Pt m} {Y : Pt m → ℕ}
    {C : Fin (64 * m) → Pt m → Fin (m ^ c)} (hm : 64 ≤ m)
    (hC : QueueByStack.Constraints m (m ^ c) S Y C) :
    avgAR m (fun a r => normSq fun x => chi r x - condExp (labV Y a) (chi r) x) ≤ B3b m c := by
  obtain ⟨hL1, -, -, hL4T, -, h3L, -⟩ := levels hm
  have hTm := Tp_le hm
  have h1 := avgAR_le_add hL1 (fun a r => normSq fun x => chi r x - condExp (labV Y a) (chi r) x)
    (2 * (2 * Real.pi) ^ 2 * (1 / 4 : ℝ) ^ (Lp m ^ 2 + 1)) (8 * Real.log 2)
    (fun a => condEnt (Xb (a + 3 * Lp m ^ 2)) (labV Y a)) (by
      intro a ha ρ hρ
      have hk : a + 3 * Lp m ^ 2 ≤ m := by omega
      refine (normSq_chi_sub_condExp_le (labV Y a) hk (a + Lp m ^ 2 + ρ)).trans ?_
      have := trunc_sq_le a (Lp m) ρ hρ
      linarith)
  refine h1.trans ?_
  unfold B3b
  have hlog : (0 : ℝ) ≤ 8 * Real.log 2 := by positivity
  have h2 : avgA m (fun a => condEnt (Xb (a + 3 * Lp m ^ 2)) (labV Y a)) ≤
      (m : ℝ) * ((3 * Lp m ^ 2 : ℕ) : ℝ) * k0 (m ^ c) /
          (((Lp m ^ 4 - 3 * Lp m ^ 2 : ℕ) : ℝ) + 1) / ((m - Tp m + 1 : ℕ) : ℝ) := by
    refine avgA_le_of_sum_le _ _ ?_
    have := sum_condEnt_Xb_le (N := m - Tp m) (u := 3 * Lp m ^ 2) (v := Lp m ^ 4) hC h3L
      (by omega)
    exact this
  have := mul_le_mul_of_nonneg_left h2 hlog
  linarith

end S3b

open S3Avg S3Lim in
/-- The second line of (3). -/
theorem r3b : R3b := by
  unfold R3b
  refine small_of_bound B3b tendsto_B3b fun c => ⟨64, fun m hm S Y C hC => ?_⟩
  exact S3b.avg_bound hm hC

end

end QueueByStack.Analysis
