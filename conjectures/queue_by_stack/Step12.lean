import conjectures.queue_by_stack.Blueprint

/-!
# Section 4, shared layer 12: thresholds and limits for `L = Lp m`, `T = Tp m`

Similar facts are in `S3Lim.lean`; they are restated here.
-/

namespace QueueByStack.Analysis

open Finset

noncomputable section

namespace Step12

theorem Lp_pow_le (m : ℕ) : Lp m ^ 6 ≤ m := by
  unfold Lp
  exact Nat.findGreatest_spec (P := fun L => L ^ 6 ≤ m) (Nat.zero_le m) (by simp)

theorem lt_Lp_succ_pow (m : ℕ) : m < (Lp m + 1) ^ 6 := by
  by_contra h
  rw [not_lt] at h
  have h1 : Lp m + 1 ≤ m := le_trans (Nat.le_self_pow (by norm_num) _) h
  have h2 : Lp m + 1 ≤ Lp m := by
    unfold Lp at h1 h ⊢
    exact Nat.le_findGreatest (P := fun L => L ^ 6 ≤ m) h1 h
  omega

/-- `L → ∞`. -/
theorem Lp_ge (L₀ : ℕ) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → L₀ ≤ Lp m := by
  refine ⟨L₀ ^ 6, fun m hm => ?_⟩
  unfold Lp
  exact Nat.le_findGreatest (P := fun L => L ^ 6 ≤ m)
    (le_trans (Nat.le_self_pow (by norm_num) _) hm) hm

theorem one_le_of_two_le_Lp {m : ℕ} (h : 2 ≤ Lp m) : 1 ≤ m := by
  have h1 := Lp_pow_le m
  have h2 : 2 ^ 6 ≤ Lp m ^ 6 := Nat.pow_le_pow_left h 6
  omega

/-- With `L ≥ 2`: `T ≤ m`, and the levels `a + L ≤ a + 2L ≤ a + L⁴ ≤ a + T ≤ m` for
`a ≤ m - T`, with room `L⁴ ≥ 2L + 2`. -/
theorem levels {m : ℕ} (h : 2 ≤ Lp m) :
    Tp m ≤ m ∧ 2 * Lp m + 2 ≤ Lp m ^ 4 ∧ Lp m ^ 4 + Lp m = Tp m := by
  have h6 := Lp_pow_le m
  set L := Lp m
  have h2 : 4 ≤ L ^ 2 := by nlinarith
  have h4 : L ^ 4 = L ^ 2 * L ^ 2 := by ring
  have h66 : L ^ 6 = L ^ 4 * L ^ 2 := by ring
  have hL2 : 2 * L ≤ L ^ 2 := by nlinarith
  refine ⟨?_, by nlinarith, rfl⟩
  unfold Tp
  nlinarith

/-- Exponential in `L` beats any power of `m`. -/
theorem decay (c k : ℕ) (hk : 0 < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → (m : ℝ) ^ c / 2 ^ (Lp m / k) ≤ ε := by
  have hK : (0 : ℝ) < (k : ℝ) ^ (6 * c) := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt (6 * c) (by norm_num : (1 : ℝ) < 2)
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (2 * (k : ℝ) ^ (6 * c)) by
    positivity)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨m₀, hm₀⟩ := Lp_ge (k * N)
  refine ⟨m₀, fun m hm => ?_⟩
  set q := Lp m / k with hq
  have hqN : N ≤ q := by
    rw [hq]
    exact (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm]; exact hm₀ m hm)
  have hlt : Lp m < k * (q + 1) := by
    rw [hq]
    have := Nat.lt_div_mul_add (a := Lp m) hk
    nlinarith [Nat.div_add_mod (Lp m) k, Nat.mod_lt (Lp m) hk]
  have hm6 : m < (k * (q + 1)) ^ 6 :=
    lt_of_lt_of_le (lt_Lp_succ_pow m) (Nat.pow_le_pow_left hlt 6)
  have hmc : (m : ℝ) ^ c ≤ (k : ℝ) ^ (6 * c) * ((q + 1 : ℕ) : ℝ) ^ (6 * c) := by
    have : m ^ c ≤ k ^ (6 * c) * (q + 1) ^ (6 * c) := by
      calc m ^ c ≤ ((k * (q + 1)) ^ 6) ^ c := Nat.pow_le_pow_left hm6.le c
        _ = k ^ (6 * c) * (q + 1) ^ (6 * c) := by rw [← pow_mul, mul_pow]
    exact_mod_cast this
  have hbound := hN (q + 1) (by omega)
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  rw [div_le_iff₀ h2q]
  have hb' : ((q + 1 : ℕ) : ℝ) ^ (6 * c) < ε / (2 * (k : ℝ) ^ (6 * c)) * 2 ^ (q + 1) := by
    rwa [div_lt_iff₀ (by positivity)] at hbound
  calc (m : ℝ) ^ c ≤ (k : ℝ) ^ (6 * c) * ((q + 1 : ℕ) : ℝ) ^ (6 * c) := hmc
    _ ≤ (k : ℝ) ^ (6 * c) * (ε / (2 * (k : ℝ) ^ (6 * c)) * 2 ^ (q + 1)) :=
        mul_le_mul_of_nonneg_left hb'.le hK.le
    _ = ε * 2 ^ q := by
        rw [pow_succ]; field_simp

end Step12

end

end QueueByStack.Analysis
