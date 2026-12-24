import conjectures.hibbard_deletion_coin.Weigh

/-! The way of `V`, weighted with what is known. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- **The weighted bound.** -/
theorem stay_weighted : ∃ N : ℕ, ∃ C : ℝ, 4 * L0 + 4 ≤ N ∧ 1 ≤ C ∧
    ∀ (n M : ℕ) [NeZero n] [NeZero M],
    N ≤ n → n ≤ M → ∀ (out : ℤ → Bool) (e : Bool) (w : ℕ) (z : ℝ) (A : Fin n → Finset (Fin M))
      (s : Fin 2 → Walker), PC 0 1 e A s →
        ((TT 1 1 true out 0 1 e)^[w] (wG 1 z)) A s ≤
          C * (wG 1 z A s + (w / n + fx (1 / 4) A s)) := by
  obtain ⟨N, C, hN, hC, hS⟩ := stay
  have hKw : 0 ≤ Kwg 2 := by unfold Kwg; positivity
  have hKq := Kq_ge 2
  refine ⟨N, 1 + Kwg 2 * C + 100000 * (1 + Kq 2), hN, by nlinarith, ?_⟩
  intro n M _ _ hNn hnM out e w z A s h
  have hn : 16 ≤ n := by have : 10 ^ 7 = L0 := rfl; omega
  have hx1 := one_le_fx (θ := 1 / 8) (by norm_num) A s
  have hy1 := one_le_fx (θ := 1 / 4) (by norm_num) A s
  have hq0 : 0 ≤ (((s 1).rest : ℝ) / M - z) ^ 2 := sq_nonneg _
  have hwq : (((s 1).rest : ℝ) / M - z) ^ 2 ≤ wG 1 z A s := by unfold wG; nlinarith
  have hfq : fx qV A s ≤ fx (1 / 4) A s := by
    unfold fx qV; have := DD_nonneg A s; gcongr; norm_num
  have h1 := wG_iter (u := 0) (v := 1) (e := e) (by simp; omega) hnM out 1 z h.ok h.wf
    (X := C * (wG 1 z A s + (w / n + fx (1 / 4) A s))) w (fun k hk => by
      refine (hS n M hNn hnM out e k z A s h).trans ?_
      gcongr)
  simp only [Fintype.card_fin] at h1
  push_cast at h1
  refine h1.trans ?_
  have hu : (0 : ℝ) ≤ w / n := by positivity
  set Y := wG 1 z A s + (w / n + fx (1 / 4) A s) with hY
  have h2 : wG 1 z A s ≤ Y := by linarith
  have h3 : fx (1 / 4) A s + Kq 2 ≤ (1 + Kq 2) * Y := by
    have k1 : fx (1 / 4) A s ≤ Y := by linarith
    have k2 : 1 ≤ Y := by linarith
    nlinarith
  linarith

end Coin
