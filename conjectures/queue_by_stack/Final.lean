import conjectures.queue_by_stack.Blueprint
import conjectures.queue_by_stack.Endgame
import conjectures.queue_by_stack.SpectralSet

/-!
the last step of the written proof, last step: the rungs `R6c` and `R10`, with `Endgame.endgame` and
`exists_spectral`, give the statement `Core` of `conjectures/queue_by_stack/Statement.lean`.
-/

namespace QueueByStack.Analysis

open Finset

namespace Final

theorem one_le_Lp {m : ℕ} (hm : 1 ≤ m) : 1 ≤ Lp m :=
  Nat.le_findGreatest hm (by simpa using hm)

theorem avgAR_mono (m : ℕ) {φ ψ : ℕ → ℕ → ℝ} (h : ∀ a r, φ a r ≤ ψ a r) :
    avgAR m φ ≤ avgAR m ψ := by
  unfold avgAR
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun a _ => sum_le_sum fun ρ _ => h _ _

theorem avgAR_const_mul (m : ℕ) (c : ℝ) (φ : ℕ → ℕ → ℝ) :
    avgAR m (fun a r => c * φ a r) = c * avgAR m φ := by
  unfold avgAR
  simp only [← mul_sum]
  ring

theorem avgAR_one_sub {m : ℕ} (hm : 1 ≤ m) (φ : ℕ → ℕ → ℝ) :
    avgAR m (fun a r => 1 - φ a r) = 1 - avgAR m φ := by
  unfold avgAR
  have hN : (((m - Tp m + 1) * Lp m ^ 2 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < Lp m := one_le_Lp hm
    positivity
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [sub_div]
  congr 1
  rw [div_eq_one_iff_eq hN]
  push_cast
  ring

end Final

open Final in
theorem core_of_rungs (h6c : R6c) (h10 : R10) : QueueByStack.Core := by
  intro c
  obtain ⟨m₀, hm₀⟩ := h6c c (1 / 10) (by norm_num)
  obtain ⟨m₁, hm₁⟩ := h10 c (1 / 10) (by norm_num)
  refine ⟨max (max m₀ m₁) 1, fun m hm => ?_⟩
  have hm0 : m₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm1 : m₁ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm' : 1 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨S, hS⟩ := exists_spectral m hm'
  refine ⟨S, fun Y C hC => ?_⟩
  have A := hm₀ m hm0 S Y C hC
  have B := hm₁ m hm1 S Y C hC
  simp only at A B
  rw [avgAR_one_sub hm'] at A
  have E : ∀ a r, normSq (J Y (labA a) (chi r)) ≤
      4 * avgS (fun i => normSq (fun x => J Y (labAD a (S i) (C i)) (chi r) x -
        J Y (labA a) (chi r) x)) := by
    intro a r
    have := endgame hm' S hS Y C hC a r
    unfold avgS
    push_cast at this ⊢
    linarith [this, show 4 * (∑ i, normSq (fun x => J Y (labAD a (S i) (C i)) (chi r) x -
        J Y (labA a) (chi r) x)) / (64 * (m : ℝ)) =
      4 * ((∑ i, normSq (fun x => J Y (labAD a (S i) (C i)) (chi r) x -
        J Y (labA a) (chi r) x)) / (64 * (m : ℝ))) by ring]
  have F := avgAR_mono m E
  rw [avgAR_const_mul] at F
  linarith

end QueueByStack.Analysis
