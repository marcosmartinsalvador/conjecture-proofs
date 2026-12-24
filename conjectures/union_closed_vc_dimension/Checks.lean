import conjectures.union_closed_vc_dimension.Proof
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Two checks of the statement. They are not needed for the proof. -/

namespace UnionClosedVC

/-- `Finset.vcDim` is the VC dimension in the usual sense: the largest size of a set `S` such that
every subset of `S` is cut out of `S` by some member. -/
theorem vcDim_reading (α : Type) [DecidableEq α] (F : Finset (Finset α)) (d : ℕ) :
    F.vcDim < d + 1 ↔ ∀ S : Finset α, (∀ T, T ⊆ S → ∃ A ∈ F, S ∩ A = T) → S.card ≤ d := by
  unfold Finset.vcDim
  rw [Nat.lt_succ_iff, Finset.sup_le_iff]
  constructor
  · intro h S hS
    exact h S (Finset.mem_shatterer.2 fun T hT => by
      obtain ⟨A, hA, e⟩ := hS T hT; exact ⟨A, hA, e⟩)
  · intro h S hS
    exact h S fun T hT => by
      obtain ⟨A, hA, e⟩ := Finset.mem_shatterer.1 hS hT; exact ⟨A, hA, e⟩

/-- For a fixed bound `d` on the VC dimension, the share tends to one half: for every `ε > 0`,
every union-closed family with enough members has an element in at least `(1/2 - ε) N` of them. -/
theorem fixed_dimension (d : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ,
    ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)), (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      F.vcDim ≤ d → N₀ ≤ F.card → 2 ≤ F.card →
        ∃ x : α, (1 / 2 - ε) * F.card ≤ (F.filter (fun A => x ∈ A)).card := by
  have lim : Filter.Tendsto (fun q : ℝ => 5 * q * (1 + Real.log q⁻¹)) (nhds 0) (nhds 0) := by
    have h1 : Continuous fun q : ℝ => 5 * q - 5 * (q * Real.log q) :=
      (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_mul_log)
    have h2 := h1.tendsto 0
    simp only [mul_zero, zero_mul, sub_zero] at h2
    refine h2.congr fun q => ?_
    rw [Real.log_inv]; ring
  obtain ⟨δ, hδ, hq⟩ := Metric.tendsto_nhds_nhds.1 lim ε hε
  obtain ⟨N₀, hN⟩ := exists_nat_gt (Real.exp ((d + 1) / δ))
  refine ⟨N₀, fun α _ F hF hd hN₀ h2 => ?_⟩
  obtain ⟨x, hx⟩ := result α F hF h2
  refine ⟨x, le_trans ?_ hx⟩
  have hc : (Real.exp ((d + 1) / δ)) < F.card := hN.trans_le (by exact_mod_cast hN₀)
  have hL : (d + 1) / δ < Real.log F.card := by
    rw [Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hc)]; exact hc
  have hLpos : 0 < Real.log F.card := lt_trans (by positivity) hL
  have hqd : (F.vcDim : ℝ) / Real.log F.card < δ := by
    rw [div_lt_iff₀ hLpos]
    have : (d + 1 : ℝ) < Real.log F.card * δ := by rwa [div_lt_iff₀ hδ] at hL
    have h3 : (F.vcDim : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h0 : 0 ≤ (F.vcDim : ℝ) / Real.log F.card := by positivity
  have := hq (x := (F.vcDim : ℝ) / Real.log F.card)
    (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact hqd)
  rw [Real.dist_eq, sub_zero, inv_div] at this
  have := (abs_lt.1 this).2
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end UnionClosedVC

#print axioms UnionClosedVC.fixed_dimension
