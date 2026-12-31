import Mathlib

/-!
A short list that meets every one of many large sets: take again and again the member that meets the most.
-/

namespace TwoRound

open Finset

lemma hitting {α : Type*} [Fintype α] [DecidableEq α] (U : Finset (Finset α)) (K : ℕ) (hK : ∀ S ∈ U, K ≤ #S)
    (t : ℕ) : ∃ T : Finset α, #T ≤ t ∧
      #{S ∈ U | Disjoint S T} * Fintype.card α ^ t ≤ #U * (Fintype.card α - K) ^ t := by
  induction t with
  | zero => exact ⟨∅, by simp⟩
  | succ t ih =>
    obtain ⟨T, hT, h⟩ := ih
    set V := {S ∈ U | Disjoint S T} with hV
    -- some member lies in many of the sets not met yet
    obtain ⟨a, ha⟩ | hne : (∃ a : α, #V * K ≤ Fintype.card α * #{S ∈ V | a ∈ S}) ∨ #V * K = 0 := by
      by_cases h0 : #V * K = 0
      · exact Or.inr h0
      left
      by_contra hcon
      push Not at hcon
      have h1 : ∑ a : α, #{S ∈ V | a ∈ S} = ∑ S ∈ V, #S := by
        simp only [card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [← card_filter]; congr 1; ext; simp
      have h2 : #V * K ≤ ∑ S ∈ V, #S := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun S hS => hK S (mem_filter.mp hS).1
      have hn : (univ : Finset α).Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty] at he
        have : ∑ a : α, #{S ∈ V | a ∈ S} = 0 := by rw [he]; simp
        omega
      have h3 : ∑ a : α, Fintype.card α * #{S ∈ V | a ∈ S} < ∑ _a : α, #V * K := sum_lt_sum_of_nonempty hn fun a _ => hcon a
      rw [← mul_sum, h1, sum_const, card_univ, smul_eq_mul] at h3
      exact absurd (lt_of_mul_lt_mul_left h3 (Nat.zero_le _)) (not_lt.mpr h2)
    · refine ⟨insert a T, (card_insert_le _ _).trans (by omega), ?_⟩
      have h1 : #{S ∈ U | Disjoint S (insert a T)} + #{S ∈ V | a ∈ S} ≤ #V := by
        have e : {S ∈ U | Disjoint S (insert a T)} = {S ∈ V | ¬ a ∈ S} := by
          ext S; simp only [hV, mem_filter, disjoint_insert_right]; tauto
        rw [e, add_comm]
        exact (card_filter_add_card_filter_not _).le
      have h2 : #{S ∈ U | Disjoint S (insert a T)} * Fintype.card α ≤ #V * (Fintype.card α - K) := by
        have := Nat.mul_le_mul_right (Fintype.card α) h1
        rw [Nat.mul_sub]
        rw [add_mul] at this
        have e : Fintype.card α * #{S ∈ V | a ∈ S} = #{S ∈ V | a ∈ S} * Fintype.card α := mul_comm _ _
        omega
      calc #{S ∈ U | Disjoint S (insert a T)} * Fintype.card α ^ (t + 1)
          = (#{S ∈ U | Disjoint S (insert a T)} * Fintype.card α) * Fintype.card α ^ t := by ring
        _ ≤ (#V * (Fintype.card α - K)) * Fintype.card α ^ t := Nat.mul_le_mul_right _ h2
        _ = (#V * Fintype.card α ^ t) * (Fintype.card α - K) := by ring
        _ ≤ (#U * (Fintype.card α - K) ^ t) * (Fintype.card α - K) := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    · refine ⟨T, by omega, ?_⟩
      rcases Nat.mul_eq_zero.mp hne with h0 | h0
      · rw [h0]; simp
      · subst h0
        simp only [Nat.sub_zero] at h ⊢
        exact Nat.mul_le_mul_right _ (card_filter_le _ _)

/-- With enough members every set is met. -/
lemma hitting_all {α : Type*} [Fintype α] [DecidableEq α] (U : Finset (Finset α)) (K : ℕ) (hK : ∀ S ∈ U, K ≤ #S)
    (t : ℕ) (h : #U * (Fintype.card α - K) ^ t < Fintype.card α ^ t) :
    ∃ T : Finset α, #T ≤ t ∧ ∀ S ∈ U, ¬ Disjoint S T := by
  obtain ⟨T, hT, h1⟩ := hitting U K hK t
  refine ⟨T, hT, fun S hS hd => ?_⟩
  have : 1 ≤ #{S ∈ U | Disjoint S T} := card_pos.mpr ⟨S, mem_filter.mpr ⟨hS, hd⟩⟩
  have := Nat.mul_le_mul_right (Fintype.card α ^ t) this
  omega

end TwoRound
