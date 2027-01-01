import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# From starts to a timetable

Every operation gets a window. If near every window there is little enough work of the same or
smaller classes, then every operation, in order of class, finds enough free steps in its window.
-/

namespace JobShop

open Finset

variable {O M : Type} [Fintype O] [DecidableEq M]

theorem greedy (cls : O → ℕ) (mach : O → M) (time : O → ℕ) (a : O → ℕ)
    (ht : ∀ o, time o ≤ 32 ^ cls o)
    (H : ∀ o, ∀ x : ℤ, ∑ o' ∈ univ.filter (fun o' => (mach o' = mach o ∧ cls o' + 18 ≤ cls o + 18) ∧
        x ≤ a o' ∧ (a o' : ℤ) < x + 2 * 32 ^ (cls o + 18)), 32 ^ cls o' ≤ 32 ^ (cls o + 18)) :
    ∃ T : O → Finset ℕ, (∀ o, (T o).card = time o) ∧
      (∀ o, T o ⊆ Ico (a o) (a o + 32 ^ (cls o + 18))) ∧
      ∀ o o', o ≠ o' → mach o = mach o' → Disjoint (T o) (T o') := by
  classical
  suffices h : ∀ s : Finset O, ∃ T : O → Finset ℕ, (∀ o ∈ s, (T o).card = time o) ∧
      (∀ o ∈ s, T o ⊆ Ico (a o) (a o + 32 ^ (cls o + 18))) ∧
      ∀ o ∈ s, ∀ o' ∈ s, o ≠ o' → mach o = mach o' → Disjoint (T o) (T o') by
    obtain ⟨T, h1, h2, h3⟩ := h univ
    exact ⟨T, fun o => h1 o (mem_univ _), fun o => h2 o (mem_univ _),
      fun o o' => h3 o (mem_univ _) o' (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on_max_value cls with
  | empty => exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | insert o s hos hmax ih =>
    obtain ⟨T, h1, h2, h3⟩ := ih
    set L := 32 ^ (cls o + 18) with hL
    set N := s.filter fun o' => mach o' = mach o ∧ a o < a o' + L ∧ a o' < a o + L with hN
    set U := N.biUnion T with hU
    have h4 : U.card ≤ ∑ o' ∈ N, 32 ^ cls o' := by
      refine card_biUnion_le.trans (sum_le_sum fun o' ho' => ?_)
      rw [h1 o' (mem_filter.1 ho').1]; exact ht o'
    have h5 : ∑ o' ∈ N, 32 ^ cls o' + 32 ^ cls o ≤ L := by
      have hoN : o ∉ N := fun h => hos (mem_filter.1 h).1
      rw [add_comm, ← sum_insert (f := fun o' => 32 ^ cls o') hoN]
      refine le_trans (sum_le_sum_of_subset ?_) (H o (a o - L + 1))
      intro o' ho'
      rw [mem_filter]
      have hLpos : 0 < L := by positivity
      have hLc : ((32 : ℤ) ^ (cls o + 18)) = (L : ℤ) := by rw [hL]; push_cast; rfl
      rw [hLc]
      rw [mem_insert] at ho'
      rcases ho' with rfl | ho'
      · exact ⟨mem_univ _, ⟨rfl, le_rfl⟩, by omega, by omega⟩
      · rw [hN, mem_filter] at ho'
        have := hmax o' ho'.1
        exact ⟨mem_univ _, ⟨ho'.2.1, by omega⟩, by omega, by omega⟩
    obtain ⟨R, hR1, hR2⟩ : ∃ R ⊆ Ico (a o) (a o + L) \ U, R.card = time o := by
      apply exists_subset_card_eq
      have h6 := le_card_sdiff U (Ico (a o) (a o + L))
      rw [Nat.card_Ico] at h6
      have := ht o
      omega
    have h7 : ∀ o' ∈ s, mach o' = mach o → Disjoint R (T o') := by
      intro o' ho' hm
      rw [disjoint_left]
      intro x hx hx'
      have h8 := mem_sdiff.1 (hR1 hx)
      have h9 := mem_Ico.1 (h2 o' ho' hx')
      have h10 := mem_Ico.1 h8.1
      have h11 : 32 ^ (cls o' + 18) ≤ L := Nat.pow_le_pow_right (by norm_num) (by have := hmax o' ho'; omega)
      apply h8.2
      rw [hU, mem_biUnion]
      exact ⟨o', by rw [hN, mem_filter]; exact ⟨ho', hm, by omega, by omega⟩, hx'⟩
    have h8 : ∀ o' ∈ s, Function.update T o R o' = T o' := fun o' ho' =>
      Function.update_of_ne (fun h : o' = o => hos (by rw [← h]; exact ho')) _ _
    refine ⟨Function.update T o R, ?_, ?_, ?_⟩
    · intro o' ho'
      rcases mem_insert.1 ho' with rfl | ho'
      · rw [Function.update_self, hR2]
      · rw [h8 o' ho', h1 o' ho']
    · intro o' ho'
      rcases mem_insert.1 ho' with rfl | ho'
      · rw [Function.update_self]; exact hR1.trans sdiff_subset
      · rw [h8 o' ho']; exact h2 o' ho'
    · intro o' ho' o'' ho'' hne hm
      rcases mem_insert.1 ho' with h9 | h9 <;> rcases mem_insert.1 ho'' with h10 | h10
      · exact absurd (h9.trans h10.symm) hne
      · rw [h9] at hm ⊢
        rw [Function.update_self, h8 o'' h10]; exact h7 o'' h10 hm.symm
      · rw [h10] at hm ⊢
        rw [Function.update_self, h8 o' h9]; exact (h7 o' h9 hm).symm
      · rw [h8 o' h9, h8 o'' h10]; exact h3 o' h9 o'' h10 hne hm

end JobShop
