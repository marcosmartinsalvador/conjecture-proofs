import conjectures.oberwolfach_3_4.AllPlans
import conjectures.oberwolfach_3_4.AllFills
import conjectures.oberwolfach_3_4.Exceptions

/-! Tables of 3 and 4: every list has a plan, with two exceptions. -/

namespace Ober

theorem op_nil : OP [] := by
  refine of_cover (p:=id) [] rfl (by simp) ?_ ?_
  · intro x hx; simp at hx
  · intro x hx; simp at hx

theorem op_tables (a b : ℕ) (h₁ : ¬ (a = 2 ∧ b = 0)) (h₂ : ¬ (a = 4 ∧ b = 0)) :
    OP (tables a b) := by
  by_cases large : 193 ≤ 3*a+4*b
  · exact from_193 large (fun n lo hi => all_plans n (by omega) (by omega) (by omega)) all_kinds
  by_cases h12 : 3*a+4*b = 12
  · obtain ⟨rfl,rfl⟩ : a = 0 ∧ b = 3 := by omega
    exact plan12
  by_cases low : 3*a+4*b < 7
  · have : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact op_nil
    · exact plan3
    · exact plan4
  · exact all_plans _ (by omega) (by omega) h12 a b rfl

end Ober

open Ober in
theorem result : Claim := by
  intro sizes h
  constructor
  · intro op
    exact ⟨fun e => not_two_threes (e ▸ op),fun e => not_four_threes (e ▸ op)⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨a,b,p,_⟩ := sorted_sizes sizes h
    have threes {k : ℕ} (e : a = k ∧ b = 0) : sizes = List.replicate k 3 := by
      rw [e.1, e.2] at p
      simpa [tables] using p
    exact op_perm p (op_tables a b (fun e => h₁ (threes e)) (fun e => h₂ (threes e)))
