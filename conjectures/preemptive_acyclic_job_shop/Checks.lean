import conjectures.preemptive_acyclic_job_shop.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Small facts that would fail if a definition were wrong

Every schedule needs at least the total work of each job and of each machine. So `O(C + D)` cannot be
improved by more than a constant factor.
-/

namespace JobShop

open Finset

variable {J M : Type} (I : JobShop J M) {T : ℕ} {σ : (j : J) → ℕ → Option (Fin (I.numOps j))}

/-- A schedule is at least as long as every job. -/
theorem IsSchedule.jobLength_le (h : I.IsSchedule T σ) (j : J) : I.jobLength j ≤ T := by
  classical
  unfold jobLength
  rw [← sum_congr rfl fun k _ => h.complete j k, ← card_biUnion]
  · refine (card_le_card (t := range T) fun t ht => ?_).trans (card_range T).le
    obtain ⟨k, _, hk⟩ := mem_biUnion.1 ht
    exact (mem_filter.1 hk).1
  · intro k _ k' _ hne
    refine disjoint_left.2 fun t h1 h2 => hne ?_
    have h3 := (mem_filter.1 h1).2
    rw [(mem_filter.1 h2).2] at h3
    exact (Option.some.inj h3).symm

/-- A schedule is at least as long as the work of every machine. -/
theorem IsSchedule.machineLoad_le [Fintype J] [DecidableEq M] (h : I.IsSchedule T σ) (m : M) :
    I.machineLoad m ≤ T := by
  classical
  unfold machineLoad
  rw [← Fintype.sum_sigma (fun o : Σ j, Fin (I.numOps j) =>
    if I.machine o.1 o.2 = m then I.time o.1 o.2 else 0), ← sum_filter,
    ← sum_congr rfl fun o _ => h.complete o.1 o.2, ← card_biUnion]
  · refine (card_le_card (t := range T) fun t ht => ?_).trans (card_range T).le
    obtain ⟨k, _, hk⟩ := mem_biUnion.1 ht
    exact (mem_filter.1 hk).1
  · rintro ⟨j, k⟩ hk ⟨j', k'⟩ hk' hne
    refine disjoint_left.2 fun t h1 h2 => hne ?_
    have h3 := (mem_filter.1 h1).2
    have h4 := (mem_filter.1 h2).2
    obtain rfl := h.machine_free t j j' k k' h3 h4
      ((mem_filter.1 hk).2.trans (mem_filter.1 hk').2.symm)
    simp only at h3 h4
    rw [h4] at h3
    rw [Option.some.inj h3]

/-- Two jobs of one operation each, of lengths 2 and 3, on the same machine. -/
def twoJobs : JobShop (Fin 2) Unit where
  numOps _ := 1
  machine _ _ := ()
  time j _ := j.val + 2
  time_pos _ _ := by omega

example : twoJobs.machineLoad () = 5 := by decide

example : twoJobs.Acyclic := fun _ k k' _ => Subsingleton.elim (α := Fin 1) k k'

/-- They fit in five steps, the first job being interrupted: steps 0 and 4 against 1, 2, 3. -/
example : twoJobs.IsSchedule 5 (fun j t =>
    if j = 0 then (if t = 0 ∨ t = 4 then some (0 : Fin 1) else none)
    else (if t = 1 ∨ t = 2 ∨ t = 3 then some (0 : Fin 1) else none)) where
  complete := by
    intro j k
    fin_cases j <;> obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _ <;> decide
  machine_free := by
    intro t j j' k k' h1 h2 _
    fin_cases j <;> fin_cases j' <;> simp at h1 h2 ⊢ <;> omega
  in_order := by
    intro j t t' k k' _ _ h
    exact absurd (Subsingleton.elim (α := Fin 1) k k') h.ne

end JobShop
