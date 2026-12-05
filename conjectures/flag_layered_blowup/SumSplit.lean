import Mathlib

namespace FlagBlow

open Finset

/-! Every value from `0` to `|D| (s - 1)` is a sum `∑_{v ∈ D} i v` with `i v < s`, and `i`
can be chosen to agree with a given `j` outside `D`. -/

theorem sum_split {α : Type} [DecidableEq α] (D : Finset α) {s d : ℕ} (hs : 1 ≤ s)
    (hd : d ≤ D.card * (s - 1)) (j : α → Fin s) :
    ∃ i : α → Fin s, (∀ v ∉ D, i v = j v) ∧ ∑ v ∈ D, (i v : ℕ) = d := by
  induction D using Finset.induction_on generalizing d with
  | empty => exact ⟨j, fun _ _ => rfl, by simp at hd ⊢; omega⟩
  | insert a D ha ih =>
    rw [card_insert_of_notMem ha, add_one_mul] at hd
    obtain ⟨i, hi1, hi2⟩ := ih (d := d - min d (s - 1)) (by omega)
    refine ⟨Function.update i a ⟨min d (s - 1), by omega⟩, ?_, ?_⟩
    · intro v hv
      rw [mem_insert, not_or] at hv
      rw [Function.update_of_ne hv.1]
      exact hi1 v hv.2
    · rw [sum_insert ha, Function.update_self]
      have hD : ∑ v ∈ D, ((Function.update i a ⟨min d (s - 1), by omega⟩ v : Fin s) : ℕ)
          = ∑ v ∈ D, (i v : ℕ) := by
        refine sum_congr rfl fun v hv => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hv ha)]
      rw [hD, hi2]
      simp only
      omega

end FlagBlow
