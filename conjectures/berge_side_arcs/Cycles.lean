import Mathlib
import conjectures.berge_side_arcs.Statement

/-!
Directed cycles: a digraph with a closed walk has a cycle with distinct vertices.
-/

namespace BergeSideArcs

open Relation

variable {V : Type}

theorem exists_walk {R : V → V → Prop} {u v : V} (h : TransGen R u v) :
    ∃ (n : ℕ) (c : ℕ → V), c 0 = u ∧ c (n + 1) = v ∧ ∀ i ≤ n, R (c i) (c (i + 1)) := by
  induction h with
  | single h => exact ⟨0, fun i => if i = 0 then u else _, by simp, by simp; rfl, by
      intro i hi; obtain rfl : i = 0 := by omega
      simpa using h⟩
  | @tail b d _ hbd ih =>
    obtain ⟨n, c, h0, h1, hc⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n + 1 then c i else d, by simpa using h0, by simp, ?_⟩
    intro i hi
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · have h2 : i + 1 ≤ n + 1 := h
      simp only [hi, h2, ite_true]
      exact hc i (by omega)
    · obtain rfl : i = n + 1 := by omega
      simpa [h1] using hbd

/-- A closed walk of least length is a cycle with distinct vertices. -/
theorem exists_cycle {R : V → V → Prop} {v : V} (h : TransGen R v v) :
    ∃ (n : ℕ) (c : ℕ → V), (∀ i ≤ n, R (c i) (c (i + 1))) ∧ c (n + 1) = c 0 ∧
      ∀ i ≤ n, ∀ j ≤ n, c i = c j → i = j := by
  classical
  have hex : ∃ n : ℕ, ∃ c : ℕ → V, c (n + 1) = c 0 ∧ ∀ i ≤ n, R (c i) (c (i + 1)) := by
    obtain ⟨n, c, h0, h1, hc⟩ := exists_walk h
    exact ⟨n, c, h1.trans h0.symm, hc⟩
  obtain ⟨c, h1, hc⟩ := Nat.find_spec hex
  have hmin := fun m => Nat.find_min (H := hex) (m := m)
  set n := Nat.find hex
  refine ⟨n, c, hc, h1, ?_⟩
  have key : ∀ i j, i < j → j ≤ n → c i ≠ c j := by
    intro i j hij hj he
    obtain ⟨m, rfl⟩ : ∃ m, j = i + (m + 1) := ⟨j - i - 1, by omega⟩
    refine hmin m (by omega) ⟨fun t => c (i + t), he.symm, fun t ht => ?_⟩
    exact hc (i + t) (by omega)
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact absurd he (key i j h hj)
  · exact h
  · exact absurd he.symm (key j i h hi)

/-- The same cycle started at any of its vertices, and followed round and round. -/
theorem exists_periodic {R : V → V → Prop} {v : V} (h : TransGen R v v) :
    ∃ (n : ℕ) (c : ℕ → V), (∀ i, R (c i) (c (i + 1))) ∧ (∀ i, c (i + (n + 1)) = c i) ∧
      ∀ i ≤ n, ∀ j ≤ n, c i = c j → i = j := by
  obtain ⟨n, c, hc, h1, hinj⟩ := exists_cycle h
  refine ⟨n, fun i => c (i % (n + 1)), ?_, ?_, ?_⟩
  · intro i
    have hlt : i % (n + 1) < n + 1 := Nat.mod_lt i (Nat.succ_pos n)
    rcases Nat.lt_or_ge (i % (n + 1)) n with h | h
    · have : (i + 1) % (n + 1) = i % (n + 1) + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n + 1 by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [this]
      exact hc _ (by omega)
    · have h2 : i % (n + 1) = n := by omega
      have : (i + 1) % (n + 1) = 0 := by
        rw [Nat.add_mod, h2]
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp
        · rw [Nat.mod_eq_of_lt (show 1 < n + 1 by omega)]; simp
      simp only [this, h2]
      rw [← h1]
      exact hc n le_rfl
  · intro i; simp
  · intro i hi j hj he
    simp only [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi), Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)]
      at he
    exact hinj i hi j hj he

end BergeSideArcs
