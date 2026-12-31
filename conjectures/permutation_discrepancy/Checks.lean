import conjectures.permutation_discrepancy.Statement

/-! Two small facts that would fail if a definition were wrong. -/

namespace PermDisc

/-- One order alone can always be kept between `-1` and `1` (colour by turns). -/
example (n : ℕ) (π : Fin 1 → Equiv.Perm (Fin n)) : Balanced π 1 := by
  refine ⟨fun a => (-1) ^ ((π 0).symm a : ℕ), fun a => neg_one_pow_eq_or ℤ _, fun j i => ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h1 : ∀ i, prefixSum (π 0) (fun a => (-1) ^ ((π 0).symm a : ℕ)) i =
      ∑ a ∈ Finset.range n, if a < i then (-1 : ℤ) ^ a else 0 := by
    intro i
    simp only [prefixSum, Equiv.symm_apply_apply]
    exact (Finset.sum_range fun a => if a < i then (-1 : ℤ) ^ a else 0).symm
  have h2 : ∑ a ∈ Finset.range n, (if a < i then (-1 : ℤ) ^ a else 0) = ∑ a ∈ Finset.range (min n i), (-1 : ℤ) ^ a := by
    rw [← Finset.sum_filter]
    congr 1; ext a; simp
  rw [h1, h2, neg_one_geom_sum]
  split_ifs <;> simp

/-- Nothing can be kept below `1`. -/
example {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (π : Fin k → Equiv.Perm (Fin n)) (D : ℝ) (h : Balanced π D) : 1 ≤ D := by
  obtain ⟨x, hx, hD⟩ := h
  have h1 := hD ⟨0, hk⟩ 1
  have h2 : prefixSum (π ⟨0, hk⟩) x 1 = x (π ⟨0, hk⟩ ⟨0, hn⟩) := by
    unfold prefixSum
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · simp
  rw [h2] at h1
  rcases hx (π ⟨0, hk⟩ ⟨0, hn⟩) with h | h <;> rw [h] at h1 <;> simpa using h1

end PermDisc
