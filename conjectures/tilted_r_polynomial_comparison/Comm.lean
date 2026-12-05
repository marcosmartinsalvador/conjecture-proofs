import conjectures.tilted_r_polynomial_comparison.Moves

/-!
# Exchanging two neighbours with no common index does not change the marked walk
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-- The marked walk over `L₁ ++ L₂` runs over `L₁`, then over `L₂` from the point reached. -/
theorem comm_mwalk_append (L₁ L₂ : List (PosRoot n)) (S : Finset (PosRoot n))
    (m : PosRoot n → ℕ) (x : Perm n) :
    mwalk (L₁ ++ L₂) S m x =
      ((mwalk L₂ S m (mwalk L₁ S m x).1).1,
        (mwalk L₁ S m x).2.1 + (mwalk L₂ S m (mwalk L₁ S m x).1).2.1,
        (mwalk L₁ S m x).2.2 ∧ (mwalk L₂ S m (mwalk L₁ S m x).1).2.2) := by
  rw [mk_mwalk_eq, List.foldl_append, ← mk_mwalk_eq]
  obtain ⟨w, c, P⟩ := mwalk L₁ S m x
  exact mk_shift S m L₂ w c P

theorem comm_mulRefl (x : Perm n) (β γ : PosRoot n) (h : Disjoint2 β γ) :
    mulRefl (mulRefl x β) γ = mulRefl (mulRefl x γ) β := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold mulRefl
  rw [mul_assoc, mul_assoc]
  congr 1
  ext i
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all [eq_comm]

theorem comm_cons2 (B : List (PosRoot n)) (β γ : PosRoot n) (h : Disjoint2 β γ)
    (S : Finset (PosRoot n)) (m : PosRoot n → ℕ) (x : Perm n) :
    mwalk (β :: γ :: B) S m x = mwalk (γ :: β :: B) S m x := by
  have h' : Disjoint2 γ β := by
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨Ne.symm h1, Ne.symm h3, Ne.symm h2, Ne.symm h4⟩
  by_cases hβ : β ∈ S <;> by_cases hγ : γ ∈ S
  · rw [mk_mwalk_cons_mem m hβ, mk_mwalk_cons_mem m hγ, mk_mwalk_cons_mem m hγ,
      mk_mwalk_cons_mem m hβ, comm_mulRefl x β γ h]
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [mulRefl_apply_of_ne x β (Ne.symm h1) (Ne.symm h3),
      mulRefl_apply_of_ne x β (Ne.symm h2) (Ne.symm h4),
      mulRefl_apply_of_ne x γ h1 h2, mulRefl_apply_of_ne x γ h3 h4]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only; abel
    · simp only; apply propext; tauto
  · rw [mk_mwalk_cons_mem m hβ, mk_mwalk_cons_not_mem m hγ, mk_mwalk_cons_not_mem m hγ,
      mk_mwalk_cons_mem m hβ]
  · rw [mk_mwalk_cons_not_mem m hβ, mk_mwalk_cons_mem m hγ, mk_mwalk_cons_mem m hγ,
      mk_mwalk_cons_not_mem m hβ]
  · rw [mk_mwalk_cons_not_mem m hβ, mk_mwalk_cons_not_mem m hγ, mk_mwalk_cons_not_mem m hγ,
      mk_mwalk_cons_not_mem m hβ]

theorem comm_mwalk (A B : List (PosRoot n)) (β γ : PosRoot n) (h : Disjoint2 β γ)
    (S : Finset (PosRoot n)) (m : PosRoot n → ℕ) (x : Perm n) :
    mwalk (A ++ β :: γ :: B) S m x = mwalk (A ++ γ :: β :: B) S m x := by
  rw [comm_mwalk_append, comm_mwalk_append, comm_cons2 B β γ h]

end TiltedCore
