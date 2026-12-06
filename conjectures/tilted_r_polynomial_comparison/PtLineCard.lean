import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.PtDefs

/-!
# The point count: a flag has `q + 1` neighbours in each step

Plan and proof sketches: `lean_dev/points/PLAN.md`, section "PtLineCard".
-/

namespace TiltedCore

open Finset

variable {n : ℕ} {K : Type} [Field K]

theorem adj_equivalence (i : ℕ) : Equivalence (Adj (K := K) (n := n) i) := by
  refine ⟨fun _ _ _ => rfl, fun h j hj => (h j hj).symm, fun h1 h2 j hj => (h2 j hj).trans (h1 j hj)⟩

instance flags_finite [Finite K] : Finite (Flags K n) := by
  have : Finite (Submodule K (Fin n → K)) :=
    Finite.of_injective (fun p : Submodule K (Fin n → K) => (p : Set (Fin n → K)))
      SetLike.coe_injective
  infer_instance

/-- Rank–nullity for the quotient map by a subspace `A ≤ U`. -/
lemma finrank_map_mkQ_add {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (A U : Submodule K M) (hAU : A ≤ U) :
    Module.finrank K (U.map A.mkQ) + Module.finrank K A = Module.finrank K U := by
  have h := LinearMap.rank_map_add_rank_inf_ker A.mkQ U
  rw [Submodule.ker_mkQ, inf_of_le_right hAU] at h
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h
  exact_mod_cast h

/-- The subspaces between `A` and `W` of dimension `dim A + 1` correspond to the lines of
`W / A`. -/
noncomputable def intervalEquiv {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (A W : Submodule K M) (hAW : A ≤ W) :
    {U : Submodule K M // A ≤ U ∧ U ≤ W ∧ Module.finrank K U = Module.finrank K A + 1} ≃
      {S : Submodule K (W.map A.mkQ) // Module.finrank K S = 1} where
  toFun U := ⟨(U.1.map A.mkQ).comap (W.map A.mkQ).subtype, by
    have h1 := finrank_map_mkQ_add A U.1 U.2.1
    have hle : U.1.map A.mkQ ≤ W.map A.mkQ := Submodule.map_mono U.2.2.1
    rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
    omega⟩
  invFun S := ⟨(S.1.map (W.map A.mkQ).subtype).comap A.mkQ, by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp [Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero A).2 hx]
    · intro x hx
      have hx' : A.mkQ x ∈ W.map A.mkQ := Submodule.map_subtype_le _ _ hx
      obtain ⟨y, hy, hxy⟩ := hx'
      have : x - y ∈ A := by
        rw [← Submodule.Quotient.eq]; simpa using hxy.symm
      have := W.add_mem (hAW this) hy
      simpa using this
    · have hA : A ≤ (S.1.map (W.map A.mkQ).subtype).comap A.mkQ := by
        intro x hx
        simp [Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero A).2 hx]
      have h1 := finrank_map_mkQ_add A _ hA
      rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective A),
        Submodule.finrank_map_subtype_eq, S.2] at h1
      omega⟩
  left_inv U := by
    apply Subtype.ext
    simp only
    rw [Submodule.map_comap_subtype, inf_of_le_right (Submodule.map_mono U.2.2.1),
      Submodule.comap_map_mkQ, sup_of_le_right U.2.1]
  right_inv S := by
    apply Subtype.ext
    simp only
    rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective A),
      Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _)]

/-- The flags adjacent to `V` at step `i` correspond to the subspaces between `V i` and
`V (i+2)` of dimension `i + 1`. -/
noncomputable def adjEquiv (V : Flags K n) (hV : IsFlag V) (i : ℕ) (h : i + 1 < n) :
    {V' : Flags K n // IsFlag V' ∧ Adj i V V'} ≃
      {U : Submodule K (Fin n → K) // V ⟨i, by omega⟩ ≤ U ∧ U ≤ V ⟨i + 2, by omega⟩ ∧
        Module.finrank K U = Module.finrank K (V ⟨i, by omega⟩) + 1} where
  toFun V' := ⟨V'.1 ⟨i + 1, by omega⟩, by
    obtain ⟨⟨hm, hd⟩, hadj⟩ := V'.2
    refine ⟨?_, ?_, ?_⟩
    · rw [← hadj ⟨i, by omega⟩ (by simp)]
      exact hm (by simp [Fin.le_def])
    · rw [← hadj ⟨i + 2, by omega⟩ (by simp)]
      exact hm (by simp [Fin.le_def])
    · rw [hd, hV.2]⟩
  invFun U := ⟨Function.update V ⟨i + 1, by omega⟩ U.1, by
    obtain ⟨hU1, hU2, hU3⟩ := U.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j k hjk
      rw [Fin.le_def] at hjk
      by_cases hj : j = ⟨i + 1, by omega⟩ <;> by_cases hk : k = ⟨i + 1, by omega⟩
      · rw [hj, hk]
      · rw [hj, Function.update_self, Function.update_of_ne hk]
        have hk' : i + 2 ≤ k.val := by
          have : k.val ≠ i + 1 := fun e => hk (Fin.ext e)
          have hjv : j.val = i + 1 := by rw [hj]
          omega
        exact hU2.trans (hV.1 (Fin.le_def.2 hk'))
      · rw [hk, Function.update_self, Function.update_of_ne hj]
        have hj' : j.val ≤ i := by
          have : j.val ≠ i + 1 := fun e => hj (Fin.ext e)
          have hkv : k.val = i + 1 := by rw [hk]
          omega
        exact (hV.1 (Fin.le_def.2 hj')).trans hU1
      · rw [Function.update_of_ne hj, Function.update_of_ne hk]
        exact hV.1 (Fin.le_def.2 hjk)
    · intro k
      by_cases hk : k = ⟨i + 1, by omega⟩
      · rw [hk, Function.update_self, hU3, hV.2]
      · rw [Function.update_of_ne hk, hV.2]
    · intro j hj
      have : j ≠ ⟨i + 1, by omega⟩ := fun e => hj (by rw [e])
      rw [Function.update_of_ne this]⟩
  left_inv V' := by
    apply Subtype.ext
    funext j
    by_cases hj : j = ⟨i + 1, by omega⟩
    · rw [hj]; simp
    · change Function.update V ⟨i + 1, by omega⟩ (V'.1 ⟨i + 1, by omega⟩) j = V'.1 j
      rw [Function.update_of_ne hj]
      exact (V'.2.2 j (fun e => hj (Fin.ext e))).symm
  right_inv U := by
    apply Subtype.ext
    simp

theorem card_line [Fintype K] (V : Flags K n) (hV : IsFlag V) (i : Fin n) (h : i.val + 1 < n) :
    Nat.card {V' : Flags K n // IsFlag V' ∧ Adj i.val V V'} = Fintype.card K + 1 := by
  have hAW : V ⟨i.val, by omega⟩ ≤ V ⟨i.val + 2, by omega⟩ := hV.1 (by simp [Fin.le_def])
  have h2 : Module.finrank K
      ((V ⟨i.val + 2, by omega⟩).map (V ⟨i.val, by omega⟩).mkQ) = 2 := by
    have := finrank_map_mkQ_add _ _ hAW
    rw [hV.2, hV.2] at this
    simp at this
    omega
  rw [Nat.card_congr ((adjEquiv V hV i.val h).trans (intervalEquiv _ _ hAW)),
    ← Nat.card_congr (Projectivization.equivSubmodule K _),
    Projectivization.card_of_finrank_two K _ h2, Nat.card_eq_fintype_card]

end TiltedCore
