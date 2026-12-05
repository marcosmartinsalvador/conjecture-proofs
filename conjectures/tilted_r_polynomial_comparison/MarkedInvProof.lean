import conjectures.tilted_r_polynomial_comparison.Connect
import conjectures.tilted_r_polynomial_comparison.Comm
import conjectures.tilted_r_polynomial_comparison.Block
import conjectures.tilted_r_polynomial_comparison.BraidLocal

/-!
# `MarkedInv n` holds for every `n`

The number of increasing marked paths with given ends, weight and length does not depend on
the reflection ordering: it is unchanged by each elementary move, and any two reflection
orderings are joined by moves.
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

theorem mi_three (A B : List (PosRoot n)) (a b c : PosRoot n) :
    A ++ a :: b :: c :: B = A ++ [a, b, c] ++ B := by
  simp

theorem mi_perm3 (a b c : PosRoot n) : [a, b, c].Perm [c, b, a] := by
  have h := List.reverse_perm [c, b, a]
  simpa using h

theorem mi_nodup_block {A B M M' : List (PosRoot n)} (hperm : M.Perm M')
    (hnd : (A ++ M ++ B).Nodup) : (A ++ M' ++ B).Nodup :=
  (((List.Perm.refl A).append hperm).append (List.Perm.refl B)).nodup_iff.1 hnd

theorem mi_braid_encard (A B : List (PosRoot n)) (i j k : Fin n) (hij : i < j) (hjk : j < k)
    (hnd : (A ++ [root i j hij, root i k (hij.trans hjk), root j k hjk] ++ B).Nodup)
    (x y : Perm n) (lam : Fin n → ℤ) (r : ℕ) :
    (markedPaths (A ++ [root i j hij, root i k (hij.trans hjk), root j k hjk] ++ B)
        x y lam r).encard =
      (markedPaths (A ++ [root j k hjk, root i k (hij.trans hjk), root i j hij] ++ B)
        x y lam r).encard := by
  obtain ⟨f, g, hf, hfi, hg, hgi⟩ := braid_local i j k hij hjk
  have hperm := mi_perm3 (root i j hij) (root i k (hij.trans hjk)) (root j k hjk)
  have hnd' := mi_nodup_block hperm hnd
  exact le_antisymm (block_le A B _ _ hnd hperm f hf hfi x y lam r)
    (block_le A B _ _ hnd' hperm.symm g hg hgi x y lam r)

/-- One move does not change the number of marked paths. -/
theorem move_encard {L L' : List (PosRoot n)} (h : Move L L') (hL : L.Nodup)
    (x y : Perm n) (lam : Fin n → ℤ) (r : ℕ) :
    (markedPaths L x y lam r).encard = (markedPaths L' x y lam r).encard := by
  rcases h with ⟨A, B, β, γ, hd, rfl, rfl⟩ | ⟨A, B, i, j, k, hij, hjk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hset : markedPaths (A ++ β :: γ :: B) x y lam r =
        markedPaths (A ++ γ :: β :: B) x y lam r := by
      ext p
      simp only [markedPaths, Set.mem_setOf_eq, comm_mwalk A B β γ hd p.1 p.2 x]
    rw [hset]
  · have e1 := mi_three A B (root i j hij) (root i k (hij.trans hjk)) (root j k hjk)
    have e2 := mi_three A B (root j k hjk) (root i k (hij.trans hjk)) (root i j hij)
    rw [e1] at hL
    rw [e1, e2]
    exact mi_braid_encard A B i j k hij hjk hL x y lam r
  · have e1 := mi_three A B (root i j hij) (root i k (hij.trans hjk)) (root j k hjk)
    have e2 := mi_three A B (root j k hjk) (root i k (hij.trans hjk)) (root i j hij)
    rw [e2] at hL
    rw [e1, e2]
    have hperm := mi_perm3 (root j k hjk) (root i k (hij.trans hjk)) (root i j hij)
    exact (mi_braid_encard A B i j k hij hjk (mi_nodup_block hperm hL) x y lam r).symm

theorem reach_encard {L L' : List (PosRoot n)} (h : Relation.ReflTransGen Move L L')
    (hL : L.Nodup) (x y : Perm n) (lam : Fin n → ℤ) (r : ℕ) :
    L'.Nodup ∧ (markedPaths L x y lam r).encard = (markedPaths L' x y lam r).encard := by
  induction h with
  | refl => exact ⟨hL, rfl⟩
  | tail _ hbc ih =>
    exact ⟨hbc.perm.nodup_iff.1 ih.1, ih.2.trans (move_encard hbc ih.1 x y lam r)⟩

/-- Claim 1 of PROOF.md's proof of Lemma 3 (Brenti-Fomin-Postnikov in type `A`). -/
theorem markedInv_holds (n : ℕ) : MarkedInv n := by
  intro L₁ L₂ h₁ h₂ x y lam r
  exact (reach_encard (reach_of_isReflOrd L₁ L₂ h₁ h₂) h₁.1 x y lam r).2

end TiltedCore
