import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.PtDefs
import conjectures.tilted_r_polynomial_comparison.Basic
import conjectures.tilted_r_polynomial_comparison.Gale
import conjectures.tilted_r_polynomial_comparison.Order
import conjectures.tilted_r_polynomial_comparison.Descents
import conjectures.tilted_r_polynomial_comparison.Exist
import conjectures.tilted_r_polynomial_comparison.Flatten
import conjectures.tilted_r_polynomial_comparison.Main
import conjectures.tilted_r_polynomial_comparison.Marked
import conjectures.tilted_r_polynomial_comparison.MarkedInvProof
import conjectures.tilted_r_polynomial_comparison.PtKeys
import conjectures.tilted_r_polynomial_comparison.PtTilted
import conjectures.tilted_r_polynomial_comparison.PtCells
import conjectures.tilted_r_polynomial_comparison.PtLineCard
import conjectures.tilted_r_polynomial_comparison.PtRule3

/-!
# The point count: the four rules, and `PointCountClaim`

Plan and proof sketches: `lean_dev/points/PLAN.md`, section "PtMain".
-/

namespace TiltedCore

open Finset

variable {n : ℕ}

/-- The point count as a family in the shape of GGG Prop. 6.19: `#T°_{u,v,a}(K)` when
`u ≲_a v`, and `0` otherwise. -/
noncomputable def ptFamily (K : Type) [Field K] (u v : Perm n) (a : Fin n → Fin n) : ℝ :=
  open Classical in
  if lessA a u v then (Nat.card ↥(openTilted K u v a) : ℝ) else 0

theorem ptFamily_of_lessA (K : Type) [Field K] {u v : Perm n} {a : Fin n → Fin n}
    (h : lessA a u v) : ptFamily K u v a = (Nat.card ↥(openTilted K u v a) : ℝ) := by
  unfold ptFamily
  rw [ite_eq_left h]

theorem ptFamily_of_not (K : Type) [Field K] {u v : Perm n} {a : Fin n → Fin n}
    (h : ¬ lessA a u v) : ptFamily K u v a = 0 := by
  unfold ptFamily
  rw [ite_eq_right h]

/-- Under the second half of `lessA`, the point count equals the number of points of the
cell intersection (both sides are `0` unless `lessA`). -/
theorem ptFamily_eq_cells (K : Type) [Field K] {u v : Perm n} {a : Fin n → Fin n}
    (hsim : ∀ (k : Fin n) (h : k.val + 1 < n),
      (pre u (k.val + 1) ∩ cycIco (a k) (a ⟨k.val + 1, h⟩)).card =
      (pre v (k.val + 1) ∩ cycIco (a k) (a ⟨k.val + 1, h⟩)).card) :
    ptFamily K u v a = (Nat.card ↥(XCell K a v ∩ OCell K a u) : ℝ) := by
  have hset : openTilted K u v a = XCell K a v ∩ OCell K a u :=
    Set.Subset.antisymm (openTilted_subset_cells u v a) (cells_subset_openTilted u v a hsim)
  by_cases hl : lessA a u v
  · rw [ptFamily_of_lessA K hl, hset]
  · rw [ptFamily_of_not K hl, ← hset]
    have hemp : openTilted K u v a = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro V hV
      exact hl ⟨leA_of_mem_openTilted hV, hsim⟩
    rw [hemp]
    simp

theorem hsim_mulRefl {a : Fin n → Fin n} {u v : Perm n} {k : Fin n} {h : k.val + 1 < n}
    (hak : a k = a ⟨k.val + 1, h⟩)
    (hsim : ∀ (j : Fin n) (hj : j.val + 1 < n),
      (pre u (j.val + 1) ∩ cycIco (a j) (a ⟨j.val + 1, hj⟩)).card =
      (pre v (j.val + 1) ∩ cycIco (a j) (a ⟨j.val + 1, hj⟩)).card) :
    ∀ (j : Fin n) (hj : j.val + 1 < n),
      (pre (mulRefl u (simple k h)) (j.val + 1) ∩ cycIco (a j) (a ⟨j.val + 1, hj⟩)).card =
      (pre (mulRefl v (simple k h)) (j.val + 1) ∩ cycIco (a j) (a ⟨j.val + 1, hj⟩)).card := by
  intro j hj
  by_cases hjk : j = k
  · subst hjk
    have : cycIco (a j) (a ⟨j.val + 1, hj⟩) = ∅ := by
      rw [← hak]
      exact cycIco_self _
    rw [this]
    simp
  · have hne : j.val + 1 ≠ k.val + 1 := by
      intro he
      exact hjk (Fin.ext (by omega))
    rw [pre_mulRefl_simple u k h hne, pre_mulRefl_simple v k h hne]
    exact hsim j hj

theorem ptRules (K : Type) [Field K] [Fintype K] (t : ℝˣ)
    (ht : (t : ℝ) ^ 2 = (Fintype.card K : ℝ)) :
    GGGRules t (ptFamily K (n := n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u a
    rw [ptFamily_of_lessA K (lessA_refl a u), card_openTilted_self]
    simp
  · intro u v a h
    exact ptFamily_of_not K h
  · intro u v a huv k h hv
    refine ⟨?_, ?_⟩
    · intro hu
      have h2 := lessA_ss huv hu
      rw [ptFamily_eq_cells K huv.2, ptFamily_eq_cells K h2.2, cellCount_des a u v k h hv hu]
    · intro hu
      have hl := (lift huv hv hu).2
      have hs := hsim_mulRefl (u := u) (v := v) (k := k) (h := h) hv.1 huv.2
      rw [ptFamily_eq_cells K huv.2, ptFamily_eq_cells K hs, ptFamily_eq_cells K hl.2]
      have hc := cellCount_asc (K := K) a u v k h hv hu
      have hc' : ((Nat.card ↥(XCell K a v ∩ OCell K a u) : ℕ) : ℝ) +
          ((Nat.card ↥(XCell K a (mulRefl v (simple k h)) ∩ OCell K a u) : ℕ) : ℝ) =
          (Fintype.card K : ℝ) *
            (((Nat.card ↥(XCell K a (mulRefl v (simple k h)) ∩
                OCell K a (mulRefl u (simple k h))) : ℕ) : ℝ) +
              ((Nat.card ↥(XCell K a (mulRefl v (simple k h)) ∩ OCell K a u) : ℕ) : ℝ)) := by
        exact_mod_cast hc
      rw [ht]
      linarith
  · intro u v a huv hv
    have h2 := lessA_flatten huv hv
    rw [ptFamily_of_lessA K huv, ptFamily_of_lessA K h2, openTilted_congr huv.1 h2.1]

end TiltedCore

open TiltedCore

theorem pointCount_holds : PointCountClaim := by
  intro n K _ _ u v a hle
  refine ⟨fun a' h' => openTilted_congr h' hle, ?_⟩
  intro L hL t ht
  have heq := ((main_of_lemma3 n (lemma3_of_markedInv n (markedInv_holds n))).2 ℝ t L hL).2
    (ptFamily K) (ptRules K t ht)
  obtain ⟨a', ha'⟩ := exists_lessA u v
  have h1 := congrFun (congrFun (congrFun heq u) v) a'
  rw [ptFamily_of_lessA K ha'] at h1
  unfold pathFamily at h1
  rw [ite_eq_left ha'] at h1
  rw [openTilted_congr hle ha'.1]
  exact h1
