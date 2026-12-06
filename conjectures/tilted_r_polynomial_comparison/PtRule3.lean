import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.PtDefs
import conjectures.tilted_r_polynomial_comparison.Basic
import conjectures.tilted_r_polynomial_comparison.GaleSort
import conjectures.tilted_r_polynomial_comparison.Gale
import conjectures.tilted_r_polynomial_comparison.PtKeys
import conjectures.tilted_r_polynomial_comparison.PtCells
import conjectures.tilted_r_polynomial_comparison.PtLine
import conjectures.tilted_r_polynomial_comparison.PtLineCard
import conjectures.tilted_r_polynomial_comparison.PtCount

/-!
# The point count: the two recurrences for intersections of cells

Plan and proof sketches: `lean_dev/points/PLAN.md`, section "PtRule3".
-/

namespace TiltedCore

open Finset

variable {n : ℕ} {K : Type} [Field K]

/-- `line_cells` and `cell_disjoint` packaged as the four hypotheses of `count_lemma` for the
pair of cells `Cell κ w` (first) and `Cell κ (w s_i)` (second). -/
theorem cell_pair_hyps (κ : Fin n → Fin n → ℕ) (hκ : ∀ k, Function.Injective (κ k))
    (i : Fin n) (h : i.val + 1 < n) (hκi : κ i = κ ⟨i.val + 1, h⟩)
    (w : Perm n) (hw : κ i (w i) < κ i (w ⟨i.val + 1, h⟩)) :
    (Cell (K := K) κ w ∪ Cell κ (mulRefl w (simple i h)) ⊆ {V | IsFlag V}) ∧
    Disjoint (Cell (K := K) κ w) (Cell κ (mulRefl w (simple i h))) ∧
    (∀ x ∈ Cell (K := K) κ w ∪ Cell κ (mulRefl w (simple i h)), ∀ y ∈ {V : Flags K n | IsFlag V},
        Adj i.val x y → y ∈ Cell (K := K) κ w ∪ Cell κ (mulRefl w (simple i h))) ∧
    (∀ x ∈ Cell (K := K) κ w ∪ Cell κ (mulRefl w (simple i h)),
        ∃! y : Flags K n, y ∈ {V : Flags K n | IsFlag V} ∧ Adj i.val x y ∧ y ∈ Cell κ w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro V (hV | hV)
    · exact hV.1
    · exact hV.1
  · rw [Set.disjoint_left]
    intro V h1 h2
    exact mulRefl_ne w (simple i h) (cell_disjoint κ hκ h1 h2).symm
  · intro x hx y hy hxy
    exact (line_cells κ hκ i h hκi w hw x hx).1 y hy hxy
  · intro x hx
    exact (line_cells κ hκ i h hκi w hw x hx).2

theorem card_line_set [Fintype K] (V : Flags K n) (hV : IsFlag V) (i : Fin n)
    (h : i.val + 1 < n) :
    Nat.card {y : Flags K n // y ∈ {V : Flags K n | IsFlag V} ∧ Adj i.val V y} =
      Fintype.card K + 1 :=
  card_line V hV i h

theorem cellCount_des [Fintype K] (a : Fin n → Fin n) (u v : Perm n) (k : Fin n)
    (h : k.val + 1 < n) (hv : IsDesA a v k h) (hu : IsDesA a u k h) :
    Nat.card ↥(XCell K a v ∩ OCell K a u) =
      Nat.card ↥(XCell K a (mulRefl v (simple k h)) ∩ OCell K a (mulRefl u (simple k h))) := by
  have hX := cell_pair_hyps (K := K) (fun k => keyR (a k)) (fun k => keyR_injective (a k)) k h
    (by rw [hv.1]) (mulRefl v (simple k h))
    (by
      have e1 : mulRefl v (simple k h) k = v ⟨k.val + 1, h⟩ :=
        mulRefl_apply_fst v (simple k h)
      have e2 : mulRefl v (simple k h) ⟨k.val + 1, h⟩ = v k :=
        mulRefl_apply_snd v (simple k h)
      rw [e1, e2]
      exact hv.2)
  rw [mulRefl_mulRefl] at hX
  have hO := cell_pair_hyps (K := K) (fun k => revKey (a k)) (fun k => revKey_injective (a k)) k h
    (by rw [hv.1]) u
    (by
      rw [revKey_lt_iff]
      exact hu.2)
  have := count_lemma (α := Flags K n) (Adj k.val) (adj_equivalence k.val) {V | IsFlag V}
    (Fintype.card K) (XCell K a (mulRefl v (simple k h))) (XCell K a v)
    (OCell K a u) (OCell K a (mulRefl u (simple k h)))
    (fun x hx => card_line_set x (hX.1 (Set.mem_of_mem_inter_left hx)) k h)
    hX.1 hO.1 hX.2.1 hO.2.1 hX.2.2.1 hX.2.2.2 hO.2.2.1 hO.2.2.2
  exact this.1

theorem cellCount_asc [Fintype K] (a : Fin n → Fin n) (u v : Perm n) (k : Fin n)
    (h : k.val + 1 < n) (hv : IsDesA a v k h) (hu : IsAscA a u k h) :
    Nat.card ↥(XCell K a v ∩ OCell K a u) +
        Nat.card ↥(XCell K a (mulRefl v (simple k h)) ∩ OCell K a u) =
      Fintype.card K *
        (Nat.card ↥(XCell K a (mulRefl v (simple k h)) ∩ OCell K a (mulRefl u (simple k h))) +
          Nat.card ↥(XCell K a (mulRefl v (simple k h)) ∩ OCell K a u)) := by
  have hX := cell_pair_hyps (K := K) (fun k => keyR (a k)) (fun k => keyR_injective (a k)) k h
    (by rw [hv.1]) (mulRefl v (simple k h))
    (by
      have e1 : mulRefl v (simple k h) k = v ⟨k.val + 1, h⟩ :=
        mulRefl_apply_fst v (simple k h)
      have e2 : mulRefl v (simple k h) ⟨k.val + 1, h⟩ = v k :=
        mulRefl_apply_snd v (simple k h)
      rw [e1, e2]
      exact hv.2)
  rw [mulRefl_mulRefl] at hX
  have hO := cell_pair_hyps (K := K) (fun k => revKey (a k)) (fun k => revKey_injective (a k)) k h
    (by rw [hv.1]) (mulRefl u (simple k h))
    (by
      have e1 : mulRefl u (simple k h) k = u ⟨k.val + 1, h⟩ :=
        mulRefl_apply_fst u (simple k h)
      have e2 : mulRefl u (simple k h) ⟨k.val + 1, h⟩ = u k :=
        mulRefl_apply_snd u (simple k h)
      rw [e1, e2, revKey_lt_iff]
      exact hu.2)
  rw [mulRefl_mulRefl] at hO
  have := count_lemma (α := Flags K n) (Adj k.val) (adj_equivalence k.val) {V | IsFlag V}
    (Fintype.card K) (XCell K a (mulRefl v (simple k h))) (XCell K a v)
    (OCell K a (mulRefl u (simple k h))) (OCell K a u)
    (fun x hx => card_line_set x (hX.1 (Set.mem_of_mem_inter_left hx)) k h)
    hX.1 hO.1 hX.2.1 hO.2.1 hX.2.2.1 hX.2.2.2 hO.2.2.1 hO.2.2.2
  exact this.2

end TiltedCore
