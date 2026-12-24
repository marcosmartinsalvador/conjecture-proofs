import Mathlib
import conjectures.berge_side_arcs.Statement
import conjectures.berge_side_arcs.Cycles

/-!
The acyclic digraph `H`: a digraph `A` without side arcs and without cycles, together with all
the side arcs `u → v` that do not close a cycle with `A`. When no cycle ties two long paths
together, `H` has no cycle.
-/

namespace BergeSideArcs

open Relation Classical

variable {V : Type}

/-- A side arc into some path of `P`. -/
def Side (k : ℕ) (P : Finset (List V)) (u v : V) : Prop := ∃ p ∈ P, SideArc k p u v

/-- The digraph `A` and the side arcs that do not close a cycle with `A`. -/
def Hrel (adj A : V → V → Prop) (k : ℕ) (P : Finset (List V)) (u v : V) : Prop :=
  A u v ∨ (adj u v ∧ Side k P u v ∧ ¬ ReflTransGen A v u)

theorem mem_of_sideArc {k : ℕ} {p : List V} {u v : V} (h : SideArc k p u v) : v ∈ p := by
  obtain ⟨_, w, hw, _⟩ := h
  exact hw.subset (by simp)

theorem reach_on_path {A : V → V → Prop} {p : List V} (hp : p.IsChain A) {z x : V}
    (hz : z ∈ p) (hx : x ∈ p) (h : p.idxOf z ≤ p.idxOf x) : ReflTransGen A z x := by
  have h1 : p.IsChain (TransGen A) := hp.imp fun _ _ h => TransGen.single h
  have h2 := List.pairwise_iff_getElem.1 h1.pairwise
  have hz' := List.idxOf_lt_length_iff.2 hz
  have hx' := List.idxOf_lt_length_iff.2 hx
  rcases Nat.lt_or_ge (p.idxOf z) (p.idxOf x) with h3 | h3
  · have := h2 _ _ hz' hx' h3
    rw [List.getElem_idxOf, List.getElem_idxOf] at this
    exact this.to_reflTransGen
  · have h4 : p.idxOf z = p.idxOf x := le_antisymm h h3
    rw [(List.idxOf_inj hz).1 h4]

theorem hrel_acyclic {adj A : V → V → Prop} {k : ℕ} {P : Finset (List V)}
    (hno : NoCycleTiesTwoLongPaths adj k P)
    (hA : ∀ u v, A u v → adj u v) (hAac : ∀ v, ¬ TransGen A v v)
    (hPA : ∀ p ∈ P, p.IsChain A) : ∀ v, ¬ TransGen (Hrel adj A k P) v v := by
  intro v0 hv0
  obtain ⟨n, c, hc, hper, hinj⟩ := exists_periodic hv0
  have hHadj : ∀ u v, Hrel adj A k P u v → adj u v := fun u v h => h.elim (hA u v) fun h => h.1
  have hmod : ∀ m, c (m % (n + 1)) = c m := fun m =>
    Function.Periodic.map_mod_nat (f := c) hper m
  -- all side arcs on the cycle enter the same path
  have hsame : ∀ p ∈ P, ∀ q ∈ P, ∀ i j, SideArc k p (c i) (c (i + 1)) →
      SideArc k q (c j) (c (j + 1)) → p = q := by
    intro p hp q hq i j hi hj
    have hval : ∀ i : Fin (n + 1), c (i + 1 : Fin (n + 1)).val = c (i.val + 1) := by
      intro i
      rw [Fin.val_add, ← hmod (i.val + 1), Fin.val_one', Nat.add_mod_mod]
    have hlt : ∀ i, i % (n + 1) < n + 1 := fun i => Nat.mod_lt i (Nat.succ_pos n)
    have hstep : ∀ i, c (i % (n + 1) + 1) = c (i + 1) := by
      intro i; rw [← hmod (i % (n + 1) + 1), Nat.mod_add_mod, hmod]
    refine hno n (fun i => c i.val) ?_ ?_ p hp q hq ⟨i % (n + 1), hlt i⟩ ⟨j % (n + 1), hlt j⟩ ?_ ?_
    · intro i j h
      exact Fin.ext (hinj _ (by omega) _ (by omega) h)
    · intro i
      simp only [hval]
      exact hHadj _ _ (hc _)
    · simp only [hval, hmod, hstep]; exact hi
    · simp only [hval, hmod, hstep]; exact hj
  -- some arc of the cycle is not in `A`
  have hex : ∃ i, ¬ A (c i) (c (i + 1)) := by
    by_contra hall
    push Not at hall
    have hreach : ∀ m, TransGen A (c 0) (c (m + 1)) := by
      intro m
      induction m with
      | zero => exact TransGen.single (hall 0)
      | succ m ih => exact ih.tail (hall (m + 1))
    have := hreach n
    rw [show c (n + 1) = c 0 by simpa using hper 0] at this
    exact hAac _ this
  obtain ⟨i0, hi0⟩ := hex
  obtain ⟨p, hp, hpS⟩ := ((hc i0).resolve_left hi0).2.1
  -- the last vertex of `p` on the cycle
  obtain ⟨x, ⟨hxp, m, hm⟩, hmax⟩ := Set.exists_max_image {x | x ∈ p ∧ ∃ m, c m = x}
    (fun x => p.idxOf x) ((List.finite_toSet p).subset fun x hx => hx.1)
    ⟨c (i0 + 1), mem_of_sideArc hpS, i0 + 1, rfl⟩
  have hret : ∃ j, c (m + (j + 1)) ∈ p := ⟨n, by rw [hper, hm]; exact hxp⟩
  obtain ⟨hj1, hj2⟩ := And.intro (Nat.find_spec hret) fun i => Nat.find_min (H := hret) (m := i)
  set j := Nat.find hret
  have hfwd : ∀ i ≤ j, ReflTransGen A (c m) (c (m + i)) := by
    intro i
    induction i with
    | zero => intro _; exact ReflTransGen.refl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).tail ?_
      by_contra hn
      obtain ⟨q, hq, hqS⟩ := ((hc (m + i)).resolve_left hn).2.1
      have hqp := hsame p hp q hq i0 (m + i) hpS hqS
      subst hqp
      exact hj2 i (by omega) (mem_of_sideArc hqS)
  have hback : ReflTransGen A (c (m + (j + 1))) (c m) := by
    rw [hm]
    exact reach_on_path (hPA p hp) hj1 hxp (hmax _ ⟨hj1, _, rfl⟩)
  have hall := hback.trans (hfwd j le_rfl)
  rcases hc (m + j) with h | h
  · exact hAac _ (TransGen.tail' hall h)
  · exact h.2.2 hall

end BergeSideArcs
