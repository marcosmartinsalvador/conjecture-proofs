import conjectures.bipartite_thickness.Fans
import Mathlib.Data.Fintype.EquivFin

namespace BT
open Finset

/-- Assign the indices of a list of pairs to the available layers.
A single prescribed assignment suffices to handle the changed order. -/
theorem deal {N t : ℕ} {move : Prop} {free : Finset ℕ} {need : ℕ → Prop}
    (count : free.card = t) (p : ℕ → ℕ × ℕ)
    (usual : ¬ (move ∧ 0 ∈ free) → ∀ j < t, (p j).2 = (p j).1+1)
    (special : move → 0 ∈ free → ∃ j < t, Gap N True (p j) ∧
      ∀ l < t, l ≠ j → (p l).2 = (p l).1+1)
    (cover : ∀ y < N, need y → ∃ j < t, (p j).1%N = y ∨ (p j).2%N = y) :
    Paired N move free need := by
  classical
  let e := equivOfCardEq (show free.card = (range t).card by rw [count, card_range])
  have matchPairs : ∃ f : ↥free ≃ ↥(range t),
      ∀ i : ↥free, Gap N (move ∧ i.val = 0) (p (f i).val) := by
    by_cases h : move ∧ 0 ∈ free
    · obtain ⟨j,hj,hgap,rest⟩ := special h.1 h.2
      let z : ↥free := ⟨0,h.2⟩
      let w : ↥(range t) := ⟨j,mem_range.mpr hj⟩
      let f := e.trans (Equiv.swap (e z) w)
      have fz : f z = w := Equiv.swap_apply_left _ _
      refine ⟨f, fun i => ?_⟩
      by_cases hi : i = z
      · subst i
        rw [fz]
        simpa [z,w,h.1] using hgap
      · have hn : i.val ≠ 0 := fun he => hi (Subtype.ext he)
        have ne : (f i).val ≠ j := by
          intro eq
          exact hi (f.injective (fz.symm ▸ (show f i = w from Subtype.ext eq)))
        exact Or.inl ⟨rest _ (mem_range.mp (f i).property) ne, fun hh => (hn hh.2).elim⟩
    · refine ⟨e, fun i => Or.inl ⟨usual h _ (mem_range.mp (e i).property), ?_⟩⟩
      exact fun hh => (h ⟨hh.1, hh.2 ▸ i.property⟩).elim
  obtain ⟨f,hf⟩ := matchPairs
  refine ⟨fun i => if hi : i ∈ free then p (f ⟨i,hi⟩).val else (0,0), ?_, ?_⟩
  · intro i hi
    simpa [hi] using hf ⟨i,hi⟩
  · intro y hy hn
    obtain ⟨j,hj,he⟩ := cover y hy hn
    obtain ⟨i,hi⟩ := f.surjective ⟨j,mem_range.mpr hj⟩
    exact ⟨i.val, i.property, by simpa [i.property,hi] using he⟩

/-- Pair a contiguous even run in order. -/
theorem in_run {start t y N : ℕ} (h : ∃ i < 2*t, (start+i)%N = y) :
    ∃ j < t, (start+2*j)%N = y ∨ (start+2*j+1)%N = y := by
  obtain ⟨i,hi,he⟩ := h
  refine ⟨i/2, by omega, ?_⟩
  rcases (show start+2*(i/2) = start+i ∨ start+2*(i/2)+1 = start+i by omega) with e|e
  · exact Or.inl (by rwa [e])
  · exact Or.inr (by rwa [e])

theorem consecutive {N t u : ℕ} {move : Prop} {free : Finset ℕ} {need : ℕ → Prop}
    (count : free.card = t)
    (safe : move → 0 ∈ free → ∃ j < t, 1 ≤ u+2*j ∧ u+2*j+1 ≤ N-2)
    (cover : ∀ y < N, need y → ∃ i < 2*t, (u+i)%N = y) : Paired N move free need := by
  apply deal count (fun j => (u+2*j,u+2*j+1)) (by intros; rfl)
  · intro hm hz
    obtain ⟨j,hj,he⟩ := safe hm hz
    exact ⟨j,hj,Or.inl ⟨rfl,fun _ => he⟩,by intros; rfl⟩
  · exact fun y hy hn => in_run (cover y hy hn)

end BT
