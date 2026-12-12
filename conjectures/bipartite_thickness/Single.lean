import conjectures.bipartite_thickness.Neighbours

namespace BT
open Finset

/-- Among the first three disjoint pairs, one starts between 1 and N-3
on the usual circle. Hence that gap survives moving column zero. -/
theorem safe_three {u N : ℕ} (hn : 10 ≤ N) :
    ∃ j < 3, 1 ≤ (u+2*j)%N ∧ (u+2*j)%N+1 ≤ N-2 := by
  have ht := Nat.mod_lt u (show 0 < N by omega)
  suffices ∃ j < 3, 1 ≤ (u%N+2*j)%N ∧ (u%N+2*j)%N+1 ≤ N-2 by
    simpa using this
  by_cases h : u%N = 0
  · refine ⟨1,by omega,?_⟩
    rw [h, Nat.mod_eq_of_lt (by omega : 0+2*1 < N)]
    omega
  by_cases h' : u%N ≤ N-3
  · exact ⟨0,by omega,by simp; omega⟩
  refine ⟨2,by omega,?_⟩
  rw [Nat.mod_eq_sub_mod (by omega : u%N+2*2 ≥ N),
    Nat.mod_eq_of_lt (by omega : u%N+2*2-N < N)]
  omega

variable {k a b d s N x q : ℕ}

theorem hub_card (hq : q < 2*k) :
    (range k \ {home k b q}).card = k-1 := by
  rw [sdiff_singleton_eq_erase, card_erase_of_mem (mem_range.mpr (home_lt hq)), card_range]

theorem single (H : Params k a b d s N) (hq : q < 2*k) (u : ℕ)
    {need : ℕ → Prop} (h : ∀ y, need y → ∃ j < d, (u+j)%N = y) :
    Paired N (b%2 = 1) (range k \ {home k b q}) need := by
  let p := fun j => ((u+2*j)%N, (u+2*j)%N+1)
  apply deal (hub_card hq) p (by intros; rfl)
  · intro hm _
    have := (H.odd hm).2
    have := H.size
    obtain ⟨j,hj,h1,h2⟩ := safe_three (u:=u) (N:=N) (by omega)
    exact ⟨j,by omega,Or.inl ⟨rfl,fun _ => ⟨h1,h2⟩⟩,by intros; rfl⟩
  · intro y _ hy
    have hd := H.hd
    obtain ⟨j,hj,hits⟩ := in_run (t := k-1)
      (show ∃ i < 2*(k-1), (u+i)%N = y by rw [show 2*(k-1) = d by omega]; exact h y hy)
    exact ⟨j,hj,by simpa [p] using hits⟩

end BT
