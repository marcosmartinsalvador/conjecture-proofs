import conjectures.bipartite_thickness.Spokes

namespace BT.Frame
open Finset
variable {k a N r : ℕ}

/-- A row has a selected centre in the layers where it has a star.
In its available layers it can use its path instead. -/
theorem fill (F : Frame k a N) {need : ℕ → Prop} {free : Finset ℕ}
    (sub : free ⊆ range k) (paths : Paired N F.move free need)
    (spot : ℕ → ℕ × Bool) (bound : ∀ i, (spot i).1 < N)
    (stars : ∀ y < N, ¬need y → ∃ i < k, i ∉ free ∧ F.core i r (spot i).1 y (spot i).2) :
    Placed (2*k+a) N k F.col F.core r := by
  classical
  obtain ⟨path,hgap,hcover⟩ := paths
  let slot := fun i => F.col i ((path i).1%N)
  let m := 2*k+a
  have hn := F.size
  refine ⟨fun i => if i ∈ free then (slot i,m+r+1)
      else centre m r (spot i).1 (spot i).2, ?_, ?_⟩
  · intro i _
    dsimp only
    split
    · exact ⟨rank_lt (Nat.mod_lt _ (by omega)),Or.inr (Or.inl rfl)⟩
    · refine ⟨bound i,?_⟩
      simp only [Tie,centre,m]
      split <;> omega
  · intro y hy
    by_cases h : need y
    · obtain ⟨i,hi,he⟩ := hcover y hy h
      refine ⟨i,mem_range.mp (sub hi),?_⟩
      simp only [hi,ite_true]
      rcases he with e|e
      · exact ⟨true,Or.inr ⟨rfl,by rw [← e]; rfl⟩⟩
      · refine ⟨false,Or.inr ⟨rfl,?_⟩⟩
        rw [← e]
        exact gap_rank hn (hgap i hi)
    · obtain ⟨i,hi,hf,hc⟩ := stars y hy h
      refine ⟨i,hi,(spot i).2,?_⟩
      simp only [hf,ite_false]
      exact Or.inl ⟨rfl,hc⟩

theorem pole_row (F : Frame k a N) (hr : r < 2*k)
    (paths : Paired N F.move (range k \ {F.home r})
      (fun y => ∃ x < a, F.active x r ∧ (F.arc x r).inside N y)) :
    Placed (2*k+a) N k F.col F.core r := by
  obtain ⟨g,hg,hc⟩ := F.has_slot hr
  apply F.fill sdiff_subset paths (fun _ => (g,page k r)) (fun _ => hg)
  intro y _ h
  exact ⟨F.home r,F.homes r hr, by simp,r,hr,rfl,rfl,Or.inl ⟨rfl,hc,h⟩⟩

theorem extra_row (F : Frame k a N) {busy : Finset ℕ} (hr : r < a)
    (active : ∀ q < 2*k, F.active r q → F.home q ∈ busy)
    (unique : ∀ q < 2*k, ∀ z < 2*k, F.active r q → F.active r z → F.home q = F.home z → q = z)
    (paths : Paired N F.move (range k \ busy)
      (fun y => ¬ ∃ q < 2*k, F.active r q ∧ (F.arc r q).contains N y)) :
    Placed (2*k+a) N k F.col F.core (2*k+r) := by
  classical
  let P := fun i q => q < 2*k ∧ F.active r q ∧ F.home q = i
  let idx := fun i => if e : ∃ q, P i q then e.choose else 0
  have get : ∀ q < 2*k, F.active r q → idx (F.home q) = q := by
    intro q hq h
    have e : ∃ z, P (F.home q) z := ⟨q,hq,h,rfl⟩
    have hi : P (F.home q) (idx (F.home q)) := by simpa [idx,e] using e.choose_spec
    exact unique _ hi.1 q hq hi.2.1 h hi.2.2
  have hn := F.size
  apply F.fill sdiff_subset paths
    (fun i => ((F.arc r (idx i)).left N, page k (idx i))) (fun _ => Nat.mod_lt _ (by omega))
  intro y _ h
  obtain ⟨q,hq,hx,he⟩ := not_not.mp h
  refine ⟨F.home q,F.homes _ hq,fun hf => (mem_sdiff.mp hf).2 (active q hq hx),?_⟩
  rw [get q hq hx]
  exact ⟨q,hq,rfl,rfl,Or.inr ⟨r,rfl,hr,hx,rfl,he⟩⟩

end BT.Frame

namespace BT
open Finset

theorem Fans.realize {k a N : ℕ} (h : Fans k a N) : ∃ L, Covers L (2*k+a) N k := by
  obtain ⟨hn,m,f,t,b,u,hf,hs,hg,hi,hd,hp,hx⟩ := h
  let F : Frame k a N := ⟨m,f,t,b,hn,hf,hs,fun x xa q hq ht => (hg x xa q hq ht).1,hd⟩
  refine from_slots F.compatible (fun _ _ _ hy => rank_lt hy)
    (fun _ _ _ _ _ _ he => rank_inj he) ?_
  intro r hr
  by_cases h : r < 2*k
  · exact F.pole_row h (hp r h)
  · obtain ⟨x,xa,rfl⟩ : ∃ x < a, r = 2*k+x := ⟨r-2*k,by omega,by omega⟩
    exact F.extra_row xa (fun q hq ht => (hg x xa q hq ht).2) (hi x xa) (hx x xa)

end BT
