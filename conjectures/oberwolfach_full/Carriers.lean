import conjectures.oberwolfach_full.Packing

namespace Ober

private theorem next_host (bins : List ℕ) (h : 44*bins.length < bins.sum) :
    ∃ x rest, bins.Perm (x::rest) ∧ 45 ≤ x ∧ bins.sum = x + rest.sum := by
  induction bins with
  | nil => simp at h
  | cons a xs ih =>
    by_cases g : 45 ≤ a
    · exact ⟨a,xs,.refl _,g, List.sum_cons⟩
    simp only [List.sum_cons, List.length_cons] at h
    obtain ⟨x,rest,e,b,hs⟩ := ih (by omega)
    refine ⟨x,a::rest,(e.cons a).trans (.swap _ _ _),b,?_⟩
    simp only [List.sum_cons]
    omega

theorem booking : CarrierAllocation := by
  intro rate reserve a bins jobs hr hrmax ha hj h
  induction jobs generalizing a bins with
  | nil => exact .done ha
  | cons j jobs ih =>
    obtain ⟨lo,hi,cost⟩ := hj j (by simp)
    have h' : ∀ q ∈ jobs, 3 ≤ q.1 ∧ q.1 < 32 ∧ q.1+q.2 ≤ rate :=
      fun q hq => hj q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at h
    by_cases ok : 44*bins.length < bins.sum
    · obtain ⟨x,rest,e,hx,hs⟩ := next_host bins ok
      have len := e.length_eq
      refine .ordinary e hx (by omega) (ih _ _ ha h' ?_)
      simp only [List.sum_cons,List.length_cons,Nat.mul_succ] at len ⊢
      omega
    · have ub : (jobs.map Prod.fst).sum ≤ rate*jobs.length := by
        clear h ih hj
        induction jobs with
        | nil => simp
        | cons z zs hz =>
          have := hz (fun p hp => h' p (List.mem_cons_of_mem _ hp))
          have := (h' z (by simp)).2.1
          simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
          omega
      exact .anchor (by omega) (ih _ _ (by omega) h' (by omega))

private theorem run {f : Moves} {B cap : ℕ} (h : Options f B cap) (gaps : List Gap)
    (hs : ∀ g ∈ gaps, Sized g.1 g.2) (u : ℕ) (hu : u ≤ B) :
    ∃ z, Route f u gaps z ∧ z ≤ B ∧
      ((gaps.map (fun g => g.1+g.2)).sum + z)%16 = u%16 := by
  induction gaps generalizing u with
  | nil => exact ⟨u,.nil _,hu,by simp⟩
  | cons g gaps ih =>
    have hg := hs g (by simp)
    unfold Sized at hg
    obtain ⟨x,y,hf,ex,le⟩ := h.2.1 g.2 (by omega) ((g.1+16*B-u)%16) (by omega)
    obtain ⟨hy,em⟩ := h.1 _ _ _ hf
    obtain ⟨z,r,hz,ez⟩ := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp)) y hy
    have e : u+16*((g.1-u-x)/16)+x = g.1 := by split at le <;> omega
    refine ⟨z,?_,hz,?_⟩
    · have t := Route.gap (u:=u) ((g.1-u-x)/16) hf r
      rwa [e] at t
    · simp only [List.map_cons,List.sum_cons]
      omega

theorem route : CarrierPlacement := by
  intro f B cap last gaps h hl hs hc
  let L := 49 + (last-49)%16
  have hd : 49 ≤ L ∧ L < 65 ∧ L ≤ last ∧ L%16 = last%16 := by
    unfold L
    omega
  obtain ⟨x,y,hf,t⟩ := h.2.2 L hd.1 hd.2.1
  obtain ⟨hy,em⟩ := h.1 _ _ _ hf
  obtain ⟨z,r,hz,eq⟩ := run h gaps hs y hy
  have le := t z hz (by omega)
  exact ⟨x,y,z,(last-cap-x-z)/16,hf,r,by omega⟩

theorem splitRoute : SplitPlacement := by
  intro f B cap a b last gaps h ha hb hl hs hc
  obtain ⟨z,r,hz,eq⟩ := run h gaps hs a ha
  exact ⟨z,(last-b-z)/16,r,by omega⟩

end Ober
