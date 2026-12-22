import conjectures.oberwolfach_full.Statement

namespace Ober

private theorem chain_exists {turns : List (ℕ × ℕ)} {cap high : ℕ}
    (h : Admissible turns cap high) (sizes : List ℕ)
    (hs : ∀ d ∈ sizes, 32 ≤ d) (p : ℕ × ℕ) (hp : p ∈ turns) :
    ∃ q ∈ turns, Chain turns p.1 sizes q.2 ∧ q.1%16 = (p.1+sizes.sum)%16 := by
  induction sizes generalizing p with
  | nil => exact ⟨p,hp,.one hp,by simp⟩
  | cons d ds ih =>
    obtain ⟨r,hr,er⟩ := h.2.1 ((p.1+d)%16) (by omega)
    have h₁ := (h.1 p hp).2.2
    have h₂ := h.2.2.1 p hp r hr
    have h₃ := hs d (by simp)
    obtain ⟨q,hq,c,e⟩ := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)) r hr
    have fit : p.2 + 16*((d-p.2-r.1)/16) + r.1 = d := by omega
    refine ⟨q,hq,?_,?_⟩
    · have step := Chain.cons ((d-p.2-r.1)/16) (x:=p.1) (y:=p.2) hp c
      rwa [fit] at step
    · rw [List.sum_cons]
      omega

theorem placement : Placement := by
  intro turns cap high last sizes h hl hs hc
  let d := high + (last-high)%16
  have hd : high ≤ d ∧ d < high+16 ∧ d ≤ last ∧ d%16 = last%16 := by
    unfold d
    omega
  obtain ⟨p,hp,f⟩ := h.2.2.2 d hd.1 hd.2.1
  obtain ⟨q,hq,c,e⟩ := chain_exists h sizes hs p hp
  have le := f q hq (by omega)
  have hy := (h.1 q hq).2.2
  exact ⟨p.1,q.2,(last-cap-p.1-q.2)/16,c,by omega⟩

end Ober
