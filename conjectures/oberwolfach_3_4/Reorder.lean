import conjectures.oberwolfach_3_4.Cert

namespace Ober

theorem sum_eq {A B : List ℕ} (h : A.Perm B) : A.sum = B.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem sorted_sizes (L : List ℕ) (h : ∀ d ∈ L, d=3 ∨ d=4) :
    ∃ a b, L.Perm (tables a b) ∧ L.sum = 3*a+4*b := by
  induction L with
  | nil => exact ⟨0,0,.refl [],rfl⟩
  | cons x L ih =>
    obtain ⟨a,b,t,e⟩ := ih (fun d hd => h d (by simp [hd]))
    rcases h x (by simp) with rfl|rfl
    · refine ⟨a+1,b,?_,by rw [List.sum_cons,e]; omega⟩
      simpa only [tables,List.replicate_succ,List.cons_append] using t.cons 3
    · refine ⟨a,b+1,?_,by rw [List.sum_cons,e]; omega⟩
      apply (t.cons 4).trans
      rw [tables, tables, List.replicate_succ]
      exact List.perm_middle.symm

theorem op_perm {L R : List ℕ} (t : L.Perm R) (h : OP R) : OP L := by
  classical
  obtain ⟨days,p,len,seats,hp,_,cover⟩ := h
  have eq := sum_eq t
  have aux (A : Night) : ∃ B : Night, A.Perm B ∧ (Seating R A → Seating L B) := by
    by_cases v : Seating R A
    · have h : Relation.Comp (· = List.map List.length ·) (·.Perm ·) L A := by
        rw [List.eq_map_comp_perm]
        change L.Perm (A.map List.length)
        rw [v.1]
        exact t
      obtain ⟨B,h₁,h₂⟩ := h
      exact ⟨B,h₂.symm,fun _ => ⟨h₁.symm,eq.symm ▸ h₂.flatten.trans v.2⟩⟩
    exact ⟨A,.refl _,fun e => (v e).elim⟩
  choose f hf using aux
  refine of_cover (days.map f) (by rw [List.length_map,eq]; exact len) ?_
    (p:=p) (by rw [eq]; exact hp) ?_
  · intro day hd
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hd
    exact (hf A).2 (seats A hA)
  intro x hx y hy ne nm
  rw [eq] at hx hy
  obtain ⟨A,hA,he⟩ := List.mem_flatMap.mp ((cover x hx y hy).mpr ⟨ne,nm⟩)
  exact List.mem_flatMap.mpr ⟨f A,List.mem_map.mpr ⟨A,hA,rfl⟩,
    ((hf A).1.flatMap (f:=circle) (g:=circle) (fun _ _ => .refl _)).mem_iff.mp he⟩

end Ober
