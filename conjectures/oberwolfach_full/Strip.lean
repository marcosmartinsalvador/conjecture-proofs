import conjectures.oberwolfach_full.Join

namespace Ober

/-- A zero prefix is a pass, in which case the second argument counts
both paths. Otherwise the two numbers give the two turn lengths. -/
abbrev Menu := ℕ → ℕ → List ℕ → Prop

/-- A computation from an open path of length u to one of length v.
The middle index contains exactly the tables already closed. -/
inductive Play (A : Menu) : ℕ → List ℕ → ℕ → Prop
  | empty (u) : Play A u [] u
  | pass {u y zs} : A 0 y zs → Play A u zs (u+y)
  | turn {u x y zs} : A x y zs → 0 < x → Play A u ((u+x)::zs) y
  | cat {u L v K z} : Play A u L v → Play A v K z → Play A u (L++K) z
  | perm {u L K v} : Play A u L v → List.Perm L K → Play A u K v

/-- A demand on the set of realised arcs at each cut. At each step,
it will specify the vertices and differences for the two rows. -/
structure Field where
  port : ℕ → Arc
  need : ℕ → List Arc → Prop

namespace Field

def band (f : Field) (j w : ℕ) (E : List Arc) : Prop :=
  ∀ i, j ≤ i → i < j+w → ∃ D, D ⊆ E ∧ f.need i D

def valid (f : Field) (A : Menu) : Prop :=
  ∀ x y zs, A x y zs → ∃ w, 16*w = x+y+zs.sum ∧
  ∀ j, ∃ (l r : Link) (Z : Night), Z.map List.length = zs ∧
    f.band j w (l.arcs ++ r.arcs ++ sides Z) ∧
    (if x=0 then l.src = (f.port j).1 ∧ r.src = (f.port j).2 ∧
      ((l.dst = (f.port (j+w)).1 ∧ r.dst = (f.port (j+w)).2) ∨
       (l.dst = (f.port (j+w)).2 ∧ r.dst = (f.port (j+w)).1)) ∧ l.len+r.len=y
    else l.At (f.port j) ∧ r.At (f.port (j+w)) ∧ l.len=x ∧ r.len=y)

/-- All edges from the strip are chosen before the input path.
This supplies the same representatives on both base nights. -/
def builds (f : Field) (u : ℕ) (L : List ℕ) (v w : ℕ) :=
  ∀ j, ∃ E, f.band j w E ∧
    ∀ p : Link, p.At (f.port j) → p.len = u →
    ∃ (q : Link) (S : Night), q.At (f.port (j+w)) ∧ q.len = v ∧
      S.map List.length = L ∧ p.arcs ++ E ⊆ sides S ++ q.arcs

variable {f : Field} {u v w z b : ℕ} {L K : List ℕ} {A : Menu}

theorem builds.cat (h : f.builds u L v w) (g : f.builds v K z b) :
    f.builds u (L++K) z (w+b) := by
  intro j
  obtain ⟨E,hE,H⟩ := h j
  obtain ⟨D,hD,G⟩ := g (j+w)
  refine ⟨E++D,?_,?_⟩
  · intro i hi hj
    by_cases h : i<j+w
    · obtain ⟨a,hs,t⟩ := hE i hi h
      exact ⟨a,fun e he => List.mem_append_left _ (hs he),t⟩
    · obtain ⟨a,hs,t⟩ := hD i (by omega) (by omega)
      exact ⟨a,fun e he => List.mem_append_right _ (hs he),t⟩
  intro p hp lp
  obtain ⟨q,S,hq,lq,es,a⟩ := H p hp lp
  obtain ⟨r,T,hr,lr,et,c⟩ := G q hq lq
  rw [Nat.add_assoc] at hr
  refine ⟨r,S++T,hr,lr,by rw [List.map_append,es,et],?_⟩
  intro e he
  rw [← List.append_assoc,List.mem_append] at he
  rw [sides,List.flatMap_append,List.mem_append,List.mem_append]
  rcases he with he | he
  · rcases List.mem_append.mp (a he) with h | h
    · exact .inl (.inl h)
    · exact (List.mem_append.mp (c (List.mem_append_left _ h))).imp_left Or.inr
  · exact (List.mem_append.mp (c (List.mem_append_right _ he))).imp_left Or.inr

theorem builds.perm (h : f.builds u L v w) (e : L.Perm K) :
    f.builds u K v w := by
  intro j
  obtain ⟨E,hE,H⟩ := h j
  refine ⟨E,hE,fun p hp lp => ?_⟩
  obtain ⟨q,S,hq,lq,es,a⟩ := H p hp lp
  obtain ⟨T,et,c⟩ := reorder (A:=S) (L:=K) (by rw [es]; exact e)
  exact ⟨q,T,hq,lq,et,fun x hx => List.mem_append.mpr
    ((List.mem_append.mp (a hx)).imp_left (fun h => c h))⟩

theorem assemble (h : f.valid A) (p : Play A u L v) :
    ∃ w, u+16*w = L.sum+v ∧ f.builds u L v w := by
  induction p with
  | empty u =>
    refine ⟨0,by simp,fun j => ⟨[],fun i hi hj => by omega,fun l hl el => ?_⟩⟩
    exact ⟨l,[],hl,el,rfl,by simp [sides]⟩
  | @pass u y zs hA =>
    obtain ⟨w,ew,H⟩ := h 0 y zs hA
    refine ⟨w,by omega,fun j => ?_⟩
    obtain ⟨l,r,Z,hZ,hE,d⟩ := H j
    rw [ite_eq_left rfl] at d
    obtain ⟨hl,hr,t,len⟩ := d
    refine ⟨_,hE,fun p hp lp => ?_⟩
    obtain ⟨q,hq,lq,eq⟩ := Link.extend hp hl hr t
    refine ⟨q,Z,hq,by omega,hZ,?_⟩
    intro e he
    simp only [List.mem_append,eq] at he ⊢
    tauto
  | @turn u x y zs hA hx =>
    obtain ⟨w,ew,H⟩ := h x y zs hA
    refine ⟨w,by rw [List.sum_cons]; omega,fun j => ?_⟩
    obtain ⟨l,r,Z,hZ,hE,d⟩ := H j
    rw [ite_eq_right (by omega)] at d
    obtain ⟨hl,hr,el,er⟩ := d
    refine ⟨_,hE,fun p hp lp => ⟨r,p.loop l::Z,hr,er,?_,?_⟩⟩
    · rw [List.map_cons,Link.loop_len,lp,el,hZ]
    intro e he
    simp only [sides,List.flatMap_cons,List.mem_append,Link.loop_arcs hp hl] at he ⊢
    tauto
  | cat _ _ h₁ h₂ =>
    obtain ⟨w,hw,t⟩ := h₁
    obtain ⟨b,hb,s⟩ := h₂
    exact ⟨w+b,by rw [List.sum_append]; omega, t.cat s⟩
  | perm _ e ih =>
    obtain ⟨w,hw,t⟩ := ih
    exact ⟨w,hw.trans (congrArg (· + _) (total e)),t.perm e⟩

end Field
end Ober
