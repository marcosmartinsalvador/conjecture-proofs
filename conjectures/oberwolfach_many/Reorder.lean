import conjectures.oberwolfach_many.Assembly

namespace Ober

theorem reorder {l u : List ℕ} (p : l.Perm u) (S : Night) (h : S.map List.length = l) :
    ∃ T : Night, S.Perm T ∧ T.map List.length = u := by
  induction p generalizing S with
  | nil => exact ⟨_, .refl _, h⟩
  | cons a _ ih =>
    cases S with
    | nil => simp at h
    | cons t ts =>
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨T,ht,e⟩ := ih ts h.2
      exact ⟨t::T,ht.cons _,by rw [List.map_cons,e,h.1]⟩
  | swap x y l =>
    match S with
    | [] | [_] => simp at h
    | t::s::ts =>
      simp only [List.map_cons,List.cons.injEq] at h
      exact ⟨s::t::ts,List.Perm.swap _ _ _,by simp [h.1,h.2.1,h.2.2]⟩
  | trans _ _ ih jh =>
    obtain ⟨T,ht,e⟩ := ih _ h
    obtain ⟨U,hu,f⟩ := jh _ e
    exact ⟨U,ht.trans hu,f⟩

theorem same_sum {l u : List ℕ} (p : l.Perm u) : l.sum = u.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem OP.reorder {a b c d x y z w : ℕ} (h : OP a b c d)
    (p : [a,b,c,d].Perm [x,y,z,w]) : OP x y z w := by
  have eq : a+b+c+d = x+y+z+w := by simpa [← Nat.add_assoc] using same_sum p
  have one (S : Night) : ∃ T : Night, S.Perm T ∧
      (Seating a b c d S → Seating x y z w T) := by
    by_cases b : Seating a b c d S
    · obtain ⟨T,ht,e⟩ := Ober.reorder p S b.1
      refine ⟨T,ht,fun _ => ⟨e,?_⟩⟩
      rw [← eq]
      exact ht.flatten.symm.trans b.2
    exact ⟨_,.refl _,fun k => (b k).elim⟩
  choose f hf using one
  obtain ⟨days,m,len,hs,hm,nd,cover⟩ := h
  have hp : (days.flatMap sides).Perm ((days.map f).flatMap sides) := by
    rw [List.flatMap_map]
    exact (List.Perm.refl _).flatMap fun S _ => (hf S).1.flatMap_right circle
  refine ⟨days.map f,m,by rw [List.length_map,len,eq],?_,eq ▸ hm,hp.nodup_iff.mp nd,?_⟩
  · intro T ht
    obtain ⟨S,hs',rfl⟩ := List.mem_map.mp ht
    exact (hf S).2 (hs S hs')
  intro i hi j hj
  rw [← hp.mem_iff]
  apply cover <;> omega

end Ober
