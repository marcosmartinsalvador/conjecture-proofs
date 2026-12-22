import conjectures.oberwolfach_full.Fares

namespace Ober

def Queue (E J : List ℕ) :=
  (∀ d ∈ J, Short d) ∧ J.Pairwise (fun d e => d ∈ E → e ∈ E)

variable {A : Menu} {B h u d : ℕ} {E J K : List ℕ}

theorem Queue.split (q : Queue E (J++K)) :
    Queue E J ∧ Queue E K ∧ ∀ d ∈ J, ∀ e ∈ K, d ∈ E → e ∈ E := by
  obtain ⟨l,r,c⟩ := List.pairwise_append.mp q.2
  exact ⟨⟨fun _ h => q.1 _ (List.mem_append_left _ h),l⟩,
    ⟨fun _ h => q.1 _ (List.mem_append_right _ h),r⟩,c⟩

theorem Queue.tail (q : Queue E (d::J)) : Queue E J :=
  ⟨fun _ h => q.1 _ (List.mem_cons_of_mem _ h),q.2.tail⟩

theorem Passes.join {n m : ℕ} (p : Passes A n J) (q : Passes A m K) {s : ℕ}
    (h : n+m ≤ s) : Passes A s (J++K) := by
  obtain ⟨x,hx,p⟩ := p
  obtain ⟨y,hy,q⟩ := q
  exact ⟨x+y,by rw [List.sum_append]; omega,fun u => by
    rw [← Nat.add_assoc]; exact (p u).cat (q _)⟩

/-- Pair consecutive expensive loads. At most one remains unpaired. -/
theorem Fares.batch {J : List ℕ} (f : Fares A B E) (q : Queue E J) :
    Passes A (40*J.length+8) J := by
  match J with
  | [] => exact ⟨0,by decide,fun u => .empty u⟩
  | d::J =>
    have p := f.pay d (q.1 d (by simp))
    by_cases hd : d ∈ E
    · rw [ite_eq_left hd] at p
      match J with
      | [] => exact p
      | e::J =>
        have he := (List.pairwise_cons.mp q.2).1 e (by simp) hd
        exact (f.pair d hd e he).1.join (f.batch q.tail.tail) (by simp; omega)
    rw [ite_eq_right hd] at p
    exact p.join (f.batch q.tail) (by simp; omega)

/-- Load a maximal initial segment. The last job may use the turn itself. -/
theorem load (h : ℕ) (L : List ℕ) :
    ∃ J K, L = J++K ∧
      (J=[] ∨ ∃ P d, J=P++[d] ∧ 45+44*P.length ≤ h+P.sum) ∧
      (K=[] ∨ h+J.sum ≤ 44*(J.length+1)) := by
  induction L generalizing h with
  | nil => exact ⟨[],[],rfl,.inl rfl,.inl rfl⟩
  | cons d L ih =>
    by_cases low : h<45
    · exact ⟨[],d::L,rfl,.inl rfl,.inr (by simp; omega)⟩
    obtain ⟨J,K,rfl,hj,hk⟩ := ih (h+d-44)
    refine ⟨d::J,K,rfl,.inr ?_,?_⟩
    · rcases hj with rfl|⟨P,e,rfl,le⟩
      · exact ⟨[],d,rfl,by simp; omega⟩
      exact ⟨d::P,e,rfl,by rw [List.length_cons,List.sum_cons]; omega⟩
    · rw [List.length_cons,List.sum_cons]
      rcases hk with hk|hk
      · exact .inl hk
      exact .inr (by omega)

theorem Fares.gap (f : Fares A B E) (hu : u ≤ B) (hh : 32 ≤ h) (q : Queue E J)
    (bound : J=[] ∨ ∃ P d, J=P++[d] ∧ 45+44*P.length ≤ h+P.sum) :
    ∃ v ≤ B, Play A u (h::J) v := by
  rcases bound with rfl|⟨P,d,rfl,le⟩
  · exact f.plain u h (by omega)
  obtain ⟨qp,qd,ordered⟩ := q.split
  have tight : Passes A (44*P.length) P ∨ ∃ e ∈ E, P=[e] := by
    by_cases hp : 2 ≤ P.length
    · obtain ⟨x,hx,p⟩ := f.batch qp
      exact .inl ⟨x,by omega,p⟩
    match P with
    | [] => exact .inl ⟨0,by decide,fun u => .empty u⟩
    | [e] =>
      by_cases he : e ∈ E
      · exact .inr ⟨e,he,rfl⟩
      obtain ⟨x,hx,p⟩ := f.pay e (qp.1 e (by simp))
      rw [ite_eq_right he] at hx
      exact .inl ⟨x,by change x+[e].sum ≤ 44; omega,p⟩
    | _::_::_ => simp at hp
  rcases tight with ⟨x,hx,p⟩|⟨e,he,rfl⟩
  · obtain ⟨v,hv,t⟩ := f.single d (qd.1 d (by simp)) (u+x) h (by omega)
    exact ⟨_,hv,((p u).cat t).perm List.perm_middle⟩
  · have hd := ordered e (by simp) d (by simp) he
    simp only [List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at le
    exact (f.pair e he d hd).2 u h (by omega)

end Ober
