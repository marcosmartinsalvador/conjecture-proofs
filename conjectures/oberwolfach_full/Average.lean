import conjectures.oberwolfach_full.Load

namespace Ober

variable {A : Menu} {a b B r u : ℕ} {E J H L : List ℕ}

/-- The final table has at least 44 seats. If the short tables run out
early, we can discard the average condition on the remaining tables. -/
theorem Fares.close (f : Fares A B E) (c : Certified A a b []) (endB : B+b ≤ 47)
    (hu : u ≤ B) (hr : 44 ≤ r) (hosts : ∀ h ∈ H, 32 ≤ h) (jobs : Queue E J)
    (avg : J=[] ∨ 44*(H.length+J.length+1) ≤ H.sum+J.sum+r)
    (eq : (u+b)%16=(H.sum+J.sum+r)%16) : Close A b u (H++(J++[r])) := by
  induction H generalizing u J with
  | nil =>
    obtain ⟨x,hx,p⟩ := f.batch jobs
    obtain ⟨w,ew⟩ := (p u).balance c
    simp only [List.sum_nil,List.length_nil] at eq avg
    apply Close.pre _ (p u)
    apply Close.last f.unit
    · rcases avg with rfl|avg
      · simp at hx; omega
      omega
    · omega
  | cons h H ih =>
    obtain ⟨P,K,rfl,hp,hk⟩ := load h J
    obtain ⟨p,q,_⟩ := jobs.split
    obtain ⟨v,hv,t⟩ := f.gap hu (hosts h (by simp)) p hp
    obtain ⟨w,ew⟩ := t.balance c
    simp only [List.sum_cons,List.sum_append,List.length_cons,List.length_append,
      List.append_eq_nil_iff] at avg eq ew
    have e : K=[] ∨ 44*(H.length+K.length+1) ≤ H.sum+K.sum+r := by
      rcases avg with ⟨_,hk⟩|avg
      · exact .inl hk
      rcases hk with hk|hk
      · exact .inl hk
      exact .inr (by omega)
    have z := ih hv (fun _ hx => hosts _ (List.mem_cons_of_mem _ hx)) q e (by omega)
    apply (z.pre t).perm
    simp only [List.cons_append,List.append_assoc]
    exact .cons _ (List.perm_append_comm_assoc _ _ _)

theorem split_jobs (E : List ℕ) (small : ∀ x ∈ L, 3 ≤ x) :
    ∃ H J, (H++J).Perm L ∧ (∀ h ∈ H, 32 ≤ h) ∧ Queue E J := by
  let H := L.filter (fun x => decide (32 ≤ x))
  let T := L.filter (fun x => !decide (32 ≤ x))
  let C := T.filter (fun x => decide (x ∉ E))
  let F := T.filter (fun x => !decide (x ∉ E))
  have p : (H++T).Perm L := List.filter_append_perm _ _
  have s : (C++F).Perm T := List.filter_append_perm _ _
  have cheap : ∀ x ∈ C, x ∉ E := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have high : ∀ x ∈ F, x ∈ E := by simp [F]
  have allpairs (X : List ℕ) : X.Pairwise (fun _ _ => True) := by
    induction X with
    | nil => exact .nil
    | cons x X ih => exact List.pairwise_cons.mpr ⟨fun _ _ => trivial,ih⟩
  refine ⟨H,C++F,((s.append_left H).trans p),?_,?_,?_⟩
  · intro h hh
    exact of_decide_eq_true (List.mem_filter.mp hh).2
  · intro d hd
    have ht := s.mem_iff.mp hd
    simp [T] at ht
    exact ⟨small d ht.1,by omega⟩
  · exact List.pairwise_append.mpr ⟨(allpairs C).imp_of_mem
      (fun h _ _ e => False.elim (cheap _ h e)),(allpairs F).imp_of_mem
      (fun _ h _ _ => high _ h),fun _ _ _ h _ => high _ h⟩

theorem Fares.average (f : Fares A B E) (c : Certified A a b [])
    (ha : a ≤ B) (hb : B+b ≤ 47) (ne : L ≠ []) (small : ∀ x ∈ L, 3 ≤ x)
    (avg : 44*L.length ≤ L.sum) (eq : (a+b)%16=L.sum%16) : OP L := by
  have pos : 0 < L.length := List.length_pos_iff.mpr ne
  have big : ∃ r ∈ L, 44 ≤ r := by
    by_contra! h
    have bound : L.sum ≤ 43*L.length := by
      clear ne avg pos small eq
      induction L with
      | nil => simp
      | cons x L ih =>
        have a := h x (by simp)
        have b := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
        rw [List.sum_cons,List.length_cons]
        omega
    omega
  obtain ⟨r,hr,large⟩ := big
  obtain ⟨X,Y,rfl⟩ := List.mem_iff_append.mp hr
  have p : ((X++Y)++[r]).Perm (X++r::Y) :=
    List.perm_append_comm.trans (List.perm_middle (l₁:=X) (l₂:=Y) (a:=r)).symm
  obtain ⟨H,J,s,h,q⟩ := split_jobs (L:=X++Y) E
    (fun x hx => small x (p.mem_iff.mp (List.mem_append_left _ hx)))
  have t : (H++(J++[r])).Perm (X++r::Y) := by
    rw [← List.append_assoc]
    exact (s.append_right _).trans p
  apply finish c (by omega)
  rw [← t.length_eq,← total t] at avg
  rw [← total t] at eq
  simp only [List.sum_append,List.sum_cons,List.sum_nil,List.length_append,
    List.length_cons,List.length_nil] at avg eq
  exact (f.close c hb ha large h q (.inr (by omega)) (by omega)).place
    (by rw [List.append_nil]; exact t)

end Ober
