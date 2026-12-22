import conjectures.oberwolfach_full.Statement

namespace Ober

private theorem total_eq {a b : List ℕ} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem find_bin (bins : List ℕ) (h : 28*bins.length < bins.sum) :
    ∃ c rest, bins.Perm (c :: rest) ∧ 29 ≤ c := by
  induction bins with
  | nil => simp at h
  | cons a xs ih =>
    by_cases g : 29 ≤ a
    · exact ⟨a,xs,.refl _,g⟩
    simp only [List.sum_cons, List.length_cons] at h
    obtain ⟨c,rest,e,b⟩ := ih (by omega)
    exact ⟨c,a::rest,(e.cons a).trans (.swap _ _ _),b⟩

private theorem assign (jobs : List (ℕ × ℕ)) (bins : List ℕ)
    (hj : ∀ j ∈ jobs, j.1 ≤ 31 ∧ j.2 ≤ 29 ∧ j.1 + j.2 ≤ 48)
    (h : 28*bins.length + 48*jobs.length ≤ bins.sum + (jobs.map Prod.fst).sum + 16) :
    Fits bins (jobs.map Prod.snd) := by
  induction jobs generalizing bins with
  | nil => exact .empty _
  | cons j jobs ih =>
    have h' : ∀ p ∈ jobs, p.1 ≤ 31 ∧ p.2 ≤ 29 ∧ p.1+p.2 ≤ 48 :=
      fun p hp => hj p (List.mem_cons_of_mem _ hp)
    have ub : (jobs.map Prod.fst).sum ≤ 48*jobs.length := by
      clear h ih hj
      induction jobs with
      | nil => simp
      | cons x xs hxs =>
        have := hxs (fun p hp => h' p (List.mem_cons_of_mem _ hp))
        have := (h' x (by simp)).1
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    obtain ⟨h₁,h₂,h₃⟩ := hj j (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons] at h
    obtain ⟨c,rest,e,b⟩ := find_bin bins (by omega)
    refine .take e (by omega) (ih _ h' ?_)
    have len := e.length_eq
    have eq := total_eq e
    simp only [List.sum_cons,List.length_cons] at len eq ⊢
    omega

theorem allocation : Allocation := by
  intro largest others jobs hl hj h
  have short : (jobs.map Prod.fst).sum ≤ 31*jobs.length := by
    clear h
    induction jobs with
    | nil => simp
    | cons j jobs ih =>
      have := ih (fun p hp => hj p (List.mem_cons_of_mem _ hp))
      have := (hj j (by simp)).1
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have big : 57 ≤ largest := by
    by_contra hn
    have ub : others.sum ≤ 56*others.length := by
      clear h
      induction others with
      | nil => simp
      | cons x xs ih =>
        have := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
        have := (hl x (by simp)).2
        simp only [List.sum_cons,List.length_cons]
        omega
    omega
  have sub : others.sum = (others.map (· - 32)).sum + 32*others.length := by
    clear h
    induction others with
    | nil => simp
    | cons x xs ih =>
      have := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
      have := (hl x (by simp)).1
      simp only [List.sum_cons,List.map_cons,List.length_cons]
      omega
  refine ⟨big,assign jobs _ hj ?_⟩
  simp only [List.sum_cons,List.length_cons,List.length_map]
  omega

end Ober
