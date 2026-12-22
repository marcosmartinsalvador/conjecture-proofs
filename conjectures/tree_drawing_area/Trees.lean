import conjectures.tree_drawing_area.Geom

/-! Bookkeeping for trees: vertices and items. -/

namespace TreeDrawingArea

variable {V : Type*} {f g : V → ℤ × ℤ}

@[simp] theorem vsT_node (a : V) (l : List (Tr V)) : vsT (.node a l) = a :: vsF l := by
  simp [vsT]
@[simp] theorem vsF_nil : vsF ([] : List (Tr V)) = [] := by simp [vsF]
@[simp] theorem vsF_cons (t : Tr V) (l) : vsF (t :: l) = vsT t ++ vsF l := by simp [vsF]
@[simp] theorem itT_node (a : V) (l : List (Tr V)) : itT (.node a l) = star a l := by
  simp [itT, star]
@[simp] theorem itE_nil (a : V) : itE a ([] : List (Tr V)) = ∅ := by simp [itE]
@[simp] theorem itE_cons (a : V) (t : Tr V) (l) :
    itE a (t :: l) = ({(a, t.root)} ∪ itT t) ∪ itE a l := by simp [itE]

theorem vsF_eq (l : List (Tr V)) : vsF l = l.flatMap vsT := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih]

@[simp] theorem vsF_append (l l' : List (Tr V)) : vsF (l ++ l') = vsF l ++ vsF l' := by
  simp [vsF_eq]

theorem mem_vsF {l : List (Tr V)} {u : V} : u ∈ vsF l ↔ ∃ t ∈ l, u ∈ vsT t := by
  simp [vsF_eq]

theorem vsF_perm {l l' : List (Tr V)} (h : l.Perm l') : (vsF l).Perm (vsF l') := by
  rw [vsF_eq, vsF_eq]; exact h.flatMap_right _

theorem mem_itE {a : V} {l : List (Tr V)} {e : V × V} :
    e ∈ itE a l ↔ ∃ t ∈ l, e = (a, t.root) ∨ e ∈ itT t := by
  induction l with
  | nil => simp
  | cons t l ih => simp [ih, or_assoc]

theorem itE_perm {a : V} {l l' : List (Tr V)} (h : l.Perm l') : itE a l = itE a l' := by
  ext e; simp only [mem_itE, h.mem_iff]

theorem star_perm {a : V} {l l' : List (Tr V)} (h : l.Perm l') : star a l = star a l' := by
  unfold star; rw [itE_perm h]

theorem star_append (a : V) (l l' : List (Tr V)) : star a (l ++ l') = star a l ∪ star a l' := by
  ext e; simp only [star, Set.mem_union, mem_itE, List.mem_append, Set.mem_singleton_iff]
  constructor
  · rintro (h | ⟨t, h | h, h'⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨t, h, h'⟩)
    · exact Or.inr (Or.inr ⟨t, h, h'⟩)
  · rintro ((h | ⟨t, h, h'⟩) | (h | ⟨t, h, h'⟩))
    · exact Or.inl h
    · exact Or.inr ⟨t, Or.inl h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, Or.inr h, h'⟩

theorem root_mem_vsT (t : Tr V) : t.root ∈ vsT t := by
  cases t; simp [Tr.root]

theorem root_mem_itT (t : Tr V) : (t.root, t.root) ∈ itT t := by
  cases t; simp [Tr.root, star]

theorem self_mem_star (a : V) (l : List (Tr V)) : (a, a) ∈ star a l := by simp [star]

theorem wT_node (a : V) (l : List (Tr V)) : wT (.node a l) = wF l + 1 := by simp [wT, wF]
@[simp] theorem wF_nil : wF ([] : List (Tr V)) = 0 := by simp [wF]
@[simp] theorem wF_cons (t : Tr V) (l) : wF (t :: l) = wT t + wF l := by simp [wF, wT]
@[simp] theorem wF_append (l l' : List (Tr V)) : wF (l ++ l') = wF l + wF l' := by simp [wF]
theorem wT_pos (t : Tr V) : 0 < wT t := by cases t; simp [wT_node]
theorem wF_perm {l l' : List (Tr V)} (h : l.Perm l') : wF l = wF l' := (vsF_perm h).length_eq
theorem wT_le_wF {t : Tr V} {l : List (Tr V)} (h : t ∈ l) : wT t ≤ wF l := by
  induction l with
  | nil => simp at h
  | cons s l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := ih h; simp; omega

/-- the ends of an item of a tree are vertices of the tree -/
theorem itT_ends : ∀ (n : ℕ) (t : Tr V), wT t ≤ n → ∀ e ∈ itT t, e.1 ∈ vsT t ∧ e.2 ∈ vsT t := by
  intro n
  induction n with
  | zero => intro t h; have := wT_pos t; omega
  | succ n ih =>
    intro t h e he
    cases t with
    | node a l =>
      rw [itT_node, star, Set.mem_union, mem_itE] at he
      rw [vsT_node]
      rcases he with he | ⟨t, ht, rfl | he⟩
      · simp only [Set.mem_singleton_iff] at he; subst he; simp
      · exact ⟨by simp, List.mem_cons_of_mem _ (mem_vsF.2 ⟨t, ht, root_mem_vsT t⟩)⟩
      · have h2 : wT t ≤ n := by
          have := wT_le_wF ht; rw [wT_node] at h; omega
        have := ih t h2 e he
        exact ⟨List.mem_cons_of_mem _ (mem_vsF.2 ⟨t, ht, this.1⟩),
          List.mem_cons_of_mem _ (mem_vsF.2 ⟨t, ht, this.2⟩)⟩

theorem itT_mem {t : Tr V} {e : V × V} (he : e ∈ itT t) : e.1 ∈ vsT t ∧ e.2 ∈ vsT t :=
  itT_ends _ t le_rfl e he

/-- the three kinds of items of a star -/
theorem star_mem {a : V} {l : List (Tr V)} {e : V × V} (he : e ∈ star a l) :
    e = (a, a) ∨ (e.1 = a ∧ e.2 ∈ vsF l) ∨ (e.1 ∈ vsF l ∧ e.2 ∈ vsF l) := by
  rw [star, Set.mem_union, mem_itE] at he
  rcases he with he | ⟨t, ht, rfl | he⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl ⟨rfl, mem_vsF.2 ⟨t, ht, root_mem_vsT t⟩⟩)
  · have := itT_mem he
    exact Or.inr (Or.inr ⟨mem_vsF.2 ⟨t, ht, this.1⟩, mem_vsF.2 ⟨t, ht, this.2⟩⟩)

theorem star_ends {a : V} {l : List (Tr V)} {e : V × V} (he : e ∈ star a l) :
    e.1 ∈ a :: vsF l ∧ e.2 ∈ a :: vsF l := by
  rcases star_mem he with rfl | ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [*]

@[simp] theorem vsP_nil : vsP ([] : Cat V) = [] := rfl
@[simp] theorem vsP_cons (p) (K : Cat V) : vsP (p :: K) = p.1 :: (vsF p.2 ++ vsP K) := rfl
@[simp] theorem vsP_append (K K' : Cat V) : vsP (K ++ K') = vsP K ++ vsP K' := by
  induction K with
  | nil => rfl
  | cons p K ih => simp [ih]
@[simp] theorem wP_nil : wP ([] : Cat V) = 0 := rfl
@[simp] theorem wP_cons (p) (K : Cat V) : wP (p :: K) = 1 + wF p.2 + wP K := by
  simp [wP, wF]; omega
@[simp] theorem wP_append (K K' : Cat V) : wP (K ++ K') = wP K + wP K' := by simp [wP]

theorem itP_ends : ∀ (K : Cat V), ∀ e ∈ itP K, e.1 ∈ vsP K ∧ e.2 ∈ vsP K
  | [], e, he => by simp [itP] at he
  | [p], e, he => by
    have := star_ends he
    simpa using this
  | p :: q :: K, e, he => by
    have key : ∀ u, (u ∈ p.1 :: vsF p.2 ∨ u ∈ vsP (q :: K)) → u ∈ vsP (p :: q :: K) := by
      intro u hu
      rcases hu with hu | hu
      · rcases List.mem_cons.1 hu with rfl | hu
        · simp
        · rw [vsP_cons]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hu)
      · rw [vsP_cons]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hu)
    simp only [itP, Set.mem_union, Set.mem_singleton_iff] at he
    rcases he with (he | rfl) | he
    · have := star_ends he
      exact ⟨key _ (Or.inl this.1), key _ (Or.inl this.2)⟩
    · exact ⟨key _ (Or.inl (by simp)), key _ (Or.inr (by simp))⟩
    · have := itP_ends (q :: K) e he
      exact ⟨key _ (Or.inr this.1), key _ (Or.inr this.2)⟩

theorem itP_head (p) (K : Cat V) : (p.1, p.1) ∈ itP (p :: K) := by
  cases K with
  | nil => exact self_mem_star _ _
  | cons q K => exact Or.inl (Or.inl (self_mem_star _ _))

/-- gluing two caterpillars by one edge -/
theorem itP_append (K : Cat V) (p q) (K' : Cat V) :
    itP ((K ++ [p]) ++ q :: K') = itP (K ++ [p]) ∪ {(p.1, q.1)} ∪ itP (q :: K') := by
  induction K with
  | nil => simp [itP]
  | cons r K ih =>
    cases K with
    | nil =>
      simp only [List.nil_append, List.cons_append] at *
      simp only [itP, Set.union_assoc]
    | cons s K =>
      simp only [List.cons_append] at *
      simp only [itP] at *
      rw [ih]; simp only [Set.union_assoc]

theorem itP_last (K : Cat V) (p) : (p.1, p.1) ∈ itP (K ++ [p]) := by
  cases K with
  | nil => exact itP_head _ _
  | cons r K =>
    obtain ⟨K', q, h⟩ : ∃ K' q, r :: K = K' ++ [q] :=
      ⟨(r :: K).dropLast, (r :: K).getLast (by simp), (List.dropLast_append_getLast (by simp)).symm⟩
    rw [h, itP_append]
    exact Or.inr (itP_head _ _)

end TreeDrawingArea
