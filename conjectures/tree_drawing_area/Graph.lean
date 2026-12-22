import conjectures.tree_drawing_area.Trees

/-! From a tree in the sense of Mathlib to a rooted tree with labelled vertices. -/

namespace TreeDrawingArea

variable {V : Type*}

/-- every vertex is an item -/
theorem diag_mem : ∀ (n : ℕ) (t : Tr V), wT t ≤ n → ∀ u ∈ vsT t, (u, u) ∈ itT t := by
  intro n
  induction n with
  | zero => intro t h; have := wT_pos t; omega
  | succ n ih =>
    rintro ⟨a, l⟩ h u hu
    rw [vsT_node] at hu
    rw [itT_node]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact self_mem_star _ _
    · obtain ⟨s, hs, hu⟩ := mem_vsF.1 hu
      have := wT_le_wF hs
      rw [wT_node] at h
      exact Or.inr (mem_itE.2 ⟨s, hs, Or.inr (ih s (by omega) u hu)⟩)

/-- a new leaf `w` at the vertex `u` -/
theorem attach (u w : V) : ∀ (n : ℕ) (t : Tr V), wT t ≤ n → u ∈ vsT t →
    ∃ t' : Tr V, t'.root = t.root ∧ (vsT t').Perm (w :: vsT t) ∧
      ∀ e, e ∈ itT t' ↔ e ∈ itT t ∨ e = (u, w) ∨ e = (w, w) := by
  intro n
  induction n with
  | zero => intro t h; have := wT_pos t; omega
  | succ n ih =>
    rintro ⟨a, l⟩ h hu
    rw [vsT_node] at hu
    by_cases hua : u = a
    · subst hua
      refine ⟨.node u (.node w [] :: l), rfl, ?_, ?_⟩
      · simp only [vsT_node, vsF_cons, vsF_nil, List.cons_append, List.nil_append]
        exact List.Perm.swap _ _ _
      · intro e
        simp only [itT_node, star, itE_cons, itE_nil, Tr.root, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, or_false]
        tauto
    · obtain ⟨s, hs, hus⟩ := mem_vsF.1 ((List.mem_cons.1 hu).resolve_left hua)
      have h1 := wT_le_wF hs
      rw [wT_node] at h
      obtain ⟨s', k1, k2, k3⟩ := ih s (by omega) hus
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hs
      have p1 : (l1 ++ s :: l2).Perm (s :: (l1 ++ l2)) := List.perm_middle
      refine ⟨.node a (s' :: (l1 ++ l2)), rfl, ?_, ?_⟩
      · rw [vsT_node, vsT_node, vsF_cons]
        have q1 : (vsF (l1 ++ s :: l2)).Perm (vsT s ++ vsF (l1 ++ l2)) := by
          have := vsF_perm p1; rwa [vsF_cons] at this
        have q2 : (vsT s' ++ vsF (l1 ++ l2)).Perm (w :: vsF (l1 ++ s :: l2)) :=
          (k2.append_right _).trans (q1.symm.cons w)
        exact (q2.cons a).trans (List.Perm.swap _ _ _)
      · intro e
        rw [itT_node, itT_node, star_perm p1]
        simp only [star, itE_cons, Set.mem_union, Set.mem_singleton_iff, k1, k3]
        tauto

/-- the graph of the edges of a labelled tree -/
def toG (t : Tr V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u, v) ∈ itT t ∨ (v, u) ∈ itT t)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem reach_root : ∀ (n : ℕ) (t : Tr V), wT t ≤ n → (vsT t).Nodup → ∀ u ∈ vsT t,
    (toG t).Reachable t.root u := by
  intro n
  induction n with
  | zero => intro t h; have := wT_pos t; omega
  | succ n ih =>
    rintro ⟨a, l⟩ h hn u hu
    rw [vsT_node] at hu hn
    rcases List.mem_cons.1 hu with rfl | hu
    · exact SimpleGraph.Reachable.refl _
    · obtain ⟨s, hs, hus⟩ := mem_vsF.1 hu
      have h1 := wT_le_wF hs
      rw [wT_node] at h
      have hns : (vsT s).Nodup := by
        have := (List.nodup_cons.1 hn).2
        rw [vsF_eq] at this
        exact (List.nodup_flatMap.1 this).1 s hs
      have h2 := ih s (by omega) hns u hus
      have hle : toG s ≤ toG (.node a l) := by
        rintro x y ⟨hne, hxy⟩
        refine ⟨hne, ?_⟩
        rw [itT_node]
        rcases hxy with hxy | hxy
        · exact Or.inl (Or.inr (mem_itE.2 ⟨s, hs, Or.inr hxy⟩))
        · exact Or.inr (Or.inr (mem_itE.2 ⟨s, hs, Or.inr hxy⟩))
      have hadj : (toG (.node a l)).Adj a s.root := by
        refine ⟨?_, Or.inl ?_⟩
        · rintro rfl
          exact (List.nodup_cons.1 hn).1 (mem_vsF.2 ⟨s, hs, root_mem_vsT s⟩)
        · rw [itT_node]; exact Or.inr (mem_itE.2 ⟨s, hs, Or.inl rfl⟩)
      exact hadj.reachable.trans (h2.mono hle)

/-- every finite tree is a labelled tree -/
theorem exists_tr [Fintype V] {G : SimpleGraph V} (hG : G.IsTree) :
    ∃ t : Tr V, (vsT t).Nodup ∧ wT t = Fintype.card V ∧ (∀ u, u ∈ vsT t) ∧
      ∀ u v, G.Adj u v → (u, v) ∈ itT t ∨ (v, u) ∈ itT t := by
  classical
  obtain ⟨a⟩ := hG.connected.nonempty
  -- grow a labelled subtree
  have grow : ∀ k : ℕ, k + 1 ≤ Fintype.card V → ∃ t : Tr V, (vsT t).Nodup ∧ wT t = k + 1 ∧
      ∀ e ∈ itT t, e.1 ≠ e.2 → G.Adj e.1 e.2 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨.node a [], by simp, by simp [wT_node], ?_⟩
      intro e he hne
      simp [star] at he
      subst he
      exact absurd rfl hne
    | succ k ih =>
      intro hk
      obtain ⟨t, h1, h2, h3⟩ := ih (by omega)
      -- an edge that leaves the subtree
      obtain ⟨b, hb⟩ : ∃ b, b ∉ vsT t := by
        by_contra h
        push Not at h
        have h4 : (Finset.univ : Finset V) ⊆ (vsT t).toFinset := fun x _ => by simp [h x]
        have h5 := Finset.card_le_card h4
        have h6 := (vsT t).toFinset_card_le
        have h7 : (vsT t).length = k + 1 := h2
        rw [Finset.card_univ] at h5
        omega
      obtain ⟨p⟩ := hG.connected.preconnected t.root b
      obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ vsT t} (root_mem_vsT t) hb
      obtain ⟨t', q1, q2, q3⟩ := attach d.fst d.snd _ t le_rfl hd1
      refine ⟨t', q2.nodup_iff.2 (List.nodup_cons.2 ⟨hd2, h1⟩), ?_, ?_⟩
      · have := q2.length_eq
        have h7 : (vsT t).length = k + 1 := h2
        simp only [List.length_cons] at this
        show (vsT t').length = _
        omega
      · intro e he hne
        rcases (q3 e).1 he with he | rfl | rfl
        · exact h3 e he hne
        · exact d.adj
        · exact absurd rfl hne
  have hc : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨a⟩
  obtain ⟨t, h1, h2, h3⟩ := grow (Fintype.card V - 1) (by omega)
  have h2' : wT t = Fintype.card V := by omega
  have hall : ∀ u, u ∈ vsT t := by
    have h4 : (vsT t).toFinset.card = Fintype.card V := by
      rw [List.toFinset_card_of_nodup h1]; exact h2'
    have h5 := Finset.eq_univ_of_card _ h4
    intro u
    have : u ∈ (vsT t).toFinset := by rw [h5]; simp
    simpa using this
  refine ⟨t, h1, h2', hall, ?_⟩
  -- the labelled tree is connected and inside `G`, hence it is `G`
  have hle : toG t ≤ G := by
    rintro x y ⟨hne, hxy | hxy⟩
    · exact h3 _ hxy hne
    · exact (h3 _ hxy hne.symm).symm
  have hcon : (toG t).Connected := by
    have : Nonempty V := ⟨a⟩
    refine ⟨fun x y => ?_⟩
    exact (reach_root _ t le_rfl h1 x (hall x)).symm.trans (reach_root _ t le_rfl h1 y (hall y))
  have hmin := (SimpleGraph.isTree_iff_minimal_connected.1 hG).le_of_le hcon hle
  intro u v huv
  exact (hmin huv).2

end TreeDrawingArea
