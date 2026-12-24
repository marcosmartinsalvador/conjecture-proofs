import conjectures.berge_fulkerson_surfaces.Cuts

/-!
# No cycles of length 2, 3 or 4 in a smallest graph without the six matchings
-/

namespace BFS

open Finset Classical

variable {V : Type} [Fintype V]

/-- One or two disjoint edges can always be deleted. -/
theorem del_small {G : Cubic V} {c : ℕ} (M : Min G c) (S : V → Option (Fin 3))
    (hS : ∀ d, S d.1 = some d.2 → S (G.mate d).1 = some (G.mate d).2) (hne : ∃ x, S x ≠ none)
    (hcard : (dels S).card ≤ 4) : G.DelBF S := by
  refine delBF M.faces M.small S hS hne ?_
  intro X hX hX'
  have h3 : 3 ≤ (ct G X).card := cut_three M hX hX'
  have hsplit : ((ct G X).filter (fun d => d ∈ dels S)).card + ((ct G X).filter (fun d => d ∉ dels S)).card =
      (ct G X).card := card_filter_add_card_filter_not _
  have hgoal : (univ.filter fun d : Dart V => d.1 ∈ X ∧ (G.mate d).1 ∉ X ∧ S d.1 ≠ some d.2) =
      (ct G X).filter (fun d => d ∉ dels S) := by
    ext d
    simp [mem_ct, mem_dels, and_assoc]
  rw [hgoal]
  let A := (ct G X).filter (fun d => d ∈ dels S)
  have hA : A.card + A.card ≤ (dels S).card := by
    have h1 : (A.image G.mate).card = A.card := card_image_of_injective _ (mate_inj G)
    have h2 : Disjoint A (A.image G.mate) := by
      rw [disjoint_left]
      intro d hd hd'
      obtain ⟨e, he, rfl⟩ := mem_image.mp hd'
      have a := mem_ct.mp (mem_filter.mp hd).1
      have b := mem_ct.mp (mem_filter.mp he).1
      exact b.2 a.1
    have h3 : A ∪ A.image G.mate ⊆ dels S := by
      intro d hd
      rcases mem_union.mp hd with h | h
      · exact (mem_filter.mp h).2
      · obtain ⟨e, he, rfl⟩ := mem_image.mp h
        exact mem_dels.mpr (hS e (mem_dels.mp (mem_filter.mp he).2))
    have := card_le_card h3
    rw [card_union_of_disjoint h2, h1] at this
    exact this
  by_cases h4 : 4 ≤ (ct G X).card
  · change 2 ≤ _
    have : A.card = ((ct G X).filter (fun d => d ∈ dels S)).card := rfl
    omega
  · have h5 : (ct G X).card = 3 := by omega
    have hA1 : A.card ≤ 1 := by
      rw [card_le_one]
      intro d hd e he
      have d1 := mem_ct.mp (mem_filter.mp hd).1
      have e1 := mem_ct.mp (mem_filter.mp he).1
      have d2 := mem_dels.mp (mem_filter.mp hd).2
      have e2 := mem_dels.mp (mem_filter.mp he).2
      have uniq : ∀ d e : Dart V, S d.1 = some d.2 → S e.1 = some e.2 → d.1 = e.1 → d = e := by
        intro d e h1 h2 h
        rw [h, h2] at h1
        exact Prod.ext h (Option.some.inj h1).symm
      rcases cut_star M hX hX' h5 with h | h
      · obtain ⟨x, hx⟩ := card_eq_one.mp h
        rw [hx, mem_singleton] at d1 e1
        exact uniq d e d2 e2 (d1.1.trans e1.1.symm)
      · obtain ⟨x, hx⟩ := card_eq_one.mp h
        have d3 : (G.mate d).1 ∈ Xᶜ := by simpa using d1.2
        have e3 : (G.mate e).1 ∈ Xᶜ := by simpa using e1.2
        rw [hx, mem_singleton] at d3 e3
        exact mate_inj G (uniq _ _ (hS d d2) (hS e e2) (d3.trans e3.symm))
    have : A.card = ((ct G X).filter (fun d => d ∈ dels S)).card := rfl
    omega

/-- The same for a list of darts. -/
theorem del_pick {G : Cubic V} {c : ℕ} (M : Min G c) (ds : List (Dart V)) (hne : ds ≠ []) (hl : ds.length ≤ 4)
    (h1 : ∀ d ∈ ds, ∀ e ∈ ds, d.1 = e.1 → d = e) (h2 : ∀ d ∈ ds, G.mate d ∈ ds) : G.DelBF (pick ds) := by
  refine del_small M _ ?_ ?_ ?_
  · intro d hd
    rw [pick_iff h1] at hd ⊢
    exact h2 _ hd
  · obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil ds hne
    refine ⟨d.1, ?_⟩
    rw [(pick_iff h1 d.1 d.2).mpr hd]
    simp
  · have : dels (pick ds) ⊆ ds.toFinset := by
      intro d hd
      rw [mem_dels, pick_iff h1] at hd
      simpa using hd
    exact (card_le_card this).trans ((List.toFinset_card_le ds).trans hl)

/-- The third dart at a vertex. -/
theorem third {a b : Dart V} (h : a.1 = b.1) (hab : a ≠ b) :
    ∃ g : Dart V, g.1 = a.1 ∧ g ≠ a ∧ g ≠ b ∧ ∀ e : Dart V, e.1 = a.1 → e = a ∨ e = b ∨ e = g := by
  obtain ⟨x, i⟩ := a
  obtain ⟨y, j⟩ := b
  simp only at h
  subst h
  have hij : i ≠ j := fun h => hab (by rw [h])
  have key : ∀ i j : Fin 3, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide
  obtain ⟨k, h1, h2, h3⟩ := key i j hij
  refine ⟨(x, k), rfl, by simpa using h1, by simpa using h2, ?_⟩
  rintro ⟨z, l⟩ hz
  simp only at hz
  subst hz
  simpa using h3 l

/-- A labelling that is right at every vertex gives the six matchings. -/
theorem mkBF {G : Cubic V} (N : Dart V → Finset (Fin 6)) (hs : ∀ d, N (G.mate d) = N d)
    (hl : ∀ x, ∃ a b g : Dart V, a.1 = x ∧ b.1 = x ∧ g.1 = x ∧ a ≠ b ∧ a ≠ g ∧ b ≠ g ∧
      (N a).card = 2 ∧ (N b).card = 2 ∧ (N g).card = 2 ∧ Part (N a) (N b) (N g)) : G.BF := by
  have all : ∀ x, ∃ a b g : Dart V, a.1 = x ∧ b.1 = x ∧ g.1 = x ∧ (N a).card = 2 ∧ (N b).card = 2 ∧
      (N g).card = 2 ∧ Part (N a) (N b) (N g) ∧ ∀ e : Dart V, e.1 = x → e = a ∨ e = b ∨ e = g := by
    intro x
    obtain ⟨a, b, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hl x
    refine ⟨a, b, g, h1, h2, h3, h7, h8, h9, h10, ?_⟩
    obtain ⟨k, k1, k2, k3, k4⟩ := third (h1.trans h2.symm) h4
    intro e he
    have hg := k4 g (h3.trans h1.symm)
    rcases k4 e (he.trans h1.symm) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases hg with h' | h' | h'
      · exact absurd h'.symm h5
      · exact absurd h'.symm h6
      · exact Or.inr (Or.inr (h.trans h'.symm))
  refine ⟨N, hs, ?_, ?_⟩
  · intro d
    obtain ⟨a, b, g, h1, h2, h3, h7, h8, h9, h10, h11⟩ := all d.1
    rcases h11 d rfl with h | h | h <;> rw [h] <;> assumption
  · intro x i j hij
    obtain ⟨a, b, g, h1, h2, h3, h7, h8, h9, ⟨p1, p2, p3⟩, h11⟩ := all x
    have hne : ((x, i) : Dart V) ≠ (x, j) := by simpa using hij
    rcases h11 (x, i) rfl with h | h | h <;> rcases h11 (x, j) rfl with h' | h' | h' <;> rw [h, h'] <;>
      first
      | exact absurd (h.trans h'.symm) hne
      | exact p1 | exact p2 | exact p3 | exact p1.symm | exact p2.symm | exact p3.symm

/-- What the labelling of the graph without some edges says at a vertex. -/
theorem del_at {G : Cubic V} {ds : List (Dart V)} (h1 : ∀ d ∈ ds, ∀ e ∈ ds, d.1 = e.1 → d = e)
    (h : G.DelBF (pick ds)) : ∃ L : Dart V → Finset (Fin 6), (∀ d, L (G.mate d) = L d) ∧
      (∀ d, d ∉ ds → (L d).card = 2) ∧
      (∀ x, (∀ d ∈ ds, d.1 ≠ x) → ∀ a b g : Dart V, a.1 = x → b.1 = x → g.1 = x → a ≠ b → a ≠ g → b ≠ g →
        Part (L a) (L b) (L g)) ∧
      (∀ d ∈ ds, ∀ a b : Dart V, a.1 = d.1 → b.1 = d.1 → a ≠ d → b ≠ d → L a = L b) := by
  obtain ⟨L, e1, e2, e3, e4⟩ := h
  refine ⟨L, e1, fun d hd => e2 d (fun h => hd ((pick_iff h1 d.1 d.2).mp h)), ?_, ?_⟩
  · intro x hx a b g ha hb hg h1 h2 h3
    have := e3 x (pick_none hx)
    have ea : a = (x, a.2) := Prod.ext ha rfl
    have eb : b = (x, b.2) := Prod.ext hb rfl
    have eg : g = (x, g.2) := Prod.ext hg rfl
    rw [ea, eb, eg]
    exact ⟨this _ _ (fun h => h1 (Prod.ext (ha.trans hb.symm) h)),
      this _ _ (fun h => h2 (Prod.ext (ha.trans hg.symm) h)),
      this _ _ (fun h => h3 (Prod.ext (hb.trans hg.symm) h))⟩
  · intro d hd a b ha hb h1' h2'
    have ea : a = (d.1, a.2) := Prod.ext ha rfl
    have eb : b = (d.1, b.2) := Prod.ext hb rfl
    rw [ea, eb]
    exact e4 d.1 d.2 ((pick_iff h1 _ _).mpr hd) _ _ (fun h => h1' (Prod.ext ha h)) (fun h => h2' (Prod.ext hb h))

theorem ext_part {P : Finset (Fin 6)} (hP : P.card = 2) :
    ∃ Q R : Finset (Fin 6), Q.card = 2 ∧ R.card = 2 ∧ Part P Q R := by
  have h4 : Pᶜ.card = 4 := by rw [card_compl, hP]; rfl
  obtain ⟨Q, hQ, hQ'⟩ := exists_subset_card_eq (show 2 ≤ Pᶜ.card by omega)
  refine ⟨Q, Pᶜ \ Q, hQ', by rw [card_sdiff_of_subset hQ]; omega, ?_, ?_, ?_⟩
  · exact disjoint_compl_right.mono_right hQ
  · exact disjoint_compl_right.mono_right sdiff_subset
  · exact disjoint_sdiff

theorem dart_ex (x : V) : ∃ a b g : Dart V, a.1 = x ∧ b.1 = x ∧ g.1 = x ∧ a ≠ b ∧ a ≠ g ∧ b ≠ g :=
  ⟨(x, 0), (x, 1), (x, 2), rfl, rfl, rfl, by simp, by simp, by simp⟩

/-- No two edges join the same two vertices. -/
theorem no_digon {G : Cubic V} {c : ℕ} (M : Min G c) {d e : Dart V} (h : d.1 = e.1)
    (h' : (G.mate d).1 = (G.mate e).1) : d = e := by
  by_contra hde
  have hl := no_loop M d
  have hmm : G.mate d ≠ G.mate e := fun h => hde (mate_inj G h)
  have hds : ∀ a ∈ [d, G.mate d], ∀ b ∈ [d, G.mate d], a.1 = b.1 → a = b := by
    intro a ha b hb hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact absurd hab.symm hl
    · exact absurd hab hl
    · rfl
  obtain ⟨L, e1, e2, e3, e4⟩ := del_at hds (del_pick M [d, G.mate d] (by simp) (by simp) hds (by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    rcases ha with rfl | rfl
    · right; rfl
    · left; exact G.invol _))
  obtain ⟨f, f1, f2, f3, -⟩ := third h hde
  obtain ⟨g, g1, g2, g3, -⟩ := third h' hmm
  have l1 : L f = L e := e4 d (by simp) f e f1 h.symm f2 (Ne.symm hde)
  have l2 : L g = L e := by
    rw [← e1 e]
    exact e4 (G.mate d) (by simp) g (G.mate e) g1 h'.symm g2 hmm.symm
  have ce : (L e).card = 2 := e2 e (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm hde, fun h'' => hl (by rw [← h'', h])⟩)
  obtain ⟨Q, R, hQ, hR, hp⟩ := ext_part ce
  let N : Dart V → Finset (Fin 6) := fun a => if a = d ∨ a = G.mate d then R else
    if a = e ∨ a = G.mate e then Q else L a
  have Nd : N d = R := by simp [N]
  have Nd' : N (G.mate d) = R := by simp [N]
  have n1 : e ≠ G.mate d := fun h'' => hl (by rw [← h'', h])
  have n2 : G.mate e ≠ d := fun h'' => n1 (by rw [← h'', G.invol])
  have Ne' : N e = Q := by simp [N, Ne.symm hde, n1]
  have Ne'' : N (G.mate e) = Q := by simp [N, n2, hmm.symm]
  have No : ∀ a, a ≠ d → a ≠ G.mate d → a ≠ e → a ≠ G.mate e → N a = L a := by
    intro a h1 h2 h3 h4; simp [N, h1, h2, h3, h4]
  refine M.nbf (mkBF N ?_ ?_)
  · intro a
    by_cases a1 : a = d
    · subst a1; rw [Nd, Nd']
    by_cases a2 : a = G.mate d
    · subst a2; rw [G.invol, Nd, Nd']
    by_cases a3 : a = e
    · subst a3; rw [Ne', Ne'']
    by_cases a4 : a = G.mate e
    · subst a4; rw [G.invol, Ne', Ne'']
    rw [No a a1 a2 a3 a4, No (G.mate a), e1]
    · exact fun h => a2 (by rw [← h, G.invol])
    · exact fun h => a1 (mate_inj G h)
    · exact fun h => a4 (by rw [← h, G.invol])
    · exact fun h => a3 (mate_inj G h)
  · intro x
    by_cases x1 : x = d.1
    · subst x1
      have : N f = L e := by
        rw [No f f2 (fun h => hl (by rw [← h, f1])) f3 (fun h => hl (by rw [h', ← h, f1])), l1]
      refine ⟨f, e, d, f1, h.symm, rfl, f3, f2, Ne.symm hde, ?_⟩
      rw [this, Ne', Nd]
      exact ⟨ce, hQ, hR, hp⟩
    · by_cases x2 : x = (G.mate d).1
      · subst x2
        have : N g = L e := by
          rw [No g (fun h => hl (g1.symm.trans (congrArg Prod.fst h))) g2
            (fun h'' => hl (g1.symm.trans ((congrArg Prod.fst h'').trans h.symm))) g3, l2]
        refine ⟨g, G.mate e, G.mate d, g1, h'.symm, rfl, g3, g2, hmm.symm, ?_⟩
        rw [this, Ne'', Nd']
        exact ⟨ce, hQ, hR, hp⟩
      · obtain ⟨a, b, k, a1, a2, a3, a4, a5, a6⟩ := dart_ex x
        have hn : ∀ t : Dart V, t.1 = x → N t = L t ∧ (L t).card = 2 := by
          intro t ht
          have t1 : t ≠ d := fun h => x1 (by rw [← h, ht])
          have t2 : t ≠ G.mate d := fun h => x2 (by rw [← h, ht])
          refine ⟨No t t1 t2 (fun h'' => x1 (by rw [h, ← h'', ht])) (fun h => x2 (by rw [h', ← h, ht])),
            e2 t (by simp [t1, t2])⟩
        refine ⟨a, b, k, a1, a2, a3, a4, a5, a6, ?_⟩
        rw [(hn a a1).1, (hn b a2).1, (hn k a3).1]
        refine ⟨(hn a a1).2, (hn b a2).2, (hn k a3).2, e3 x ?_ a b k a1 a2 a3 a4 a5 a6⟩
        intro t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact Ne.symm x1
        · exact Ne.symm x2

end BFS
