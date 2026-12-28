import conjectures.queue_paper.Layout
import conjectures.queue_paper.Tree

/-! Theorem 1.5 (Ganley and Heath): treewidth at most `k` gives stack-number at most `k + 1`. -/

namespace QueuePaper

open SimpleGraph

variable {V : Type}

/-- Greedy colouring: if every vertex shares a bag with at most `k` earlier ones, then `k + 1`
colours separate all pairs that share a bag. -/
theorem greedy {α : Type} [LinearOrder α] [Finite V] (pos : V → α) (inj : Function.Injective pos)
    (R : V → V → Prop) (symm : ∀ u v, R u v → R v u) (k : ℕ) (s : V → Finset V)
    (hs : ∀ v, (s v).card ≤ k) (hR : ∀ u v, pos u < pos v → R u v → u ∈ s v) :
    ∃ f : V → Fin (k + 1), ∀ u v, u ≠ v → R u v → f u ≠ f v := by
  classical
  have wf : WellFounded fun u v : V => pos u < pos v :=
    Finite.wellFounded_of_trans_of_irrefl _
  have ex : ∀ (v : V) (g : ∀ u, pos u < pos v → Fin (k + 1)), ∃ c : Fin (k + 1),
      ∀ u (h : pos u < pos v), u ∈ s v → g u h ≠ c := by
    intro v g
    let used : Finset (Fin (k + 1)) :=
      (s v).image fun u => if h : pos u < pos v then g u h else 0
    have : used.card < (Finset.univ : Finset (Fin (k + 1))).card := by
      have := (Finset.card_image_le (s := s v)
        (f := fun u => if h : pos u < pos v then g u h else 0)).trans (hs v)
      rw [Finset.card_fin]; exact Nat.lt_succ_of_le this
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card this
    refine ⟨c, fun u h hu he => hc (Finset.mem_image.mpr ⟨u, hu, ?_⟩)⟩
    rw [dite_eq_left h, he]
  choose c hc using ex
  let f : V → Fin (k + 1) := wf.fix fun v g => c v g
  have hf : ∀ v, f v = c v fun u _ => f u := fun v => wf.fix_eq _ v
  have key : ∀ u v, pos u < pos v → R u v → f u ≠ f v := by
    intro u v h hr
    rw [hf v]
    exact hc v (fun u _ => f u) u h (hR u v h hr)
  refine ⟨f, fun u v hne hr => ?_⟩
  rcases lt_or_gt_of_ne (inj.ne hne) with h | h
  · exact key u v h hr
  · exact (key v u h (symm _ _ hr)).symm

/-- A graph with a tree-decomposition of width at most `k` has a `(k + 1)`-stack layout. The
vertices are ordered by a depth-first traversal of the tree, each at the top node of its
subtree. The vertices of a bag get distinct colours, and an edge gets the colour of its first
vertex. -/
theorem hasStackLayout_of_decomposition [Finite V] {G : SimpleGraph V} (T : TreeDecomposition G)
    {k : ℕ} (hk : ∀ t, (T.bag t).card ≤ k + 1) : HasStackLayout G (k + 1) := by
  classical
  have := T.finite
  obtain ⟨r⟩ := T.isTree.connected.nonempty
  have : Fintype T.Node := Fintype.ofFinite _
  let e := Fintype.equivFin T.Node
  let _ : LinearOrder T.Node := LinearOrder.lift' e e.injective
  have : Fintype V := Fintype.ofFinite _
  let ev := Fintype.equivFin V
  let anc := Anc T.isTree r
  choose top htop H using fun v => exists_top T.isTree r {t | v ∈ T.bag t} (T.connected v)
  let key : V → List T.Node := fun v => rootPath T.isTree r (top v)
  let pos : V → List T.Node ×ₗ Fin (Fintype.card V) := fun v => toLex (key v, ev v)
  have inj : Function.Injective pos := by
    intro a b h
    have := congrArg (fun x => (ofLex x).2) h
    exact ev.injective this
  have keyle : ∀ {a b}, pos a < pos b → key a ≤ key b := by
    intro a b h
    rcases Prod.Lex.lt_iff.mp h with h | h
    · exact h.le
    · exact h.1.le
  let R : V → V → Prop := fun u v => ∃ t, u ∈ T.bag t ∧ v ∈ T.bag t
  -- of two vertices in a common bag, the top of the earlier one is above the other top
  have above : ∀ {a b}, pos a < pos b → R a b → anc (top a) (top b) := by
    rintro a b h ⟨t, ha, hb⟩
    rcases Anc.total T.isTree r (H a t ha).1 (H b t hb).1 with h1 | h1
    · exact h1
    · have : key a = key b := le_antisymm (keyle h) (prefix_le h1)
      exact (this ▸ List.prefix_refl _ : key a <+: key b)
  have inbag : ∀ {a b}, pos a < pos b → R a b → a ∈ T.bag (top b) := by
    rintro a b h ⟨t, ha, hb⟩
    exact (H a t ha).2 _ (above h ⟨t, ha, hb⟩) (H b t hb).1
  obtain ⟨f, hf⟩ := greedy pos inj R (fun u v ⟨t, h1, h2⟩ => ⟨t, h2, h1⟩) k
    (fun v => (T.bag (top v)).erase v)
    (fun v => by
      rw [Finset.card_erase_of_mem (htop v)]
      have := hk (top v)
      omega)
    (fun u v h hr => Finset.mem_erase.mpr ⟨fun he => (lt_irrefl _ (he ▸ h)), inbag h hr⟩)
  have := HasStackLayout.of_rel (G := G) (ι := Fin (k + 1)) pos inj
    (fun i a b => R a b ∧ ((pos a < pos b ∧ f a = i) ∨ (pos b < pos a ∧ f b = i))) ?_ ?_ ?_
  · simpa using this
  · rintro i a b ⟨⟨t, h1, h2⟩, h⟩
    exact ⟨⟨t, h2, h1⟩, h.symm⟩
  · intro a b h
    rcases lt_or_gt_of_ne (inj.ne h.ne) with h' | h'
    · exact ⟨f a, T.edge a b h, .inl ⟨h', rfl⟩⟩
    · exact ⟨f b, T.edge a b h, .inr ⟨h', rfl⟩⟩
  · rintro i a b c d ⟨rab, h1⟩ ⟨rcd, h2⟩ ⟨lac, lcb, lbd⟩
    have h1 : f a = i := by
      rcases h1 with h1 | h1
      · exact h1.2
      · exact absurd (lac.trans lcb) (lt_asymm h1.1)
    have h2 : f c = i := by
      rcases h2 with h2 | h2
      · exact h2.2
      · exact absurd (lcb.trans lbd) (lt_asymm h2.1)
    have ab := above (lac.trans lcb) rab
    have cd := above (lcb.trans lbd) rcd
    have ac : anc (top a) (top c) := prefix_between ab (keyle lac) (keyle lcb)
    have cb : anc (top c) (top b) := prefix_between cd (keyle lcb) (keyle lbd)
    have a_top_c : a ∈ T.bag (top c) :=
      (H a (top b) (inbag (lac.trans lcb) rab)).2 _ ac cb
    exact hf a c (fun h => lt_irrefl _ (h ▸ lac)) ⟨top c, a_top_c, htop c⟩ (h1.trans h2.symm)

/-- Every finite graph has a tree-decomposition: a single bag. -/
theorem treewidth_spec [Finite V] (G : SimpleGraph V) :
    ∃ T : TreeDecomposition G, ∀ t, (T.bag t).card ≤ treewidth G + 1 := by
  classical
  have : Fintype V := Fintype.ofFinite _
  refine Nat.sInf_mem (s := {k | ∃ T : TreeDecomposition G, ∀ t, (T.bag t).card ≤ k + 1})
    ⟨Fintype.card V, ⟨Unit, inferInstance, ⊥, IsTree.of_subsingleton, fun _ => Finset.univ,
      fun v => ?_, fun v w _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩⟩, fun t => ?_⟩
  · have : Nonempty {t : Unit | v ∈ (Finset.univ : Finset V)} := ⟨⟨(), Finset.mem_univ _⟩⟩
    exact ⟨Preconnected.of_subsingleton⟩
  · exact (Finset.card_le_univ _).trans (Nat.le_succ _)

theorem treewidth_le {G : SimpleGraph V} {k : ℕ} (T : TreeDecomposition G)
    (h : ∀ t, (T.bag t).card ≤ k + 1) : treewidth G ≤ k :=
  Nat.sInf_le ⟨T, h⟩

/-- **Theorem 1.5** (Ganley and Heath). -/
theorem theorem_1_5 [Finite V] (G : SimpleGraph V) {k : ℕ} (h : treewidth G ≤ k) :
    stackNumber G ≤ k + 1 := by
  obtain ⟨T, hT⟩ := treewidth_spec G
  exact stackNumber_le (by omega)
    (hasStackLayout_of_decomposition T fun t => (hT t).trans (by omega))

end QueuePaper
