import conjectures.subcubic_treewidth_sparsifier.Tree
import Mathlib.Tactic

/-! Small bags give two big sets with no edges between them. -/

namespace SubcubicTreewidth

open SimpleGraph

/-- From classes that are each at most half of `n` and together more than `7n/8`, a group of classes
can be chosen that is between `n/4` and `n/2`. -/
theorem exists_group {L : Type} [DecidableEq L] (w : L → ℕ) (n : ℕ) (hw : ∀ l, 2 * w l ≤ n)
    (S : Finset L) : 4 * ∑ l ∈ S, w l < n ∨
      ∃ S' ⊆ S, n ≤ 4 * ∑ l ∈ S', w l ∧ 2 * ∑ l ∈ S', w l ≤ n := by
  induction S using Finset.induction_on with
  | empty =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact Or.inr ⟨∅, le_refl _, by simp⟩
    · left; simpa using h
  | insert x S hx ih =>
    rcases ih with h | ⟨S', h1, h2⟩
    · by_cases h3 : 4 * ∑ l ∈ insert x S, w l < n
      · exact Or.inl h3
      right
      by_cases h4 : n ≤ 4 * w x
      · exact ⟨{x}, by simp, by simpa using h4, by simpa using hw x⟩
      · refine ⟨insert x S, le_refl _, not_lt.1 h3, ?_⟩
        rw [Finset.sum_insert hx]; omega
    · exact Or.inr ⟨S', h1.trans (Finset.subset_insert _ _), h2⟩

/-- If any two disjoint sets `A`, `B` without edges between them satisfy `16 |A| |B| < n²`, then some
bag of every tree decomposition has at least `n / 8` vertices. -/
theorem exists_big_bag {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (T : TreeDecomposition G)
    (hG : ∀ A B : Finset V, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) →
      16 * (A.card * B.card) < Fintype.card V ^ 2) :
    ∃ t, Fintype.card V ≤ 8 * (T.bag t).card := by
  classical
  by_contra hsmall
  push Not at hsmall
  have := T.finite
  have := Fintype.ofFinite T.Node
  set n := Fintype.card V with hn
  have hT := T.isTree
  obtain ⟨r⟩ := hT.connected.nonempty
  have htop := fun v => exists_top hT r {t | v ∈ T.bag t} (T.connected v)
  choose top htopmem htop using htop
  -- the vertices whose top lies below `i`
  let D : T.Node → Finset V := fun i => Finset.univ.filter fun v => Anc hT r i (top v)
  have hroot : ∀ t, Anc hT r r t := fun t => by
    apply anc_of_mem
    obtain ⟨p, _, e⟩ := exists_rootPath hT r t
    rw [e]; exact p.start_mem_support
  -- a deepest node with at least half of the vertices below it
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i => n ≤ 2 * (D i).card) (fun i => (rootPath hT r i).length)
    ⟨r, by
      have : D r = Finset.univ := by ext v; simp [D, hroot]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, this, Finset.card_univ]; omega⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmax
  -- the label of a vertex: the child of `i` above its top, if there is one
  let lab : V → Option T.Node := fun v =>
    if Anc hT r i (top v) then (rootPath hT r (top v))[(rootPath hT r i).length]? else none
  -- labels of the vertices below `i` that are not in the bag of `i`
  have hlab : ∀ v, Anc hT r i (top v) → v ∉ T.bag i → ∃ c, lab v = some c ∧ Anc hT r c (top v) ∧
      (rootPath hT r c).length = (rootPath hT r i).length + 1 := by
    intro v hv hvi
    have hne : i ≠ top v := fun h => hvi (h ▸ htopmem v)
    have hlt : (rootPath hT r i).length < (rootPath hT r (top v)).length := by
      refine lt_of_le_of_ne hv.length_le fun h => hne ?_
      exact rootPath_injective hT r (List.IsPrefix.eq_of_length hv h)
    refine ⟨(rootPath hT r (top v))[(rootPath hT r i).length], ?_, ?_, ?_⟩
    · simp only [lab, ite_eq_left hv, List.getElem?_eq_getElem hlt]
    · exact anc_of_mem hT r (List.getElem_mem hlt)
    · obtain ⟨p, hp, e⟩ := exists_rootPath hT r (top v)
      have hlt' : (rootPath hT r i).length < p.support.length := e ▸ hlt
      have hle : (rootPath hT r i).length ≤ p.length := by
        rw [Walk.length_support] at hlt'; omega
      have e1 : (rootPath hT r (top v))[(rootPath hT r i).length] =
          p.getVert (rootPath hT r i).length := by
        rw [Walk.getVert_eq_support_getElem p hle]
        congr 1
      rw [e1, rootPath_eq hT r (p.take _) (hp.take _), Walk.length_support, Walk.take_length]
      omega
  -- adjacent vertices outside the bag have the same label
  have hone : ∀ v w, G.Adj v w → v ∉ T.bag i → w ∉ T.bag i → Anc hT r i (top v) →
      lab v = lab w := by
    intro v w hvw hv hw hiv
    obtain ⟨c, hc, hcv, hcl⟩ := hlab v hiv hv
    obtain ⟨t, htv, htw⟩ := T.edge v w hvw
    have h1 : Anc hT r c t := hcv.trans hT r (htop v t htv).1
    have h2 : Anc hT r (top w) t := (htop w t htw).1
    have hic : Anc hT r i c := by
      rcases (hiv.total hT r hcv) with h | h
      · exact h
      · have := h.length_le; omega
    have hcw : Anc hT r c (top w) := by
      rcases h1.total hT r h2 with h | h
      · exact h
      · have hl := h.length_le
        rcases Nat.lt_or_ge (rootPath hT r i).length (rootPath hT r (top w)).length with h3 | h3
        · have : top w = c := rootPath_injective hT r (List.IsPrefix.eq_of_length h (by omega))
          rw [this]; exact Anc.refl hT r c
        · refine absurd ((htop w t htw).2 i ?_ (hic.trans hT r h1)) hw
          rcases h.total hT r hic with h' | h'
          · exact h'
          · rw [rootPath_injective hT r (List.IsPrefix.eq_of_length_le h' h3)]
            exact Anc.refl hT r _
    obtain ⟨c', hc', hcw', hcl'⟩ := hlab w (hic.trans hT r hcw) hw
    have : c = c' := by
      rcases hcw.total hT r hcw' with h | h
      · exact rootPath_injective hT r (List.IsPrefix.eq_of_length h (by omega))
      · exact (rootPath_injective hT r (List.IsPrefix.eq_of_length h (by omega))).symm
    rw [hc, hc', this]
  let w : Option T.Node → ℕ := fun l => (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v = l).card
  have hw : ∀ l, 2 * w l ≤ n := by
    intro l
    rcases l with _ | c
    · have hsub : (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v = none) ⊆ (D i)ᶜ := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [D, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        obtain ⟨c, hc, _⟩ := hlab v h hv.1
        rw [hv.2] at hc; simp at hc
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_compl] at h1
      have h2 : w none = (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v = none).card := rfl
      omega
    · have key : ∀ v, v ∉ T.bag i → lab v = some c → Anc hT r c (top v) ∧
          (rootPath hT r c).length = (rootPath hT r i).length + 1 := by
        intro v hv hl
        by_cases h : Anc hT r i (top v)
        · obtain ⟨c', hc', h1, h2⟩ := hlab v h hv
          rw [hl, Option.some_inj] at hc'
          rw [hc']; exact ⟨h1, h2⟩
        · simp [lab, h] at hl
      rcases (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v = some c).eq_empty_or_nonempty
        with h0 | ⟨v, hv⟩
      · simp only [w, h0]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hsub : (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v = some c) ⊆ D c := by
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (key u hu.1 hu.2).1
      have h1 := Finset.card_le_card hsub
      have h2 : w (some c) = (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v = some c).card := rfl
      by_contra h3
      have h4 := hmax c (by omega)
      have h5 := (key v hv.1 hv.2).2
      omega
  have hsum : ∀ S : Finset (Option T.Node), ∑ l ∈ S, w l =
      (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v ∈ S).card := by
    intro S
    rw [Finset.card_eq_sum_card_fiberwise (f := lab) (t := S)
      (fun v hv => by simpa using (Finset.mem_filter.1 hv).2.2)]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [w]
    congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hl⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  have hB := hsmall i
  have hpart : ∀ S : Finset (Option T.Node),
      (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v ∈ S).card +
      (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v ∉ S).card + (T.bag i).card = n := by
    intro S
    have h1 : (Finset.univ.filter fun v => v ∉ T.bag i) = (T.bag i)ᶜ := by ext; simp
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun v => v ∉ T.bag i)
      (fun v => lab v ∈ S)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    rw [h2, h1, Finset.card_compl]
    have := Finset.card_le_univ (T.bag i)
    omega
  rcases exists_group w n hw Finset.univ with h | ⟨S, -, h1, h2⟩
  · rw [hsum] at h
    have := hpart Finset.univ
    simp only [Finset.mem_univ, not_true, and_false, Finset.filter_false, Finset.card_empty] at this
    simp only [Finset.mem_univ] at h
    omega
  · rw [hsum] at h1 h2
    have h3 := hpart S
    have h4 := hG (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v ∈ S)
      (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v ∉ S)
      (by
        rw [Finset.disjoint_left]
        intro v hv hv'
        exact (Finset.mem_filter.1 hv').2.2 (Finset.mem_filter.1 hv).2.2)
      (by
        intro a ha b hb hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        have : lab a = lab b := by
          by_cases ia : Anc hT r i (top a)
          · exact hone a b hab ha.1 hb.1 ia
          by_cases ib : Anc hT r i (top b)
          · exact (hone b a hab.symm hb.1 ha.1 ib).symm
          simp [lab, ia, ib]
        exact hb.2 (this ▸ ha.2))
    set a := (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v ∈ S).card
    set b := (Finset.univ.filter fun v => v ∉ T.bag i ∧ lab v ∉ S).card
    have h5 : 3 * n ≤ 8 * b := by omega
    have h6 := Nat.mul_le_mul h1 h5
    nlinarith

end SubcubicTreewidth
