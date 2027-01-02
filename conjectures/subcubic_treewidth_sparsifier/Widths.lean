import conjectures.subcubic_treewidth_sparsifier.Tree
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic

/-! Basic facts on treewidth and pathwidth, and a check of the definitions: both widths of the
complete graph with `n + 1` vertices are `n`. -/

namespace SubcubicTreewidth

open SimpleGraph

/-- The decomposition with one bag. -/
noncomputable def oneBag {V : Type} [Fintype V] (G : SimpleGraph V) : TreeDecomposition G where
  Node := Unit
  finite := inferInstance
  tree := ⊥
  isTree := IsTree.of_subsingleton
  bag := fun _ => Finset.univ
  connected := fun v => by
    have : Nonempty ({t | v ∈ (Finset.univ : Finset V)} : Set Unit) := ⟨⟨(), by simp⟩⟩
    exact Connected.of_subsingleton
  edge := fun v w _ => ⟨(), by simp, by simp⟩

theorem treewidth_le_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    treewidth G ≤ Fintype.card V - 1 :=
  Nat.sInf_le ⟨oneBag G, fun _ => by
    have : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
    simp only [oneBag]; omega⟩

theorem treewidth_spec {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ T : TreeDecomposition G, ∀ t, (T.bag t).card ≤ treewidth G + 1 := by
  have := Fintype.ofFinite V
  refine Nat.sInf_mem (s := {k | ∃ T : TreeDecomposition G, ∀ t, (T.bag t).card ≤ k + 1})
    ⟨Fintype.card V, oneBag G, fun _ => ?_⟩
  have : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
  simp only [oneBag]; omega

theorem pathwidthLE_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    PathwidthLE G (Fintype.card V - 1) :=
  ⟨1, fun _ => Finset.univ, fun v => ⟨0, by simp⟩, fun v w _ => ⟨0, by simp, by simp⟩,
    fun v _ _ _ _ _ _ _ => by simp, fun _ => by rw [Finset.card_univ]; omega⟩

theorem pathwidth_spec {V : Type} [Finite V] (G : SimpleGraph V) :
    PathwidthLE G (pathwidth G) := by
  have := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {k | PathwidthLE G k}) ⟨_, pathwidthLE_card G⟩

theorem treewidth_le_of_pathwidthLE {V : Type} {G : SimpleGraph V} {k : ℕ} (h : PathwidthLE G k) :
    treewidth G ≤ k := by
  obtain ⟨m, X, h1, h2, h3, h4⟩ := h
  rcases m with _ | m
  · have : IsEmpty V := ⟨fun v => (h1 v).choose.elim0⟩
    have : Fintype V := Fintype.ofIsEmpty
    exact (treewidth_le_card G).trans (by simp)
  refine Nat.sInf_le ⟨⟨Fin (m + 1), inferInstance, pathGraph (m + 1),
    ⟨connected_pathGraph_add_one m, isAcyclic_pathGraph _⟩, X, fun v => ?_, h2⟩, h4⟩
  obtain ⟨i, hi⟩ := h1 v
  have key : ∀ (n : ℕ) (i l : Fin (m + 1)) (hi : v ∈ X i) (hl : v ∈ X l), (l : ℕ) = i + n →
      ((pathGraph (m + 1)).induce {t | v ∈ X t}).Reachable ⟨i, hi⟩ ⟨l, hl⟩ := by
    intro n
    induction n with
    | zero =>
      intro i l hi hl e
      have : i = l := Fin.ext (by omega)
      subst this; exact Reachable.refl _
    | succ n ih =>
      intro i l hi hl e
      let j : Fin (m + 1) := ⟨i + n, by omega⟩
      have hj : v ∈ X j := h3 v i j l (by rw [Fin.le_def]; simp [j]) (by rw [Fin.le_def]; simp [j]; omega)
        hi hl
      refine (ih i j hi hj rfl).trans (Adj.reachable ?_)
      rw [induce_adj, pathGraph_adj]
      left; simp [j]; omega
  refine (connected_iff _).2 ⟨?_, ⟨⟨i, hi⟩⟩⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  rcases le_total (a : ℕ) b with h | h
  · exact key (b - a) a b ha hb (by omega)
  · exact (key (a - b) b a hb ha (by omega)).symm

theorem treewidth_le_pathwidth {V : Type} [Finite V] (G : SimpleGraph V) :
    treewidth G ≤ pathwidth G := treewidth_le_of_pathwidthLE (pathwidth_spec G)

/-- In every tree decomposition of a complete graph some bag contains all vertices. -/
theorem complete_bag {V : Type} [Fintype V] [Nonempty V]
    (T : TreeDecomposition (⊤ : SimpleGraph V)) : ∃ t, T.bag t = Finset.univ := by
  classical
  obtain ⟨r⟩ := T.isTree.connected.nonempty
  have htop := fun v => exists_top T.isTree r {t | v ∈ T.bag t} (T.connected v)
  choose top htopmem htop using htop
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ
    (fun v => (rootPath T.isTree r (top v)).length) Finset.univ_nonempty
  refine ⟨top v, Finset.eq_univ_iff_forall.2 fun w => ?_⟩
  by_cases hvw : v = w
  · subst hvw; exact htopmem v
  obtain ⟨t, h1, h2⟩ := T.edge v w hvw
  have a1 := (htop v t h1).1
  have a2 := (htop w t h2).1
  rcases a2.total T.isTree r a1 with h | h
  · exact (htop w t h2).2 _ h a1
  · rw [rootPath_injective T.isTree r
      (List.IsPrefix.eq_of_length_le h (hv w (Finset.mem_univ _)))]
    exact htopmem w

/-- A check of the definitions. -/
theorem widths_complete (n : ℕ) : treewidth (⊤ : SimpleGraph (Fin (n + 1))) = n ∧
    pathwidth (⊤ : SimpleGraph (Fin (n + 1))) = n := by
  have h1 : n ≤ treewidth (⊤ : SimpleGraph (Fin (n + 1))) := by
    obtain ⟨T, hT⟩ := treewidth_spec (⊤ : SimpleGraph (Fin (n + 1)))
    obtain ⟨t, ht⟩ := complete_bag T
    have := hT t
    rw [ht, Finset.card_univ, Fintype.card_fin] at this
    omega
  have h2 : pathwidth (⊤ : SimpleGraph (Fin (n + 1))) ≤ n := by
    have := pathwidthLE_card (⊤ : SimpleGraph (Fin (n + 1)))
    rw [Fintype.card_fin] at this
    exact Nat.sInf_le this
  have h3 := treewidth_le_pathwidth (⊤ : SimpleGraph (Fin (n + 1)))
  omega

end SubcubicTreewidth
