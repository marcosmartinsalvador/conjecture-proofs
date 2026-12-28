import conjectures.queue_paper.Statement

/-! Rooted trees: ancestors, tops of connected sets, depth-first order. Used for the known
results on treewidth (Theorem 1.5, and the treewidth of complete bipartite graphs). -/

namespace QueuePaper

open SimpleGraph

/-! ### The lexicographic order of lists -/

section Lists

variable {α : Type} [LinearOrder α]

theorem prefix_le {a b : List α} (h : a <+: b) : a ≤ b := by
  obtain ⟨t, rfl⟩ := h
  induction a with
  | nil => exact not_lt.mp (List.not_lt_nil _)
  | cons x a ih =>
    rw [← not_lt, List.cons_append, List.cons_lt_cons_iff]
    rintro (h | h)
    · exact lt_irrefl _ h
    · exact absurd h.2 (not_lt.mpr ih)

/-- Lists between `a` and an extension of `a` extend `a`. -/
theorem prefix_between {a b c : List α} (h : a <+: b) (h1 : a ≤ c) (h2 : c ≤ b) : a <+: c := by
  induction a generalizing b c with
  | nil => exact List.nil_prefix
  | cons x a ih =>
    obtain ⟨t, rfl⟩ := h
    rcases c with _ | ⟨y, c⟩
    · exact absurd h1 (not_le.mpr (List.nil_lt_cons _ _))
    · rw [← not_lt, List.cons_append, List.cons_lt_cons_iff, not_or, not_and, not_lt] at h2
      rw [← not_lt, List.cons_lt_cons_iff, not_or, not_and, not_lt] at h1
      obtain rfl : x = y := le_antisymm h1.1 h2.1
      rw [List.prefix_cons_inj]
      exact ih (List.prefix_append a t) (not_lt.mp (h1.2 rfl)) (not_lt.mp (h2.2 rfl))

/-- For lists of equal length, the order does not change when both are extended. -/
theorem append_lt_append {a b : List α} (hl : a.length = b.length) (h : a < b)
    (c d : List α) : a ++ c < b ++ d := by
  induction a generalizing b with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hl.symm
    exact absurd h (lt_irrefl _)
  | cons x a ih =>
    rcases b with _ | ⟨y, b⟩
    · simp at hl
    · rw [List.cons_append, List.cons_append, List.cons_lt_cons_iff]
      rw [List.cons_lt_cons_iff] at h
      rcases h with h | h
      · exact .inl h
      · exact .inr ⟨h.1, ih (by simpa using hl) h.2⟩

end Lists

/-! ### Trees with a root -/

section Trees

variable {ι : Type} {T : SimpleGraph ι}

/-- The vertices on the path of the tree from the root `r` to `t`. -/
noncomputable def rootPath (hT : T.IsTree) (r t : ι) : List ι :=
  (hT.existsUnique_path r t).choose.support

variable (hT : T.IsTree) (r : ι)

theorem rootPath_eq {t : ι} (p : T.Walk r t) (hp : p.IsPath) : rootPath hT r t = p.support := by
  unfold rootPath
  rw [(hT.existsUnique_path r t).unique (hT.existsUnique_path r t).choose_spec.1 hp]

theorem exists_rootPath (t : ι) :
    ∃ p : T.Walk r t, p.IsPath ∧ rootPath hT r t = p.support := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r t
  exact ⟨p, hp, rootPath_eq hT r p hp⟩

/-- `a` is an ancestor of `b` (or `b` itself). -/
def Anc (a b : ι) : Prop := rootPath hT r a <+: rootPath hT r b

theorem mem_rootPath_self (t : ι) : t ∈ rootPath hT r t := by
  obtain ⟨p, _, e⟩ := exists_rootPath hT r t
  rw [e]; exact p.end_mem_support

theorem anc_of_mem {a b : ι} (h : a ∈ rootPath hT r b) : Anc hT r a b := by
  classical
  obtain ⟨p, hp, e⟩ := exists_rootPath hT r b
  rw [e] at h
  unfold Anc
  rw [e, rootPath_eq hT r _ (hp.takeUntil h)]
  exact p.support_takeUntil_prefix_support h

theorem Anc.mem {a b : ι} (h : Anc hT r a b) : a ∈ rootPath hT r b :=
  h.subset (mem_rootPath_self hT r a)

theorem Anc.refl (a : ι) : Anc hT r a a := List.prefix_refl _

theorem Anc.trans {a b c : ι} (h : Anc hT r a b) (h' : Anc hT r b c) : Anc hT r a c :=
  List.IsPrefix.trans h h'

theorem rootPath_injective : Function.Injective (rootPath hT r) := by
  intro a b h
  obtain ⟨p, _, e⟩ := exists_rootPath hT r a
  obtain ⟨q, _, e'⟩ := exists_rootPath hT r b
  have : p.support.getLast p.support_ne_nil = q.support.getLast q.support_ne_nil := by
    congr 1; rw [← e, ← e', h]
  simpa using this

theorem Anc.antisymm {a b : ι} (h : Anc hT r a b) (h' : Anc hT r b a) : a = b :=
  rootPath_injective hT r (List.IsPrefix.eq_of_length_le h h'.length_le)

/-- Two ancestors of one node are comparable. -/
theorem Anc.total {a b c : ι} (h : Anc hT r a c) (h' : Anc hT r b c) :
    Anc hT r a b ∨ Anc hT r b a := List.prefix_or_prefix_of_prefix h h'

/-- A connected set of nodes has a top: an ancestor of all its nodes. The set contains every
node between its top and any of its nodes. -/
theorem exists_top (S : Set ι) (hS : (T.induce S).Connected) :
    ∃ t ∈ S, ∀ s ∈ S, Anc hT r t s ∧ ∀ m, Anc hT r t m → Anc hT r m s → m ∈ S := by
  classical
  obtain ⟨⟨s0, hs0⟩⟩ := hS.nonempty
  obtain ⟨t, htS, hmin⟩ : ∃ t ∈ S, ∀ s ∈ S,
      (rootPath hT r t).length ≤ (rootPath hT r s).length := by
    have := WellFounded.has_min (measure fun s => (rootPath hT r s).length).wf S ⟨s0, hs0⟩
    obtain ⟨t, h1, h2⟩ := this
    exact ⟨t, h1, fun s hs => not_lt.mp (h2 s hs)⟩
  refine ⟨t, htS, fun s hs => ?_⟩
  obtain ⟨w⟩ := hS.preconnected ⟨t, htS⟩ ⟨s, hs⟩
  let w' : T.Walk t s := (w.map (Embedding.induce S).toHom).bypass
  have hw' : w'.IsPath := Walk.bypass_isPath _
  have hwS : ∀ x ∈ w'.support, x ∈ S := by
    intro x hx
    have hx := Walk.support_bypass_subset_support _ hx
    have hx := (Walk.support_map (Embedding.induce S).toHom w) ▸ hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.2
  obtain ⟨p, hp, e⟩ := exists_rootPath hT r t
  have only : ∀ x ∈ p.support, x ∈ w'.support → x = t := by
    intro x h1 h2
    have ha : Anc hT r x t := anc_of_mem hT r (e ▸ h1)
    exact rootPath_injective hT r (List.IsPrefix.eq_of_length_le ha (hmin x (hwS x h2)))
  have hpath : (p.append w').IsPath := by
    rw [Walk.isPath_append]
    refine ⟨hp, hw'.tail, fun x h1 h2 => ?_⟩
    have h3 := only x h1 (List.mem_of_mem_tail h2)
    have nd := hw'.support_nodup
    rw [← Walk.cons_tail_support, List.nodup_cons] at nd
    exact nd.1 (h3 ▸ h2)
  have es : rootPath hT r s = p.support ++ w'.support.tail := by
    rw [rootPath_eq hT r _ hpath, Walk.support_append]
  have hts : Anc hT r t s := by
    unfold Anc; rw [es, e]; exact List.prefix_append _ _
  refine ⟨hts, fun m h1 h2 => ?_⟩
  have hm := Anc.mem hT r h2
  rw [es, List.mem_append] at hm
  rcases hm with hm | hm
  · have := Anc.antisymm hT r h1 (anc_of_mem hT r (e ▸ hm))
    exact this ▸ htS
  · exact hwS m (List.mem_of_mem_tail hm)

end Trees

end QueuePaper
