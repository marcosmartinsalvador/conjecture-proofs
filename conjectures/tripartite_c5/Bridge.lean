import conjectures.tripartite_c5.Statement

/-!
# Bridge to Mathlib's graph vocabulary

`HasC5Decomposition r s t` (Statement.lean) is stated with explicit vertex tuples. Here the same
property is stated with Mathlib's `SimpleGraph`, `SimpleGraph.Walk` and `Walk.IsCycle`, in the
sense used by the formalisation of arXiv:2608.17227 in `google-deepmind/formal-papers-2026`
(commit `704d409a167f1834d9c4b31e8c03bba27373ed83`, file `Defs.lean`), and the two
definitions are shown to be equivalent.

The two definitions below mirror theirs. Their `completeTripartiteGraph r s t` is
`SimpleGraph.completeMultipartiteGraphFin ![r, s, t]` on `Σ i : Fin 3, Fin (![r, s, t] i)`; that
name is not in the Mathlib used here, so we write `SimpleGraph.completeMultipartiteGraph` for the
family `fun i : Fin 3 => Fin (![r, s, t] i)`: same vertex type, and two vertices are adjacent
exactly when their first components (their parts) differ. Their `HasFiveCycleDecomposition` is
copied in the same form.
-/

namespace TripartiteC5

open SimpleGraph

/-- The complete tripartite graph `K_{r,s,t}`: the vertex `⟨i, a⟩` is vertex `a` of part `i`,
and two vertices are adjacent exactly when they lie in different parts. -/
abbrev completeTripartiteGraph (r s t : ℕ) :
    SimpleGraph (Σ i : Fin 3, Fin (![r, s, t] i)) :=
  SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 => Fin (![r, s, t] i))

/-- A simple graph `G` has a 5-cycle decomposition: finitely many cycles of length 5, given as
closed walks, pairwise edge-disjoint, whose edge sets together make up `G.edgeSet`. -/
def HasFiveCycleDecomposition {W : Type*} (G : SimpleGraph W) : Prop :=
  ∃ (k : ℕ) (u : Fin k → W) (c : ∀ i, G.Walk (u i) (u i)),
    (∀ i, (c i).IsCycle ∧ (c i).length = 5) ∧
      Pairwise (fun i j ↦ Disjoint (c i).edgeSet (c j).edgeSet) ∧
      (⋃ i, (c i).edgeSet) = G.edgeSet

lemma completeTripartiteGraph_adj {r s t : ℕ} (x y : Σ i : Fin 3, Fin (![r, s, t] i)) :
    (completeTripartiteGraph r s t).Adj x y ↔ x.1 ≠ y.1 := Iff.rfl

/-- The closed walk `w 0 → w 1 → w 2 → w 3 → w 4 → w 0`. -/
def cyc5 {X : Type*} {G : SimpleGraph X} (w : Fin 5 → X) (h : ∀ i, G.Adj (w i) (w (i + 1))) :
    G.Walk (w 0) (w 0) :=
  .cons (h 0) (.cons (h 1) (.cons (h 2) (.cons (h 3) (.cons (h 4) .nil))))

lemma cyc5_length {X : Type*} {G : SimpleGraph X} (w : Fin 5 → X)
    (h : ∀ i, G.Adj (w i) (w (i + 1))) : (cyc5 w h).length = 5 := rfl

lemma mem_edges_cyc5 {X : Type*} {G : SimpleGraph X} (w : Fin 5 → X)
    (h : ∀ i, G.Adj (w i) (w (i + 1))) (e : Sym2 X) :
    e ∈ (cyc5 w h).edges ↔ ∃ a : Fin 5, e = s(w a, w (a + 1)) := by
  constructor
  · intro he
    simp only [cyc5, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp [cyc5]

lemma cyc5_isCycle {X : Type*} {G : SimpleGraph X} (w : Fin 5 → X)
    (h : ∀ i, G.Adj (w i) (w (i + 1))) (hw : Function.Injective w) : (cyc5 w h).IsCycle := by
  have h01 := hw.ne (show (0 : Fin 5) ≠ 1 by decide)
  have h02 := hw.ne (show (0 : Fin 5) ≠ 2 by decide)
  have h03 := hw.ne (show (0 : Fin 5) ≠ 3 by decide)
  have h04 := hw.ne (show (0 : Fin 5) ≠ 4 by decide)
  have h12 := hw.ne (show (1 : Fin 5) ≠ 2 by decide)
  have h13 := hw.ne (show (1 : Fin 5) ≠ 3 by decide)
  have h14 := hw.ne (show (1 : Fin 5) ≠ 4 by decide)
  have h23 := hw.ne (show (2 : Fin 5) ≠ 3 by decide)
  have h24 := hw.ne (show (2 : Fin 5) ≠ 4 by decide)
  have h34 := hw.ne (show (3 : Fin 5) ≠ 4 by decide)
  rw [Walk.isCycle_def]
  refine ⟨?_, by simp [cyc5], ?_⟩
  · rw [Walk.isTrail_def]
    simp [cyc5, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
      h01.symm, h02.symm, h03.symm, h04.symm]
  · simp [cyc5, h12, h13, h14, h23, h24, h34, h01.symm, h02.symm, h03.symm, h04.symm]

/-- The vertices of `V r s t` as vertices of `completeTripartiteGraph r s t`. -/
def toSigma {r s t : ℕ} : V r s t → Σ i : Fin 3, Fin (![r, s, t] i)
  | Sum.inl a => ⟨0, a⟩
  | Sum.inr (Sum.inl b) => ⟨1, b⟩
  | Sum.inr (Sum.inr c) => ⟨2, c⟩

lemma toSigma_fst {r s t : ℕ} (u : V r s t) : (toSigma u).1 = part u := by
  rcases u with a | b | c <;> rfl

lemma toSigma_injective {r s t : ℕ} : Function.Injective (toSigma (r := r) (s := s) (t := t)) := by
  intro x y hxy
  rcases x with a | b | c <;> rcases y with a' | b' | c' <;>
    first
    | exact congrArg _ (eq_of_heq (Sigma.mk.inj hxy).2)
    | exact congrArg _ (congrArg _ (eq_of_heq (Sigma.mk.inj hxy).2))
    | (have h := congrArg Sigma.fst hxy
       rw [toSigma_fst, toSigma_fst] at h
       simp [part] at h)

lemma toSigma_surjective {r s t : ℕ} :
    Function.Surjective (toSigma (r := r) (s := s) (t := t)) := by
  rintro ⟨i, a⟩
  fin_cases i
  · exact ⟨Sum.inl a, rfl⟩
  · exact ⟨Sum.inr (Sum.inl a), rfl⟩
  · exact ⟨Sum.inr (Sum.inr a), rfl⟩

theorem hasFiveCycleDecomposition_of_hasC5Decomposition (r s t : ℕ) :
    HasC5Decomposition r s t → HasFiveCycleDecomposition (completeTripartiteGraph r s t) := by
  rintro ⟨n, c, hinj, hpart, huniq⟩
  have hadj : ∀ k i, (completeTripartiteGraph r s t).Adj (toSigma (c k i))
      (toSigma (c k (i + 1))) := by
    intro k i
    rw [completeTripartiteGraph_adj, toSigma_fst, toSigma_fst]
    exact hpart k i
  have hsym : ∀ x y u v : V r s t,
      s(toSigma x, toSigma y) = s(toSigma u, toSigma v) → s(x, y) = s(u, v) := by
    intro x y u v h
    exact Sym2.map.injective toSigma_injective (by simpa only [Sym2.map_mk] using h)
  have hmem : ∀ k e, e ∈ (cyc5 (fun i => toSigma (c k i)) (hadj k)).edgeSet ↔
      ∃ a : Fin 5, e = s(toSigma (c k a), toSigma (c k (a + 1))) := by
    intro k e
    rw [Walk.mem_edgeSet, mem_edges_cyc5]
  refine ⟨n, fun k => toSigma (c k 0), fun k => cyc5 (fun i => toSigma (c k i)) (hadj k),
    fun k => ⟨cyc5_isCycle _ _ (toSigma_injective.comp (hinj k)), cyc5_length _ _⟩, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro e hi hj
    rw [hmem] at hi hj
    obtain ⟨a, rfl⟩ := hi
    obtain ⟨b, hb⟩ := hj
    have hb' := hsym _ _ _ _ hb
    obtain ⟨p, -, hp⟩ := huniq (c i a) (c i (a + 1)) (hpart i a)
    have e1 : (i, a) = p := hp (i, a) rfl
    have e2 : (j, b) = p := hp (j, b) hb'.symm
    exact hij (congrArg Prod.fst (e1.trans e2.symm))
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      rw [hmem] at hk
      obtain ⟨a, rfl⟩ := hk
      exact hadj k a
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨u, rfl⟩ := toSigma_surjective x
        obtain ⟨v, rfl⟩ := toSigma_surjective y
        have huv : part u ≠ part v := by
          rw [← toSigma_fst, ← toSigma_fst]
          exact he
        obtain ⟨p, hp, -⟩ := huniq u v huv
        refine ⟨p.1, ?_⟩
        rw [hmem]
        refine ⟨p.2, ?_⟩
        rw [← Sym2.map_mk, ← Sym2.map_mk, hp]

/-- A cycle of length 5 visits five distinct vertices `w 0, …, w 4` in this order, and its
edges are the five sides `s(w a, w (a + 1))`. -/
lemma exists_of_cycle5 {X : Type*} {G : SimpleGraph X} {u : X} (p : G.Walk u u)
    (hc : p.IsCycle) (hl : p.length = 5) :
    ∃ w : Fin 5 → X, Function.Injective w ∧ (∀ i, G.Adj (w i) (w (i + 1))) ∧
      ∀ e, e ∈ p.edges ↔ ∃ a : Fin 5, e = s(w a, w (a + 1)) := by
  rcases p with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, p⟩⟩⟩⟩⟩⟩ <;>
    simp only [Walk.length_cons, Walk.length_nil] at hl <;> try lia
  rename_i x1 x2 x3 x4
  rw [Walk.isCycle_def] at hc
  obtain ⟨-, -, hnd⟩ := hc
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
    List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨n12, n13, n14, n1u⟩, ⟨n23, n24, n2u⟩, ⟨n34, n3u⟩, n4u⟩ := hnd
  refine ⟨![u, x1, x2, x3, x4], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  · intro e
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · rintro ⟨a, rfl⟩
      fin_cases a <;> simp

lemma toSigma_sym2_eq {r s t : ℕ} (x y u v : V r s t) :
    s(toSigma x, toSigma y) = s(toSigma u, toSigma v) ↔ s(x, y) = s(u, v) := by
  constructor
  · intro h
    exact Sym2.map.injective toSigma_injective (by simpa only [Sym2.map_mk] using h)
  · intro h
    rw [← Sym2.map_mk, ← Sym2.map_mk, h]

theorem hasC5Decomposition_of_hasFiveCycleDecomposition (r s t : ℕ) :
    HasFiveCycleDecomposition (completeTripartiteGraph r s t) → HasC5Decomposition r s t := by
  rintro ⟨n, u, c, hcyc, hdisj, hcover⟩
  choose w hwinj hwadj hwedges using fun i => exists_of_cycle5 (c i) (hcyc i).1 (hcyc i).2
  let e : V r s t ≃ (Σ i : Fin 3, Fin (![r, s, t] i)) :=
    Equiv.ofBijective toSigma ⟨toSigma_injective, toSigma_surjective⟩
  have he : ∀ x, toSigma (e.symm x) = x := fun x => e.apply_symm_apply x
  have hpos : ∀ i a, ∀ b : Fin 5, s(w i a, w i (a + 1)) = s(w i b, w i (b + 1)) → a = b := by
    intro i a b h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hwinj i h1
    · have h1 := hwinj i h1
      have h2 := hwinj i h2
      subst h1
      have key : ∀ b : Fin 5, b + 1 + 1 ≠ b := by decide
      exact absurd h2 (key b)
  refine ⟨n, fun i a => e.symm (w i a), fun i => e.symm.injective.comp (hwinj i), ?_, ?_⟩
  · intro i a
    rw [← toSigma_fst, ← toSigma_fst, he, he]
    exact hwadj i a
  · intro x y hxy
    have hmem : s(toSigma x, toSigma y) ∈ (completeTripartiteGraph r s t).edgeSet := by
      rw [SimpleGraph.mem_edgeSet, completeTripartiteGraph_adj, toSigma_fst, toSigma_fst]
      exact hxy
    rw [← hcover, Set.mem_iUnion] at hmem
    obtain ⟨i, hi⟩ := hmem
    rw [Walk.mem_edgeSet, hwedges] at hi
    obtain ⟨a, ha⟩ := hi
    refine ⟨(i, a), ?_, ?_⟩
    · dsimp only
      rw [← toSigma_sym2_eq, he, he, ha]
    · rintro ⟨j, b⟩ hjb
      dsimp only at hjb
      rw [← toSigma_sym2_eq, he, he] at hjb
      have hj : s(toSigma x, toSigma y) ∈ (c j).edgeSet := by
        rw [Walk.mem_edgeSet, hwedges]
        exact ⟨b, hjb.symm⟩
      have hij : j = i := by
        by_contra hne
        have hi' : s(toSigma x, toSigma y) ∈ (c i).edgeSet := by
          rw [Walk.mem_edgeSet, hwedges]
          exact ⟨a, ha⟩
        exact Set.disjoint_left.mp (hdisj hne) hj hi'
      subst hij
      rw [hpos j b a (hjb.trans ha)]

/-- The elementary definition of Statement.lean agrees with the Mathlib-vocabulary one. -/
theorem hasC5Decomposition_iff_hasFiveCycleDecomposition (r s t : ℕ) :
    HasC5Decomposition r s t ↔ HasFiveCycleDecomposition (completeTripartiteGraph r s t) :=
  ⟨hasFiveCycleDecomposition_of_hasC5Decomposition r s t,
    hasC5Decomposition_of_hasFiveCycleDecomposition r s t⟩

end TripartiteC5
