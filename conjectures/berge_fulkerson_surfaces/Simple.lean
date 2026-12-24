import conjectures.berge_fulkerson_surfaces.Statement
import conjectures.berge_fulkerson_surfaces.Main

/-!
From the simple graphs of the statement to the graphs with darts of the proof, and back.
-/

namespace BFS

open Finset BergeFulkerson

variable {V : Type}

/-- The simple graph `G` and the cubic graph `C` have the same edges, and `C` has no parallel edges. -/
structure Same (G : SimpleGraph V) (C : Cubic V) : Prop where
  adj : ∀ v w, G.Adj v w ↔ ∃ i, (C.mate (v, i)).1 = w
  inj : ∀ v i j, (C.mate (v, i)).1 = (C.mate (v, j)).1 → i = j

theorem Same.dart {G : SimpleGraph V} {C : Cubic V} (h : Same G C) (d : Dart V) : G.Adj d.1 (C.mate d).1 :=
  (h.adj _ _).2 ⟨d.2, rfl⟩

theorem same_of_regular [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.IsRegularOfDegree 3) :
    ∃ C : Cubic V, Same G C := by
  have h1 : ∀ v, ∃ nb : Fin 3 → V, (∀ i, G.Adj v (nb i)) ∧ Function.Injective nb ∧ ∀ w, G.Adj v w → ∃ i, nb i = w := by
    intro v
    let e := (G.neighborFinset v).equivFinOfCardEq (h v)
    refine ⟨fun i => (e.symm i).1, fun i => ?_, fun i j hij => e.symm.injective (Subtype.ext hij), fun w hw => ⟨e ⟨w, by simpa using hw⟩, by simp⟩⟩
    have := (e.symm i).2
    rwa [SimpleGraph.mem_neighborFinset] at this
  choose nb h2 h3 h4 using h1
  have h5 : ∀ d : Dart V, ∃ j, nb (nb d.1 d.2) j = d.1 := fun d => h4 _ _ (h2 d.1 d.2).symm
  choose j hj using h5
  have hk : ∀ d : Dart V, (nb d.1 d.2, j d).1 = nb d.1 d.2 := fun _ => rfl
  refine ⟨⟨fun d => (nb d.1 d.2, j d), fun d => ?_, fun d hd => ?_⟩, ⟨fun v w => ⟨h4 v w, ?_⟩, fun v a b hab => h3 v hab⟩⟩
  · have e1 : nb (nb d.1 d.2) (j d) = d.1 := hj d
    have e2 := hj (nb d.1 d.2, j d)
    simp only at e2
    refine Prod.ext e1 ?_
    apply h3 d.1
    change nb d.1 (j (nb d.1 d.2, j d)) = nb d.1 d.2
    rwa [e1] at e2
  · have := h2 d.1 d.2
    rw [show nb d.1 d.2 = d.1 from congrArg Prod.fst hd] at this
    exact G.loopless.irrefl _ this
  · rintro ⟨i, rfl⟩
    exact h2 v i

theorem same_of_cubic (C : Cubic V) (h1 : ∀ d, (C.mate d).1 ≠ d.1) (h2 : ∀ d e, d.1 = e.1 → (C.mate d).1 = (C.mate e).1 → d = e) :
    ∃ G : SimpleGraph V, Same G C := by
  refine ⟨⟨fun v w => ∃ i, (C.mate (v, i)).1 = w, ⟨?_⟩, ⟨?_⟩⟩, ⟨fun v w => Iff.rfl, fun v i j h => congrArg Prod.snd (h2 (v, i) (v, j) rfl h)⟩⟩
  · rintro v w ⟨i, rfl⟩
    exact ⟨(C.mate (v, i)).2, by rw [Prod.mk.eta, C.invol]⟩
  · rintro v ⟨i, h⟩
    exact h1 (v, i) h

theorem Same.regular [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : Cubic V} (h : Same G C) : G.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, show G.neighborFinset v = univ.image fun i => (C.mate (v, i)).1 from ?_, card_image_of_injective _ (h.inj v)]
  · simp
  · ext w; simp [h.adj]

/-! ### The six matchings -/

theorem Same.six {G : SimpleGraph V} {C : Cubic V} (h : Same G C) (hB : C.BF) : HasSixMatchings G := by
  classical
  obtain ⟨L, h1, h2, h3⟩ := hB
  let M : Fin 6 → G.Subgraph := fun c =>
    { verts := Set.univ
      Adj := fun v w => ∃ k, (C.mate (v, k)).1 = w ∧ c ∈ L (v, k)
      adj_sub := by rintro v w ⟨k, hk, -⟩; exact (h.adj v w).2 ⟨k, hk⟩
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        rintro v w ⟨k, rfl, hk⟩
        exact ⟨(C.mate (v, k)).2, by rw [Prod.mk.eta, C.invol], by rw [Prod.mk.eta, h1]; exact hk⟩⟩ }
  have hM : ∀ c v w, (M c).Adj v w ↔ ∃ k, (C.mate (v, k)).1 = w ∧ c ∈ L (v, k) := fun _ _ _ => Iff.rfl
  have hall : ∀ c v, ∃ k, c ∈ L (v, k) := by
    intro c v
    have hu : (univ.biUnion fun k => L (v, k)) = univ := by
      apply eq_univ_of_card
      rw [card_biUnion fun i _ j _ hij => h3 v i j hij]
      simp [h2]
    have := mem_univ c
    rw [← hu, mem_biUnion] at this
    obtain ⟨k, -, hk⟩ := this
    exact ⟨k, hk⟩
  have hone : ∀ c v k k', c ∈ L (v, k) → c ∈ L (v, k') → k = k' := by
    intro c v k k' a b
    by_contra hne
    exact Finset.disjoint_left.1 (h3 v k k' hne) a b
  refine ⟨M, fun c => ⟨fun v _ => ?_, fun v => Set.mem_univ v⟩, fun e he => ?_⟩
  · obtain ⟨k, hk⟩ := hall c v
    refine ⟨(C.mate (v, k)).1, (hM _ _ _).2 ⟨k, rfl, hk⟩, ?_⟩
    rintro w hw
    obtain ⟨k', rfl, hk'⟩ := (hM _ _ _).1 hw
    rw [hone c v k k' hk hk']
  · induction e using Sym2.ind with
    | _ v w =>
      rw [SimpleGraph.mem_edgeSet, h.adj] at he
      obtain ⟨k, rfl⟩ := he
      have : {c | s(v, (C.mate (v, k)).1) ∈ (M c).edgeSet} = (L (v, k) : Set (Fin 6)) := by
        ext c
        rw [Set.mem_ofPred_eq, SimpleGraph.Subgraph.mem_edgeSet, hM, mem_coe]
        constructor
        · rintro ⟨k', e, hk'⟩; rw [h.inj v k k' e.symm]; exact hk'
        · intro hk; exact ⟨k, rfl, hk⟩
      rw [this, Set.ncard_coe_finset, h2]

theorem Same.bf {G : SimpleGraph V} {C : Cubic V} (h : Same G C) (hB : HasSixMatchings G) : C.BF := by
  classical
  obtain ⟨M, h1, h2⟩ := hB
  refine ⟨fun d => univ.filter fun c => (M c).Adj d.1 (C.mate d).1, fun d => ?_, fun d => ?_, fun v i j hij => ?_⟩
  · ext c; simp only [mem_filter, mem_univ, true_and, C.invol]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  · rw [← h2 s(d.1, (C.mate d).1) (h.dart d), ← Set.ncard_coe_finset]
    congr 1
    ext c; simp
  · rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [mem_filter, mem_univ, true_and] at hc hc'
    exact hij (h.inj v i j (((h1 c).1 ((h1 c).2 v)).unique hc hc'))

/-! ### Connected and without bridges -/

theorem Same.twoConn [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : Cubic V} (h : Same G C) (hc : G.Connected)
    (hb : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) : C.TwoConn := by
  intro X hX hX'
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb'⟩ : ∃ b, b ∉ X := by
    by_contra hcon; push Not at hcon; exact hX' (eq_univ_iff_forall.2 hcon)
  obtain ⟨p⟩ := hc.preconnected a b
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart (X : Set V) ha hb'
  obtain ⟨i, hi⟩ := (h.adj _ _).1 d.adj
  have hnb := hb s(d.fst, d.snd) d.adj
  rw [SimpleGraph.isBridge_iff, not_not] at hnb
  obtain ⟨p'⟩ := hnb
  obtain ⟨d', -, h1', h2'⟩ := p'.exists_boundary_dart (X : Set V) h1 h2
  have had := d'.adj
  rw [SimpleGraph.deleteEdges_adj] at had
  obtain ⟨i', hi'⟩ := (h.adj _ _).1 had.1
  apply Nat.succ_le_of_lt
  rw [Finset.one_lt_card]
  refine ⟨(d.fst, i), ?_, (d'.fst, i'), ?_, ?_⟩
  · simp only [mem_filter, mem_univ, true_and]; rw [hi]; exact ⟨h1, h2⟩
  · simp only [mem_filter, mem_univ, true_and]; rw [hi']; exact ⟨h1', h2'⟩
  · intro heq
    apply had.2
    simp only [Set.mem_singleton_iff]
    have e1 : d'.fst = d.fst := (congrArg Prod.fst heq).symm
    have e2 : d'.snd = d.snd := hi'.symm.trans ((congrArg (fun z => (C.mate z).1) heq.symm).trans hi)
    exact Sym2.eq_iff.2 (Or.inl ⟨e1, e2⟩)

theorem Same.bridgeless [Fintype V] [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {C : Cubic V} (h : Same G C) (h2 : C.TwoConn) :
    IsBridgelessCubic G := by
  classical
  refine ⟨h.regular, ⟨fun u v => ?_⟩, fun e he hbr => ?_⟩
  · by_contra huv
    have := h2 (univ.filter fun w => G.Reachable u w) ⟨u, by simp⟩ (fun hh => huv (by have := mem_univ v; rw [← hh] at this; simpa using this))
    obtain ⟨d, hd⟩ := card_pos.1 (lt_of_lt_of_le Nat.zero_lt_two this)
    simp only [mem_filter, mem_univ, true_and] at hd
    exact hd.2 (hd.1.trans (h.dart d).reachable)
  · induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.isBridge_iff] at hbr
      have := h2 (univ.filter fun w => (G.deleteEdges {s(a, b)}).Reachable a w) ⟨a, by simp⟩
        (fun hh => hbr (by have := mem_univ b; rw [← hh] at this; simpa using this))
      obtain ⟨d, hd, d', hd', hne⟩ := Finset.one_lt_card.1 (Nat.lt_of_succ_le this)
      simp only [mem_filter, mem_univ, true_and] at hd hd'
      have key : ∀ d : Dart V, (G.deleteEdges {s(a, b)}).Reachable a d.1 → ¬ (G.deleteEdges {s(a, b)}).Reachable a (C.mate d).1 → d.1 = a ∧ (C.mate d).1 = b := by
        intro d h3 h4
        by_cases hs : s(d.1, (C.mate d).1) = s(a, b)
        · rcases Sym2.eq_iff.1 hs with hs | hs
          · exact hs
          · rw [hs.1] at h3; exact absurd h3 hbr
        · refine absurd (h3.trans (SimpleGraph.Adj.reachable ?_)) h4
          rw [SimpleGraph.deleteEdges_adj]
          exact ⟨h.dart d, by simpa using hs⟩
      have k1 := key d hd.1 hd.2
      have k2 := key d' hd'.1 hd'.2
      apply hne
      obtain ⟨v, i⟩ := d
      obtain ⟨v', i'⟩ := d'
      simp only at k1 k2
      obtain ⟨rfl, k1⟩ := k1
      obtain ⟨rfl, k2⟩ := k2
      rw [h.inj _ i i' (k1.trans k2.symm)]

/-! ### The faces -/

section
variable {G : SimpleGraph V} {C : Cubic V} {F : Type} (D : SurfaceDrawing G F)

/-- The position `p` on the walks is at `v`, and the walk comes from `u` or goes to `u`. -/
def At (p : (f : F) × ZMod (D.len f)) (v u : V) : Prop :=
  D.walk p.1 p.2 = v ∧ u ∈ s(D.walk p.1 (p.2 - 1), D.walk p.1 (p.2 + 1))

/-- Along the edge between `v` and `u`. -/
theorem at_next {p : (f : F) × ZMod (D.len f)} {v u : V} (h : At D p v u) :
    ∃ q, At D q u v ∧ q.1 = p.1 ∧ (q = ⟨p.1, p.2 + 1⟩ ∨ q = ⟨p.1, p.2 - 1⟩) := by
  obtain ⟨h1, h2⟩ := h
  rw [Sym2.mem_iff] at h2
  rcases h2 with h2 | h2
  · exact ⟨⟨p.1, p.2 - 1⟩, ⟨h2.symm, by simp [h1]⟩, rfl, Or.inr rfl⟩
  · exact ⟨⟨p.1, p.2 + 1⟩, ⟨h2.symm, by simp [h1]⟩, rfl, Or.inl rfl⟩

theorem at_inj {p p' q : (f : F) × ZMod (D.len f)} {v : V} (h : D.walk p.1 p.2 = v) (h' : D.walk p'.1 p'.2 = v)
    (hq : q = ⟨p.1, p.2 + 1⟩ ∨ q = ⟨p.1, p.2 - 1⟩) (hq' : q = ⟨p'.1, p'.2 + 1⟩ ∨ q = ⟨p'.1, p'.2 - 1⟩) : p = p' := by
  obtain ⟨f, i⟩ := p
  obtain ⟨f', i'⟩ := p'
  obtain ⟨g, k⟩ := q
  simp only [Sigma.mk.injEq] at hq hq'
  have hf : g = f := by rcases hq with h | h <;> exact h.1
  have hf' : g = f' := by rcases hq' with h | h <;> exact h.1
  subst hf
  subst hf'
  simp only [heq_eq_eq, true_and] at hq hq'
  simp only at h h'
  rcases hq with rfl | rfl <;> rcases hq' with hq' | hq'
  · rw [add_right_cancel hq']
  · refine absurd ?_ (D.turn g (i + 1))
    rw [add_sub_cancel_right, h, ← h', hq', sub_add_cancel]
  · refine absurd ?_ (D.turn g (i - 1))
    rw [sub_add_cancel, h, ← h', hq', add_sub_cancel_right]
  · rw [sub_left_inj.1 hq']

include D in
theorem Same.facesC [Fintype V] [Fintype F] (h : Same G C) {c : ℕ} (hc : Fintype.card V ≤ 2 * Fintype.card F + 2 * c) : C.FacesC c := by
  have h1 : ∀ k : V × Fin 3, ∃! p : (f : F) × ZMod (D.len f), D.walk p.1 p.2 = k.1 ∧
      s(D.walk p.1 (p.2 - 1), D.walk p.1 (p.2 + 1)) = s((C.mate (k.1, k.2 + 1)).1, (C.mate (k.1, k.2 + 2)).1) := fun k =>
    D.corner k.1 _ _ (h.dart (k.1, k.2 + 1)) (h.dart (k.1, k.2 + 2)) fun e => by
      have := h.inj _ _ _ e
      revert this; generalize k.2 = i; revert i; decide
  choose P hP hP' using h1
  simp only at hP hP'
  have at1 : ∀ v i, At D (P (v, i + 1)) v (C.mate (v, i)).1 := fun v i => ⟨(hP _).1, by
    rw [(hP _).2, show ((v, i + 1) : V × Fin 3).2 + 2 = i from three_b i]; simp⟩
  have at2 : ∀ v i, At D (P (v, i + 2)) v (C.mate (v, i)).1 := fun v i => ⟨(hP _).1, by
    rw [(hP _).2, show ((v, i + 2) : V × Fin 3).2 + 1 = i from three_a i]; simp⟩
  have ne12 : ∀ v i, P (v, i + 1) ≠ P (v, i + 2) := by
    intro v i he
    have e1 := (hP (v, i + 1)).2
    have e2 := (hP (v, i + 2)).2
    rw [he, e2, show ((v, i + 1) : V × Fin 3).2 + 2 = i from three_b i, show ((v, i + 2) : V × Fin 3).2 + 1 = i from three_a i,
      show ((v, i + 2) : V × Fin 3).2 + 2 = i + 1 from three_c i, show ((v, i + 1) : V × Fin 3).2 + 1 = i + 2 from three_d i, Sym2.eq_swap] at e1
    have := h.inj _ _ _ (Sym2.congr_left.1 e1)
    revert this; clear he e2 e1; revert i; decide
  have third : ∀ (v : V) (p : (f : F) × ZMod (D.len f)), D.walk p.1 p.2 = v → ∃ k, p = P (v, k) := by
    intro v p hp
    have a1 : G.Adj v (D.walk p.1 (p.2 - 1)) := by have := D.adj p.1 (p.2 - 1); rw [sub_add_cancel, hp] at this; exact this.symm
    have a2 : G.Adj v (D.walk p.1 (p.2 + 1)) := by have := D.adj p.1 p.2; rwa [hp] at this
    obtain ⟨i, hi⟩ := (h.adj _ _).1 a1
    obtain ⟨j, hj⟩ := (h.adj _ _).1 a2
    have hij : i ≠ j := by rintro rfl; exact D.turn p.1 p.2 (hi.symm.trans hj)
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, (i = k + 1 ∧ j = k + 2) ∨ (i = k + 2 ∧ j = k + 1) := by
      clear hi hj; revert i j; decide
    refine ⟨k, hP' (v, k) p ⟨hp, ?_⟩⟩
    rw [← hi, ← hj]
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  have both : ∀ v i p, At D p v (C.mate (v, i)).1 → p = P (v, i + 1) ∨ p = P (v, i + 2) := by
    intro v i p hp
    obtain ⟨k, rfl⟩ := third v p hp.1
    have h2 := hp.2
    rw [(hP _).2, Sym2.mem_iff] at h2
    have h3 : i = k + 1 ∨ i = k + 2 := h2.imp (fun e => h.inj _ _ _ e) (fun e => h.inj _ _ _ e)
    have h4 : k = i + 1 ∨ k = i + 2 := by clear h2 hp; revert i k; decide
    exact h4.imp (fun e => by rw [e]) (fun e => by rw [e])
  refine ⟨F, inferInstance, fun k => (P k).1, fun f => ?_, fun d => ?_, hc⟩
  · obtain ⟨k, hk⟩ := third _ ⟨f, 0⟩ rfl
    exact ⟨_, (congrArg Sigma.fst hk).symm⟩
  · obtain ⟨v, i⟩ := d
    obtain ⟨⟨u, j⟩, hm⟩ : ∃ e, C.mate (v, i) = e := ⟨_, rfl⟩
    rw [hm]
    have hv : (C.mate (u, j)).1 = v := by rw [← hm, C.invol]
    have b1 := at1 v i
    have b2 := at2 v i
    rw [hm] at b1 b2
    obtain ⟨q1, c1, d1, e1⟩ := at_next D b1
    obtain ⟨q2, c2, d2, e2⟩ := at_next D b2
    have hne : q1 ≠ q2 := by
      rintro rfl
      exact ne12 v i (at_inj D b1.1 b2.1 e1 e2)
    rw [← hv] at c1 c2
    simp only
    rw [← d1, ← d2]
    rcases both u j q1 c1 with r1 | r1 <;> rcases both u j q2 c2 with r2 | r2
    · exact absurd (r1.trans r2.symm) hne
    · rw [r1, r2]
    · rw [r1, r2]; exact Sym2.eq_swap
    · exact absurd (r1.trans r2.symm) hne

end

/-- `vertices - edges + discs` for a cubic graph. -/
theorem euler [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (h : G.IsRegularOfDegree 3) {f c : ℕ}
    (hx : -(c : ℤ) ≤ (Fintype.card V : ℤ) - G.edgeFinset.card + f) : Fintype.card V ≤ 2 * f + 2 * c := by
  have := G.sum_degrees_eq_twice_card_edges
  simp only [h.degree_eq, sum_const, card_univ, smul_eq_mul] at this
  omega

/-- `main_c` with the small graphs simple. -/
theorem main_simple (K : Checks) (c : ℕ)
    (small : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsBridgelessCubic G → Fintype.card V ≤ 120 * c → HasSixMatchings G) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Cubic V), G.TwoConn → G.FacesC c → G.BF := by
  have key : ∀ n : ℕ, Smaller c n := by
    intro n
    induction n with
    | zero => intro W _ _ G h; omega
    | succ n ih =>
      intro W _ _ C hn h2 hF
      by_contra hb
      have hle : Smaller c (Fintype.card W) := by
        intro W' _ _ G' h'
        exact ih W' G' (by omega)
      have M : Min C c := ⟨fun X a b => by convert h2 X a b, hF, hle, hb⟩
      obtain ⟨G, hG⟩ := same_of_cubic C (no_loop M) (fun d e h h' => no_digon M h h')
      have : Nonempty W := by
        by_contra hW
        rw [not_nonempty_iff] at hW
        exact hb ⟨fun d => isEmptyElim d.1, fun d => isEmptyElim d.1, fun d => isEmptyElim d.1, fun v => isEmptyElim v⟩
      classical
      exact hb (hG.bf (small W G (hG.bridgeless (by convert h2)) (M.card_le K)))
  intro V _ _ G h2 hF
  exact key (Fintype.card V + 1) V G (Nat.lt_succ_self _) h2 hF

theorem claim_of (K : Checks) : Claim := by
  have key : ∀ c : ℕ,
      (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsBridgelessCubic G → Fintype.card V ≤ 120 * c → HasSixMatchings G) →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        IsBridgelessCubic G → DrawnWithEulerCharAtLeast G (-c) → HasSixMatchings G := by
    intro c small V _ _ G _ hG hD
    obtain ⟨C, hC⟩ := same_of_regular G hG.cubic
    obtain ⟨F, _, D, hF⟩ := hD
    exact hC.six (main_simple K c small V C (hC.twoConn hG.connected hG.bridgeless) (hC.facesC D (euler hG.cubic hF)))
  refine ⟨fun V _ _ G _ hG hD => key 0 ?_ V G hG (by simpa using hD), key⟩
  intro W _ _ G _ hG hW
  obtain ⟨v⟩ := hG.connected.nonempty
  exact absurd (Fintype.card_pos_iff.2 ⟨v⟩) (by omega)

end BFS
