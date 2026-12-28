import conjectures.queue_paper.Statement

/-! Section 2, second part: the tree `T`, the active sets and the graph `G_D`. -/

namespace QueuePaper

open SimpleGraph

theorem k₀_eq (D : ℕ) : k₀ D = 3 * D ^ 4 := by unfold k₀ N; ring

/-! ### Nodes -/

namespace Node

/-- The depths of the kept set of a node. -/
def kept : Node → Finset ℕ
  | root => ∅
  | child _ K _ => K

variable {D : ℕ}

theorem anc_of_ge {p : Node} {s : ℕ} (h : p.depth ≤ s) : p.anc s = p := by
  cases p with
  | root => rfl
  | child p K i =>
    simp only [depth] at h
    rw [anc, ite_eq_right (by omega)]

theorem anc_self (p : Node) : p.anc p.depth = p := anc_of_ge le_rfl

theorem depth_anc {p : Node} {s : ℕ} (h : s ≤ p.depth) : (p.anc s).depth = s := by
  induction p with
  | root => simp only [depth] at h; simp [anc, depth]; omega
  | child p K i ih =>
    simp only [depth] at h
    by_cases h1 : s ≤ p.depth
    · rw [anc, ite_eq_left h1, ih h1]
    · rw [anc, ite_eq_right h1, depth]; omega

theorem anc_anc {p : Node} {s t : ℕ} (h : s ≤ t) : (p.anc t).anc s = p.anc s := by
  induction p with
  | root => rfl
  | child p K i ih =>
    by_cases h1 : t ≤ p.depth
    · rw [anc, ite_eq_left h1, ih, anc, ite_eq_left (h.trans h1)]
    · rw [show (child p K i).anc t = child p K i from anc_of_ge (by simp only [depth]; omega)]

theorem inTree_anc {p : Node} (h : p.InTree D) (s : ℕ) : (p.anc s).InTree D := by
  induction p with
  | root => trivial
  | child p K i ih =>
    by_cases h1 : s ≤ p.depth
    · rw [anc, ite_eq_left h1]; exact ih h.1
    · rw [anc, ite_eq_right h1]; exact h

theorem depth_le {p : Node} (h : p.InTree D) : p.depth ≤ L D := by
  cases p with
  | root => exact Nat.zero_le _
  | child p K i => exact h.2.1

theorem depth_pos {p : Node} (h : p ≠ root) : 1 ≤ p.depth := by
  cases p with
  | root => exact absurd rfl h
  | child p K i => simp [depth]

theorem ne_root_of_depth {p : Node} (h : 1 ≤ p.depth) : p ≠ root := by
  rintro rfl; simp [depth] at h

/-- The active set of a node other than the root is its kept set and its new left vertex. -/
theorem act_eq {p : Node} (h : p ≠ root) : p.act = insert p.depth p.kept := by
  cases p with
  | root => exact absurd rfl h
  | child p K i => rfl

theorem act_bounds {p : Node} (h : p.InTree D) {s : ℕ} (hs : s ∈ p.act) :
    1 ≤ s ∧ s ≤ p.depth := by
  induction p with
  | root => simp [act] at hs
  | child p K i ih =>
    rw [act, Finset.mem_insert] at hs
    rcases hs with rfl | hs
    · simp [depth]
    · have := ih h.1 (h.2.2.1 hs)
      simp only [depth]; omega

theorem kept_lt {p : Node} (h : p.InTree D) {s : ℕ} (hs : s ∈ p.kept) : 1 ≤ s ∧ s < p.depth := by
  cases p with
  | root => simp [kept] at hs
  | child p K i =>
    have := act_bounds h.1 (h.2.2.1 hs)
    simp only [depth]; omega

/-- If `z_u` belongs to `A_p`, then it belongs to the active set of every node on the path
from `u` to `p`. -/
theorem act_anc {p : Node} (h : p.InTree D) {s t : ℕ} (hs : s ∈ p.act) (hst : s ≤ t) :
    s ∈ (p.anc t).act := by
  induction p with
  | root => exact hs
  | child p K i ih =>
    by_cases h1 : t ≤ p.depth
    · rw [anc, ite_eq_left h1]
      rw [act, Finset.mem_insert] at hs
      exact ih h.1 (h.2.2.1 (hs.resolve_left (by omega)))
    · rw [anc, ite_eq_right h1]; exact hs

theorem kept_anc {p : Node} (h : p.InTree D) {s t : ℕ} (hs : s ∈ p.act) (hst : s < t)
    (ht : t ≤ p.depth) : s ∈ (p.anc t).kept := by
  have h1 := act_anc h hs hst.le
  have h2 := depth_anc ht
  rw [act_eq (ne_root_of_depth (by omega)), h2, Finset.mem_insert] at h1
  exact h1.resolve_left (by omega)

theorem card_act {p : Node} (h : p.InTree D) : p.act.card ≤ k₀ D := by
  cases p with
  | root => simp [act]
  | child p K i => exact (Finset.card_insert_le _ _).trans h.2.2.2.1

theorem finite_inTree (D : ℕ) : {p : Node | p.InTree D}.Finite := by
  have key : ∀ n, {p : Node | p.InTree D ∧ p.depth ≤ n}.Finite := by
    intro n
    induction n with
    | zero =>
      refine (Set.finite_singleton root).subset ?_
      rintro p ⟨_, h⟩
      cases p with
      | root => rfl
      | child p K i => simp [depth] at h
    | succ n ih =>
      have fin := ((ih.prod ((Finset.range (n + 2)).powerset.finite_toSet)).prod
        (Set.finite_Iio (M D))).image fun x => child x.1.1 x.1.2 x.2
      refine (fin.insert root).subset ?_
      rintro p ⟨h, hd⟩
      cases p with
      | root => exact .inl rfl
      | child p K i =>
        simp only [depth] at hd
        refine .inr ⟨((p, K), i), ⟨⟨⟨h.1, Nat.le_of_succ_le_succ hd⟩, ?_⟩, h.2.2.2.2⟩, rfl⟩
        rw [Finset.mem_coe, Finset.mem_powerset]
        intro s hs
        have := act_bounds h.1 (h.2.2.1 hs)
        rw [Finset.mem_range]; omega
  exact (key (L D)).subset fun p h => ⟨h, depth_le h⟩

end Node

/-! ### The set `P` -/

instance (D : ℕ) : Finite (P D) :=
  ((Node.finite_inTree D).subset (fun _ h => h.1 :
    {p : Node | p.InTree D ∧ p ≠ .root} ⊆ {p | p.InTree D})).to_subtype

instance (D : ℕ) : Finite (Left D) :=
  Finite.of_injective Left.node fun ⟨_⟩ ⟨_⟩ h => congrArg Left.mk h

instance (D : ℕ) : Finite (Right D) :=
  Finite.of_injective Right.node fun ⟨_⟩ ⟨_⟩ h => congrArg Right.mk h

namespace P

variable {D : ℕ}

def depth (p : P D) : ℕ := p.1.depth
def act (p : P D) : Finset ℕ := p.1.act
def kept (p : P D) : Finset ℕ := p.1.kept

theorem depth_pos (p : P D) : 1 ≤ p.depth := Node.depth_pos p.2.2

/-- For `1 ≤ s ≤ depth p`, the node at depth `s` on the path from the root to `p`. -/
def up (p : P D) (s : ℕ) : P D :=
  ⟨p.1.anc (max s 1), Node.inTree_anc p.2.1 _, by
    by_cases h : max s 1 ≤ p.1.depth
    · exact Node.ne_root_of_depth (by rw [Node.depth_anc h]; omega)
    · rw [Node.anc_of_ge (by omega)]; exact p.2.2⟩

theorem up_val (p : P D) {s : ℕ} (hs : 1 ≤ s) : (p.up s).1 = p.1.anc s := by
  simp [up, hs]

theorem depth_up (p : P D) {s : ℕ} (hs : 1 ≤ s) (h : s ≤ p.depth) : (p.up s).depth = s := by
  unfold depth; rw [up_val p hs, Node.depth_anc h]

theorem up_of_ge (p : P D) {s : ℕ} (h : p.depth ≤ s) : p.up s = p :=
  Subtype.ext (by rw [up_val p (p.depth_pos.trans h), Node.anc_of_ge h])

theorem up_self (p : P D) : p.up p.depth = p := p.up_of_ge le_rfl

theorem up_up (p : P D) {s t : ℕ} (hs : 1 ≤ s) (h : s ≤ t) : (p.up t).up s = p.up s :=
  Subtype.ext (by rw [up_val _ hs, up_val _ (hs.trans h), up_val _ hs, Node.anc_anc h])

theorem act_bounds (p : P D) {s : ℕ} (hs : s ∈ p.act) : 1 ≤ s ∧ s ≤ p.depth :=
  Node.act_bounds p.2.1 hs

theorem kept_bounds (p : P D) {s : ℕ} (hs : s ∈ p.kept) : 1 ≤ s ∧ s < p.depth :=
  Node.kept_lt p.2.1 hs

theorem act_eq (p : P D) : p.act = insert p.depth p.kept := Node.act_eq p.2.2

theorem kept_subset (p : P D) : p.kept ⊆ p.act := by
  rw [act_eq]; exact Finset.subset_insert _ _

theorem self_mem_act (p : P D) : p.depth ∈ p.act := by
  rw [act_eq]; exact Finset.mem_insert_self _ _

theorem act_up (p : P D) {s t : ℕ} (hs : s ∈ p.act) (h : s ≤ t) : s ∈ (p.up t).act := by
  unfold act; rw [up_val p ((p.act_bounds hs).1.trans h)]
  exact Node.act_anc p.2.1 hs h

theorem kept_up (p : P D) {s t : ℕ} (hs : s ∈ p.act) (h : s < t) (ht : t ≤ p.depth) :
    s ∈ (p.up t).kept := by
  unfold kept; rw [up_val p (by omega)]
  exact Node.kept_anc p.2.1 hs h ht

end P

variable {D : ℕ}

/-- `z_u` and `y_p` are adjacent if and only if `u` lies on the path from the root to `p`, at a
depth that belongs to the active set of `p`. -/
theorem edge_iff {u p : P D} : Edge D ⟨u⟩ ⟨p⟩ ↔ u.depth ∈ p.act ∧ p.up u.depth = u := by
  constructor
  · rintro ⟨s, hs, h⟩
    have hb := p.act_bounds hs
    have e : u = p.up s := Subtype.ext (h.trans (p.up_val hb.1).symm)
    have : u.depth = s := by rw [e, p.depth_up hb.1 hb.2]
    rw [this]
    exact ⟨hs, e.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨u.depth, h1, ?_⟩
    rw [← p.up_val u.depth_pos, h2]

theorem edge_up (p : P D) {s : ℕ} (hs : s ∈ p.act) : Edge D ⟨p.up s⟩ ⟨p⟩ := by
  have hb := p.act_bounds hs
  rw [edge_iff, p.depth_up hb.1 hb.2]
  exact ⟨hs, rfl⟩

theorem edge_self (p : P D) : Edge D ⟨p⟩ ⟨p⟩ := by
  have := edge_up p p.self_mem_act
  rwa [p.up_self] at this

/-! ### The names of nodes match the paper's description -/

/-- `A_q = K ∪ {z_q}` for the child `q = (p, K, i)`. -/
theorem active_child (p : Node) (K : Finset ℕ) (hK : ∀ s ∈ K, s ≤ p.depth) (i : ℕ) :
    (Node.child p K i).active = insert (Node.child p K i) ((fun s => p.anc s) '' K) := by
  ext u
  simp only [Node.active, Node.act, Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_insert_iff,
    Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact .inl (Node.anc_of_ge le_rfl)
    · exact .inr ⟨s, hs, by rw [Node.anc, ite_eq_left (hK s hs)]⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨p.depth + 1, .inl rfl, (Node.anc_of_ge le_rfl).symm⟩
    · exact ⟨s, .inr hs, by rw [Node.anc, ite_eq_left (hK s hs)]⟩

/-- Every subset of the active set of a node is given by exactly one set of depths, with the
same number of elements. -/
theorem kept_sets {p : Node} (hp : p.InTree D) (S : Set Node) (hS : S ⊆ p.active) :
    ∃! K : Finset ℕ, K ⊆ p.act ∧ S = (fun s => p.anc s) '' K ∧ S.ncard = K.card := by
  classical
  have inj : ∀ s ∈ p.act, ∀ t ∈ p.act, p.anc s = p.anc t → s = t := by
    intro s hs t ht h
    have := congrArg Node.depth h
    rwa [Node.depth_anc (Node.act_bounds hp hs).2, Node.depth_anc (Node.act_bounds hp ht).2] at this
  have card : ∀ K : Finset ℕ, K ⊆ p.act → ((fun s => p.anc s) '' (K : Set ℕ)).ncard = K.card := by
    intro K hK
    rw [Set.InjOn.ncard_image fun s hs t ht h => inj s (hK hs) t (hK ht) h, Set.ncard_coe_finset]
  have eq : S = (fun s => p.anc s) '' (p.act.filter fun s => p.anc s ∈ S : Finset ℕ) := by
    ext u
    simp only [Finset.coe_filter, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · intro hu
      obtain ⟨s, hs, rfl⟩ := hS hu
      exact ⟨s, ⟨hs, hu⟩, rfl⟩
    · rintro ⟨s, ⟨_, hs⟩, rfl⟩
      exact hs
  refine ⟨p.act.filter fun s => p.anc s ∈ S, ⟨Finset.filter_subset _ _, eq, ?_⟩, ?_⟩
  · conv_lhs => rw [eq]
    exact card _ (Finset.filter_subset _ _)
  · rintro K ⟨hK, rfl, _⟩
    ext s
    simp only [Finset.mem_filter, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hs
      exact ⟨hK hs, s, hs, rfl⟩
    · rintro ⟨hs, t, ht, e⟩
      rwa [← inj t (hK ht) s hs e]

/-! ### Trees given by parents -/

section Parent

variable {ι : Type} (root : ι) (parent : ι → ι) (depth : ι → ℕ)

/-- Every node other than the root is joined to its parent. -/
def parentGraph (down : ∀ i, i ≠ root → depth (parent i) < depth i) : SimpleGraph ι where
  Adj i j := (i ≠ root ∧ j = parent i) ∨ (j ≠ root ∧ i = parent j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    rintro i (⟨h, e⟩ | ⟨h, e⟩) <;> · have := down i h; rw [← e] at this; omega⟩

variable (down : ∀ i, i ≠ root → depth (parent i) < depth i)

/-- A set that contains, with every node except `t`, also its parent, is connected. -/
theorem parent_connected (S : Set ι) (t : ι) (ht : t ∈ S)
    (hS : ∀ i ∈ S, i ≠ t → i ≠ root ∧ parent i ∈ S) :
    ((parentGraph root parent depth down).induce S).Connected := by
  have reach : ∀ n, ∀ i (hi : i ∈ S), depth i = n →
      ((parentGraph root parent depth down).induce S).Reachable ⟨i, hi⟩ ⟨t, ht⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hn
      by_cases h : i = t
      · subst h; rfl
      · obtain ⟨h1, h2⟩ := hS i hi h
        have a : ((parentGraph root parent depth down).induce S).Adj ⟨i, hi⟩ ⟨parent i, h2⟩ :=
          .inl ⟨h1, rfl⟩
        exact a.reachable.trans (ih _ (hn ▸ down i h1) _ h2 rfl)
  have : Nonempty S := ⟨⟨t, ht⟩⟩
  exact ⟨fun a b => (reach _ a.1 a.2 rfl).trans (reach _ b.1 b.2 rfl).symm⟩

theorem parent_isTree [Finite ι] : (parentGraph root parent depth down).IsTree := by
  classical
  have := Fintype.ofFinite ι
  have con : (parentGraph root parent depth down).Connected := by
    have h := parent_connected root parent depth down Set.univ root (Set.mem_univ _)
      (fun i _ h => ⟨h, Set.mem_univ _⟩)
    exact (Iso.connected_iff (SimpleGraph.induceUnivIso _)).mp h
  rw [isTree_iff_connected_and_card]
  refine ⟨con, ?_⟩
  let f : {i // i ≠ root} → (parentGraph root parent depth down).edgeSet :=
    fun i => ⟨s(i.1, parent i.1), .inl ⟨i.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ h
      rcases Sym2.eq_iff.mp (Subtype.mk.inj h) with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · have a := down i hi
        have b := down j hj
        simp only at h1 h2 a b
        rw [h2] at a; rw [← h1] at b
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ i j =>
        have he' : (i ≠ root ∧ j = parent i) ∨ (j ≠ root ∧ i = parent j) := he
        rcases he' with ⟨h, e⟩ | ⟨h, e⟩
        · exact ⟨⟨i, h⟩, Subtype.ext (by simp [f, e])⟩
        · exact ⟨⟨j, h⟩, Subtype.ext (by simp only [f]; rw [← e]; exact Sym2.eq_swap)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Nat.card_eq_fintype_card]
  have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨root⟩
  simp only [Fintype.card_unique]
  omega

end Parent

/-! ### Lemma 2.4 -/

/-- The parent of a node of `T`. -/
def treeParent (D : ℕ) : {p : Node // p.InTree D} → {p : Node // p.InTree D}
  | ⟨.root, h⟩ => ⟨.root, h⟩
  | ⟨.child p _ _, h⟩ => ⟨p, h.1⟩

open Classical in
/-- The tree-decomposition of `G_D` over the tree `T`: the bag of `p ∈ P` is `A_p ∪ {y_p}`,
and the bag of the root is empty. -/
noncomputable def decomposition (D : ℕ) : TreeDecomposition (GD D) :=
  let _ : Fintype (Left D ⊕ Right D) := Fintype.ofFinite _
  let root : {p : Node // p.InTree D} := ⟨.root, trivial⟩
  have down : ∀ i : {p : Node // p.InTree D}, i ≠ root → (treeParent D i).1.depth < i.1.depth := by
    rintro ⟨_ | ⟨p, K, i⟩, h⟩ hne
    · exact absurd rfl hne
    · simp [treeParent, Node.depth]
  have fin : Finite {p : Node // p.InTree D} := (Node.finite_inTree D).to_subtype
  { Node := {p : Node // p.InTree D}
    finite := fin
    tree := parentGraph root (treeParent D) (fun p => p.1.depth) down
    isTree := parent_isTree _ _ _ _
    bag := fun t => Finset.univ.filter fun v => match v with
      | .inl x => x.node.1 ∈ t.1.active
      | .inr y => y.node.1 = t.1
    connected := by
      rintro (⟨⟨p, hp, hr⟩⟩ | ⟨⟨p, hp, hr⟩⟩)
      · refine parent_connected _ _ _ _ _ ⟨p, hp⟩ ?_ ?_
        · have : p ∈ p.active := edge_self (⟨p, hp, hr⟩ : P D)
          simpa using this
        · rintro ⟨q, hq⟩ hi hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
          obtain ⟨s, hs, e⟩ := hi
          cases q with
          | root => simp [Node.act] at hs
          | child q K i =>
            refine ⟨(fun h => by cases congrArg Subtype.val h), ?_⟩
            rw [Node.act, Finset.mem_insert] at hs
            rcases hs with rfl | hs
            · exact absurd (Subtype.ext (e.trans (Node.anc_of_ge le_rfl)).symm) hne
            · have hb := Node.act_bounds hq.1 (hq.2.2.1 hs)
              exact ⟨s, hq.2.2.1 hs, by rw [e, Node.anc, ite_eq_left hb.2]; rfl⟩
      · refine parent_connected _ _ _ _ _ ⟨p, hp⟩ (by simp) ?_
        rintro ⟨q, hq⟩ hi hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        exact absurd (Subtype.ext hi.symm) hne
    edge := by
      rintro (x | y) (x' | y') h
      · exact h.elim
      · have h : x.node.1 ∈ y'.node.1.active := h
        exact ⟨⟨y'.node.1, y'.node.2.1⟩, by simpa using h, by simp⟩
      · have h : x'.node.1 ∈ y.node.1.active := h
        exact ⟨⟨y.node.1, y.node.2.1⟩, by simp, by simpa using h⟩
      · exact h.elim }

/-- **Lemma 2.4.** `G_D` has a tree-decomposition of width at most `k₀ = 3 D^4`. -/
theorem lemma_2_4 (D : ℕ) :
    ∃ T : TreeDecomposition (GD D), ∀ t, (T.bag t).card ≤ 3 * D ^ 4 + 1 := by
  classical
  refine ⟨decomposition D, ?_⟩
  rintro ⟨t, ht⟩
  rw [← k₀_eq]
  by_cases hr : t = .root
  · subst hr
    have : (decomposition D).bag ⟨.root, ht⟩ = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun v hv => ?_
      have hv := (Finset.mem_filter.mp hv).2
      rcases v with x | y
      · obtain ⟨s, hs, _⟩ := hv
        simp [Node.act] at hs
      · exact y.node.2.2 hv
    rw [this]; exact Nat.zero_le _
  · let p : P D := ⟨t, ht, hr⟩
    have sub : (decomposition D).bag ⟨t, ht⟩ ⊆
        (p.act.image fun s => (Sum.inl ⟨p.up s⟩ : Left D ⊕ Right D)) ∪ {.inr ⟨p⟩} := by
      intro v hv
      have hv := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
      rcases v with ⟨⟨x⟩⟩ | ⟨⟨y⟩⟩
      · have he : Edge D ⟨x⟩ ⟨p⟩ := hv
        rw [edge_iff] at he
        exact .inl ⟨x.depth, he.1, by rw [he.2]⟩
      · have : y = p := Subtype.ext hv
        exact .inr (by rw [this])
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_singleton]
    exact Nat.succ_le_succ (Finset.card_image_le.trans (Node.card_act ht))

end QueuePaper
