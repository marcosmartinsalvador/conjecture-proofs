import conjectures.queue_paper.Theorem13

/-! Section 4: Propositions 4.1 and 4.2, and the lower bound on `Q(k)` in the final display. -/

namespace QueuePaper

open SimpleGraph

/-! ### Proposition 4.1 -/

/-- The position of a node in a depth-first traversal: the list of (codes of) the steps from the
root, compared lexicographically. -/
def Node.key : Node → List ℕ
  | .root => []
  | .child p K i => p.key ++ [Encodable.encode (K, i)]

theorem Node.key_length (p : Node) : p.key.length = p.depth := by
  induction p with
  | root => rfl
  | child p K i ih => simp [Node.key, Node.depth, ih]

theorem Node.key_injective : Function.Injective Node.key := by
  intro p
  induction p with
  | root =>
    intro q h
    cases q with
    | root => rfl
    | child q K i => simp [Node.key] at h
  | child p K i ih =>
    intro q h
    cases q with
    | root => simp [Node.key] at h
    | child q K' i' =>
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      have h3 := Encodable.encode_injective (List.singleton_inj.mp h2)
      rw [ih h1, (Prod.mk.inj h3).1, (Prod.mk.inj h3).2]

theorem Node.key_anc (p : Node) (s : ℕ) : (p.anc s).key <+: p.key := by
  induction p with
  | root => exact List.prefix_refl _
  | child p K i ih =>
    unfold Node.anc
    split_ifs
    · exact ih.trans (List.prefix_append _ _)
    · exact List.prefix_refl _

/-- **Proposition 4.1.** -/
theorem proposition_4_1 (D : ℕ) : queueNumber (GD D) ≤ 2 ^ D := by
  -- left vertices before right vertices, both by a depth-first traversal
  let pos : Left D ⊕ Right D → ℕ ×ₗ List ℕ := fun x =>
    x.elim (fun z => toLex (0, z.node.1.key)) fun y => toLex (1, y.node.1.key)
  have inj : Function.Injective pos := by
    rintro (⟨⟨p⟩⟩ | ⟨⟨p⟩⟩) (⟨⟨q⟩⟩ | ⟨⟨q⟩⟩) h
    · have h := (Prod.mk.inj (toLex.injective h)).2
      have h : p = q := Subtype.ext (Node.key_injective h)
      rw [h]
    · exact absurd (Prod.mk.inj (toLex.injective h)).1 (by norm_num)
    · exact absurd (Prod.mk.inj (toLex.injective h)).1 (by norm_num)
    · have h := (Prod.mk.inj (toLex.injective h)).2
      have h : p = q := Subtype.ext (Node.key_injective h)
      rw [h]
  have hL : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have : Nonempty (Fin (2 ^ D)) := ⟨⟨0, hL⟩⟩
  -- the queue of an edge is the depth of its left end
  let R (i : Fin (2 ^ D)) (a b : Left D ⊕ Right D) : Prop :=
    ∃ u q : P D, Edge D ⟨u⟩ ⟨q⟩ ∧ u.depth = i + 1 ∧ a = .inl ⟨u⟩ ∧ b = .inr ⟨q⟩
  have h := HasQueueLayout.of_rel (G := GD D) (ι := Fin (2 ^ D)) pos inj
    (fun i a b => R i a b ∨ R i b a) (fun i a b => Or.symm) ?_ ?_
  · rw [Fintype.card_fin] at h
    exact queueNumber_le hL h
  · have hdepth : ∀ u : P D, ∃ i : Fin (2 ^ D), u.depth = i + 1 := by
      intro u
      have h1 := u.depth_pos
      have h2 : u.depth ≤ 2 ^ D := Node.depth_le u.2.1
      exact ⟨⟨u.depth - 1, by omega⟩, by simp only; omega⟩
    rintro (⟨⟨u⟩⟩ | ⟨⟨q⟩⟩) (⟨⟨u'⟩⟩ | ⟨⟨q'⟩⟩) h
    · exact h.elim
    · obtain ⟨i, hi⟩ := hdepth u
      exact ⟨i, .inl ⟨u, q', h, hi, rfl, rfl⟩⟩
    · obtain ⟨i, hi⟩ := hdepth u'
      exact ⟨i, .inr ⟨u', q, h, hi, rfl, rfl⟩⟩
    · exact h.elim
  · -- the first end of an edge is its left end
    have first : ∀ i a b, (R i a b ∨ R i b a) → pos a < pos b → R i a b := by
      rintro i a b (h | ⟨u, q, _, _, rfl, rfl⟩) lt
      · exact h
      · have := Prod.Lex.lt_iff.mp lt
        simp [pos] at this
    rintro i a b c d h h' ⟨h1, h2, h3⟩
    obtain ⟨u, q, e, hu, rfl, rfl⟩ := first i a b h (h1.trans (h2.trans h3))
    obtain ⟨u', q', e', hu', rfl, rfl⟩ := first i c d h' h2
    have lt1 : u.1.key < u'.1.key := by
      have := Prod.Lex.lt_iff.mp h1
      simpa [pos] using this
    have lt2 : q'.1.key < q.1.key := by
      have := Prod.Lex.lt_iff.mp h3
      simpa [pos] using this
    have pre : ∀ {u q : P D}, Edge D ⟨u⟩ ⟨q⟩ → u.1.key <+: q.1.key := by
      rintro u q ⟨s, _, hs⟩
      rw [hs]
      exact Node.key_anc _ _
    obtain ⟨x, hx⟩ := pre e
    obtain ⟨x', hx'⟩ := pre e'
    have hl : u.1.key.length = u'.1.key.length := by
      rw [Node.key_length, Node.key_length]
      exact hu.trans hu'.symm
    have := append_lt_append hl lt1 x x'
    rw [hx, hx'] at this
    exact lt_asymm this lt2

/-! ### The treewidth of complete bipartite graphs -/

/-- A graph that contains the complete bipartite graph `K_{m,n}` with `n ≥ m ≥ 1` has treewidth
at least `m`. -/
theorem le_treewidth_of_complete_bipartite {V : Type} [Finite V] {G : SimpleGraph V}
    (A B : Finset V) (h : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) {m : ℕ} (hm : 1 ≤ m) (hA : m ≤ A.card)
    (hB : m ≤ B.card) : m ≤ treewidth G := by
  classical
  obtain ⟨T, hT⟩ := treewidth_spec G
  obtain ⟨r⟩ := T.isTree.connected.nonempty
  choose top htop H using fun v => exists_top T.isTree r {t | v ∈ T.bag t} (T.connected v)
  let len (v : V) : ℕ := (rootPath T.isTree r (top v)).length
  -- the top of a vertex lies in the subtrees of its neighbours with higher tops
  have meet : ∀ x y, G.Adj x y → len y ≤ len x → y ∈ T.bag (top x) := by
    intro x y hxy hl
    obtain ⟨t, hx, hy⟩ := T.edge x y hxy
    have h1 := (H x t hx).1
    obtain ⟨h2, h3⟩ := H y t hy
    refine h3 (top x) ?_ h1
    rcases Anc.total T.isTree r h2 h1 with h4 | h4
    · exact h4
    · have := Anc.antisymm T.isTree r h4 (by
        have e := List.IsPrefix.eq_of_length_le h4 hl
        unfold Anc; rw [e])
      rw [this]; exact Anc.refl T.isTree r _
  have bound : ∀ (x : V) (C : Finset V), m ≤ C.card → (∀ y ∈ C, G.Adj x y ∧ len y ≤ len x) →
      m ≤ treewidth G := by
    intro x C hC hx
    have h1 : insert x C ⊆ T.bag (top x) := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact htop y
      · exact meet x y (hx y hy).1 (hx y hy).2
    have h2 := (Finset.card_le_card h1).trans (hT _)
    rw [Finset.card_insert_of_notMem fun h => (hx x h).1.ne rfl] at h2
    omega
  -- take the vertex with the deepest top
  have neA : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (A ∪ B) len (neA.mono Finset.subset_union_left)
  rcases Finset.mem_union.mp hx with hxA | hxB
  · exact bound x B hB fun y hy => ⟨h x hxA y hy, hmax y (Finset.mem_union_right _ hy)⟩
  · exact bound x A hA fun y hy => ⟨(h y hy x hxB).symm, hmax y (Finset.mem_union_left _ hy)⟩

/-! ### Proposition 4.2 -/

/-- The node of depth `m` that is reached from the root by always keeping the whole active set. -/
def fullNode : ℕ → Node
  | 0 => .root
  | m + 1 => .child (fullNode m) (fullNode m).act 0

theorem fullNode_depth (m : ℕ) : (fullNode m).depth = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [fullNode, Node.depth, ih]

theorem fullNode_act (m : ℕ) : (fullNode m).act = Finset.Icc 1 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change insert ((fullNode m).depth + 1) (fullNode m).act = _
    rw [ih, fullNode_depth]
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega

theorem fullNode_inTree {D : ℕ} : ∀ m, m ≤ L D → m ≤ k₀ D →
    (fullNode m).InTree D := by
  intro m
  induction m with
  | zero => intro _ _; trivial
  | succ m ih =>
    intro h1 h2
    refine ⟨ih (by omega) (by omega), by rw [fullNode_depth]; omega, le_rfl, ?_, ?_⟩
    · rw [fullNode_act, Nat.card_Icc]; omega
    · have : 0 < k₀ D := by omega
      unfold M L; positivity

/-- The bound in the proof of Proposition 4.2, for every `D`. -/
theorem treewidth_GD_ge {D : ℕ} (hD : 1 ≤ D) : min (L D) (k₀ D) - 1 ≤ treewidth (GD D) := by
  classical
  have hL : 2 ≤ L D := by unfold L; exact Nat.le_self_pow (by omega) 2
  have hk : 3 ≤ k₀ D := by
    rw [k₀_eq]
    have : 0 < D ^ 4 := by positivity
    omega
  obtain ⟨m, hm⟩ : ∃ m, m = min (L D) (k₀ D) - 1 := ⟨_, rfl⟩
  rw [← hm]
  have h1 : 1 ≤ m := by omega
  have h2 : m < L D := by omega
  have h3 : m + 1 ≤ k₀ D := by omega
  have tree := fullNode_inTree m h2.le (by omega)
  -- the `M` children with the whole active set as kept set
  let q (i : Fin (M D)) : P D := childP tree (by rw [fullNode_depth]; exact h2)
    (K := (fullNode m).act) le_rfl (by rw [fullNode_act, Nat.card_Icc]; omega) i
  have hq : ∀ i, (q i).act = Finset.Icc 1 (m + 1) := by
    intro i
    change insert ((fullNode m).depth + 1) (fullNode m).act = _
    rw [fullNode_act, fullNode_depth]
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hd : ∀ i, (q i).depth = m + 1 := fun i => by
    change (fullNode m).depth + 1 = _; rw [fullNode_depth]
  have hup : ∀ i j s, 1 ≤ s → s ≤ m → (q i).up s = (q j).up s := by
    intro i j s hs hsm
    refine Subtype.ext ?_
    rw [P.up_val _ hs, P.up_val _ hs]
    have : s ≤ (fullNode m).depth := by rw [fullNode_depth]; exact hsm
    exact (ite_eq_left this).trans (ite_eq_left this).symm
  have hM : m ≤ M D := by
    unfold M
    have : 1 ≤ L D ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  let i₀ : Fin (M D) := ⟨0, by omega⟩
  let A : Finset (Left D ⊕ Right D) := (Finset.Icc 1 m).image fun s => .inl ⟨(q i₀).up s⟩
  let B : Finset (Left D ⊕ Right D) := Finset.univ.image fun i => .inr ⟨q i⟩
  refine le_treewidth_of_complete_bipartite A B ?_ h1 ?_ ?_
  · intro a ha b hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_Icc] at hs
    change Edge D ⟨(q i₀).up s⟩ ⟨q i⟩
    rw [hup i₀ i s hs.1 hs.2]
    exact edge_up _ (by rw [hq, Finset.mem_Icc]; omega)
  · rw [Finset.card_image_of_injOn, Nat.card_Icc]
    · omega
    · intro s hs t ht h
      rw [Finset.mem_coe, Finset.mem_Icc] at hs ht
      have h := congrArg Left.node (Sum.inl_injective h)
      have h := congrArg P.depth h
      simp only at h
      rwa [P.depth_up _ hs.1 (by rw [hd]; omega), P.depth_up _ ht.1 (by rw [hd]; omega)] at h
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    · exact hM
    · intro i j h
      have h := congrArg Subtype.val (congrArg Right.node (Sum.inr_injective h))
      simp only [q, childP, Node.child.injEq, true_and] at h
      exact Fin.ext h

/-- For `D ≥ 19`, `3 D^4 ≤ 2^D`. -/
theorem k₀_le_L {D : ℕ} (hD : 19 ≤ D) : 3 * D ^ 4 ≤ 2 ^ D := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ D hD ih =>
    have h1 : (D + 1) ^ 4 ≤ 2 * D ^ 4 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hD
      ring_nf
      nlinarith [sq_nonneg d, Nat.zero_le (d ^ 3)]
    rw [pow_succ 2 D]
    omega

/-- **Proposition 4.2.** -/
theorem proposition_4_2 {D : ℕ} (hD : 19 ≤ D) : 3 * D ^ 4 - 1 ≤ treewidth (GD D) := by
  have h1 := treewidth_GD_ge (D := D) (by omega)
  have h2 := k₀_le_L hD
  rw [k₀_eq] at h1
  unfold L at h1
  omega

open Asymptotics Filter in
/-- **Proposition 4.2**, second part: `tw(G_D) = Θ(D^4)`. -/
theorem treewidth_GD_isTheta :
    (fun D => (treewidth (GD D) : ℝ)) =Θ[atTop] fun D : ℕ => (D : ℝ) ^ 4 := by
  constructor
  · refine IsBigO.of_bound 3 (.of_forall fun D => ?_)
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
    exact_mod_cast treewidth_GD_le D
  · refine IsBigO.of_bound 1 ((eventually_ge_atTop 19).mono fun D hD => ?_)
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity), one_mul]
    have h1 := proposition_4_2 hD
    have h2 : 0 < D ^ 4 := by positivity
    exact_mod_cast (by omega : D ^ 4 ≤ treewidth (GD D))

/-! ### The final display -/

open scoped ENNReal in
/-- `Q(k) ≥ 2^(Ω(k^(1/4)))`. -/
theorem Q_ge_two_pow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop,
    (2 : ℝ≥0∞) ^ (c * (k : ℝ) ^ (1 / 4 : ℝ)) ≤ (Q k : ℝ≥0∞) := by
  refine ⟨(1 / 3 : ℝ) ^ (1 / 4 : ℝ) / 2, by positivity, ?_⟩
  refine (Filter.eventually_ge_atTop 3888).mono fun k hk => ?_
  refine le_trans ?_ (inequality_1 (k := k) (by omega))
  have h1 : (1 / 3 : ℝ) ^ (1 / 4 : ℝ) / 2 * (k : ℝ) ^ (1 / 4 : ℝ) =
      ((k : ℝ) / 3) ^ (1 / 4 : ℝ) / 2 := by
    rw [div_mul_eq_mul_div, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 2; ring
  rw [h1]
  have h2 : (6 : ℝ) ≤ ((k : ℝ) / 3) ^ (1 / 4 : ℝ) := by
    have h3 : (6 : ℝ) ^ (4 : ℝ) ≤ (k : ℝ) / 3 := by
      rw [le_div_iff₀ (by norm_num)]
      have : (3888 : ℝ) ≤ k := by exact_mod_cast hk
      norm_num; linarith
    calc (6 : ℝ) = ((6 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
  have h4 := Nat.lt_floor_add_one (((k : ℝ) / 3) ^ (1 / 4 : ℝ))
  rw [← ENNReal.rpow_intCast]
  refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  linarith

end QueuePaper
