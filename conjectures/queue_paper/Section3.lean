import conjectures.queue_paper.Section2
import conjectures.queue_paper.Construction

/-! Section 3, first part: intervals, good nodes, predecessors and histories
(Lemmas 3.1 to 3.6).

A step `s` on a path of `T` ending at `p` is the depth `s`, the node chosen at that step is
`p.up s`, and the left vertex `z_s` is `⟨p.up s⟩`. -/

set_option linter.unusedSectionVars false

namespace QueuePaper

variable {D : ℕ} [LinearOrder (Left D)] [LinearOrder (Right D)] {κ : Type}
  (φ : Left D → Right D → κ)

/-! ### Intervals -/

/-- The colour `c` occurs at the left vertex `z_p`. -/
def Occurs (p : P D) (c : κ) : Prop := ∃ y, Edge D ⟨p⟩ y ∧ φ ⟨p⟩ y = c

/-- The interval `I(p, c)`: the right vertices between two right vertices that are joined to
`z_p` by edges of colour `c`. -/
def interval (p : P D) (c : κ) : Set (Right D) :=
  {y | (∃ y₁, Edge D ⟨p⟩ y₁ ∧ φ ⟨p⟩ y₁ = c ∧ y₁ ≤ y) ∧ ∃ y₂, Edge D ⟨p⟩ y₂ ∧ φ ⟨p⟩ y₂ = c ∧ y ≤ y₂}

theorem mem_interval {p : P D} {y : Right D} (h : Edge D ⟨p⟩ y) : y ∈ interval φ p (φ ⟨p⟩ y) :=
  ⟨⟨y, h, rfl, le_rfl⟩, y, h, rfl, le_rfl⟩

/-- `p` and `p'` are children of one node. -/
def Siblings (p p' : P D) : Prop :=
  ∃ r K K' i i', p.1 = Node.child r K i ∧ p'.1 = Node.child r K' i'

theorem Siblings.depth_eq {p p' : P D} (h : Siblings p p') : p.depth = p'.depth := by
  obtain ⟨r, K, K', i, i', h1, h2⟩ := h
  unfold P.depth
  rw [h1, h2]
  rfl

variable {φ}

/-- **Lemma 3.1.** -/
theorem lemma_3_1 (mono : IsMonotone (Edge D) φ) {p p' : P D} (sib : Siblings p p')
    (lt : (⟨p⟩ : Left D) < ⟨p'⟩) {c : κ} {y y' : Right D} (hy : y ∈ interval φ p c)
    (hy' : y' ∈ interval φ p' c) : y < y' := by
  obtain ⟨_, ⟨q⟩, e₂, c₂, le₂⟩ := hy
  obtain ⟨⟨⟨q'⟩, e₁, c₁, le₁⟩, _⟩ := hy'
  have le := lemma_2_2a mono lt e₂ c₂ e₁ c₁
  have ne : (⟨q⟩ : Right D) ≠ ⟨q'⟩ := by
    intro h
    obtain rfl : q = q' := congrArg Right.node h
    have h1 := (edge_iff.mp e₂).2
    have h2 := (edge_iff.mp e₁).2
    rw [sib.depth_eq] at h1
    exact lt_irrefl _ (h1.symm.trans h2 ▸ lt)
  exact le₂.trans_lt ((lt_of_le_of_ne le ne).trans_le le₁)

/-! ### Good nodes -/

variable (φ)

/-- The node `p` records the triple `(c, z_s, d)`: the colour `c` occurs at `z_p`, and `z_s` is
a member of the kept set of `p` that is joined to a right vertex of `I(p, c)` by an edge of
colour `d`. -/
def Records (p : P D) (c : κ) (s : ℕ) (d : κ) : Prop :=
  Occurs φ p c ∧ s ∈ p.kept ∧ ∃ y ∈ interval φ p c, Edge D ⟨p.up s⟩ y ∧ φ ⟨p.up s⟩ y = d

/-- `p` and `p'` are children of one node with the same kept set. -/
def SameKept (p p' : P D) : Prop :=
  ∃ r K i i', p.1 = Node.child r K i ∧ p'.1 = Node.child r K i'

/-- The node `p` is good: for every triple that it records, it is neither the first nor the
last to record it among the children of its parent with the same kept set. -/
def Good (p : P D) : Prop :=
  ∀ c s d, Records φ p c s d →
    (∃ p', SameKept p' p ∧ (⟨p'⟩ : Left D) < ⟨p⟩ ∧ Records φ p' c s d) ∧
    ∃ p', SameKept p p' ∧ (⟨p⟩ : Left D) < ⟨p'⟩ ∧ Records φ p' c s d

theorem SameKept.siblings {p p' : P D} (h : SameKept p p') : Siblings p p' := by
  obtain ⟨r, K, i, i', h1, h2⟩ := h
  exact ⟨r, K, K, i, i', h1, h2⟩

theorem SameKept.up_eq {p p' : P D} (h : SameKept p p') {s : ℕ} (hs : s ∈ p.kept) :
    p.up s = p'.up s := by
  have hb := p.kept_bounds hs
  obtain ⟨r, K, i, i', h1, h2⟩ := h
  have hd : s ≤ r.depth := by
    have := hb.2
    unfold P.depth at this
    rw [h1] at this
    exact Nat.le_of_lt_succ this
  refine Subtype.ext ?_
  rw [P.up_val _ hb.1, P.up_val _ hb.1, h1, h2, Node.anc, Node.anc, ite_eq_left hd,
    ite_eq_left hd]

/-- The child `(p, K, i)` as an element of `P`. -/
def childP {p : Node} (hp : p.InTree D) (hd : p.depth < L D) {K : Finset ℕ} (hK : K ⊆ p.act)
    (hc : K.card + 1 ≤ k₀ D) (i : Fin (M D)) : P D :=
  ⟨.child p K i, ⟨hp, hd, hK, hc, i.2⟩, fun h => by cases h⟩

/-- **Lemma 3.2.** Fewer than `L` colours leave some good child with a given kept set. -/
theorem lemma_3_2 [Fintype κ] (hC : Fintype.card κ < L D) {p : Node} (hp : p.InTree D)
    (hd : p.depth < L D) {K : Finset ℕ} (hK : K ⊆ p.act) (hc : K.card + 1 ≤ k₀ D) :
    ∃ i, Good φ (childP hp hd hK hc i) := by
  classical
  by_contra! bad
  let q := childP hp hd hK hc
  have same : ∀ i j, SameKept (q i) (q j) := fun i j => ⟨p, K, i, j, rfl, rfl⟩
  have qinj : Function.Injective q := by
    intro i j h
    have := congrArg Subtype.val h
    simp only [q, childP, Node.child.injEq, true_and] at this
    exact Fin.ext this
  -- each bad child is the first or the last to record some triple
  have key : ∀ i, ∃ x : (κ × K × κ) × Bool, Records φ (q i) x.1.1 x.1.2.1 x.1.2.2 ∧
      ∀ j, Records φ (q j) x.1.1 x.1.2.1 x.1.2.2 →
        if x.2 then (⟨q i⟩ : Left D) ≤ ⟨q j⟩ else (⟨q j⟩ : Left D) ≤ ⟨q i⟩ := by
    intro i
    have := bad i
    unfold Good at this
    push Not at this
    obtain ⟨c, s, d, h1, h2⟩ := this
    by_cases first : ∃ p', SameKept p' (q i) ∧ (⟨p'⟩ : Left D) < ⟨q i⟩ ∧ Records φ p' c s d
    · refine ⟨((c, ⟨s, h1.2.1⟩, d), false), h1, fun j hj => ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      exact not_lt.mp fun lt => h2 first (q j) (same i j) lt hj
    · refine ⟨((c, ⟨s, h1.2.1⟩, d), true), h1, fun j hj => ?_⟩
      simp only [ite_true]
      exact not_lt.mp fun lt => first ⟨q j, same j i, lt, hj⟩
  choose x hx1 hx2 using key
  have xinj : Function.Injective x := by
    intro i j h
    have a := hx2 i j (h ▸ hx1 j)
    have b := hx2 j i (h ▸ hx1 i)
    rw [h] at a
    apply qinj
    cases hb : (x j).2 <;> simp only [hb, Bool.false_eq_true, ite_true, ite_false] at a b
    · exact congrArg Left.node (le_antisymm b a)
    · exact congrArg Left.node (le_antisymm a b)
  have := Fintype.card_le_of_injective x xinj
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at this
  have h1 : Fintype.card κ * (K.card * Fintype.card κ) * 2 ≤ 2 * k₀ D * Fintype.card κ ^ 2 := by
    nlinarith [Nat.mul_le_mul_right (Fintype.card κ ^ 2) (show K.card ≤ k₀ D by omega)]
  have h2 : 2 * k₀ D * Fintype.card κ ^ 2 < M D := by
    unfold M
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hC (by decide)) (by omega)
  omega

variable {φ}

/-- The step shared by both parts of Lemma 3.3. -/
theorem good_between (mono : IsMonotone (Edge D) φ) {p : P D} (good : Good φ p) {c : κ} {s : ℕ}
    {d : κ} (rec : Records φ p c s d) :
    ∃ y₁ y₂, Edge D ⟨p.up s⟩ y₁ ∧ φ ⟨p.up s⟩ y₁ = d ∧ Edge D ⟨p.up s⟩ y₂ ∧ φ ⟨p.up s⟩ y₂ = d ∧
      ∀ y ∈ interval φ p c, y₁ < y ∧ y < y₂ := by
  obtain ⟨⟨p₁, s₁, lt₁, _, k₁, y₁, i₁, e₁, c₁⟩, p₂, s₂, lt₂, _, _, y₂, i₂, e₂, c₂⟩ := good c s d rec
  rw [s₁.up_eq k₁] at e₁ c₁
  rw [← s₂.up_eq rec.2.1] at e₂ c₂
  exact ⟨y₁, y₂, e₁, c₁, e₂, c₂, fun y hy =>
    ⟨lemma_3_1 mono s₁.siblings lt₁ i₁ hy, lemma_3_1 mono s₂.siblings lt₂ hy i₂⟩⟩

/-- **Lemma 3.3(a).** -/
theorem lemma_3_3a (mono : IsMonotone (Edge D) φ) {p : P D} (good : Good φ p) {c : κ} {s : ℕ}
    {d : κ} (rec : Records φ p c s d) {x : Left D} {y : Right D} (hy : y ∈ interval φ p c)
    (h : Edge D x y) (hc : φ x y = d) : x = ⟨p.up s⟩ := by
  obtain ⟨y₁, y₂, e₁, c₁, e₂, c₂, H⟩ := good_between mono good rec
  exact lemma_2_2b mono e₁ c₁ e₂ c₂ h hc (H y hy).1 (H y hy).2

/-- **Lemma 3.3(b).** -/
theorem lemma_3_3b (mono : IsMonotone (Edge D) φ) {p : P D} (good : Good φ p) {c : κ} {s : ℕ}
    {d : κ} (rec : Records φ p c s d) : interval φ p c ⊆ interval φ (p.up s) d := by
  obtain ⟨y₁, y₂, e₁, c₁, e₂, c₂, H⟩ := good_between mono good rec
  exact fun y hy => ⟨⟨y₁, e₁, c₁, (H y hy).1.le⟩, y₂, e₂, c₂, (H y hy).2.le⟩

/-! ### Predecessors and histories -/

variable [Fintype κ] [LinearOrder κ] (φ)

open Classical in
/-- The colours of the edges between `z_s` and `I(p, c)`. -/
noncomputable def colours (p : P D) (c : κ) (s : ℕ) : Finset κ :=
  Finset.univ.filter fun d => ∃ y ∈ interval φ p c, Edge D ⟨p.up s⟩ y ∧ φ ⟨p.up s⟩ y = d

theorem mem_colours {p : P D} {c : κ} {s : ℕ} {d : κ} : d ∈ colours φ p c s ↔
    ∃ y ∈ interval φ p c, Edge D ⟨p.up s⟩ y ∧ φ ⟨p.up s⟩ y = d := by
  classical
  simp [colours]

open Classical in
/-- The members `z_s` of the kept set of `p` that have a neighbour in `I(p, c)`. -/
noncomputable def candidates (p : P D) (c : κ) : Finset ℕ :=
  p.kept.filter fun s => (colours φ p c s).Nonempty

open Classical in
/-- The predecessor of `(p, c)`: the last member `z_s` of the kept set of `p` that has a
neighbour in `I(p, c)`, and the smallest colour of an edge between them; there is none if no
member has such a neighbour. -/
noncomputable def pred (p : P D) (c : κ) : Option (P D × κ) :=
  if h : (candidates φ p c).Nonempty then
    some (p.up ((candidates φ p c).max' h),
      (colours φ p c ((candidates φ p c).max' h)).min'
        (Finset.mem_filter.mp ((candidates φ p c).max'_mem h)).2)
  else none

variable {φ}

omit [LinearOrder (Left D)] in
theorem pred_some {p u : P D} {c d : κ} (h : pred φ p c = some (u, d)) :
    ∃ s ∈ p.kept, u = p.up s ∧ u.depth = s ∧ d ∈ colours φ p c s ∧
      ∀ s' ∈ candidates φ p c, s' ≤ s := by
  unfold pred at h
  split at h
  · rename_i ne
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some_injective _ h)
    have mem := (candidates φ p c).max'_mem ne
    have hk := (Finset.mem_filter.mp mem).1
    have hb := p.kept_bounds hk
    exact ⟨_, hk, rfl, p.depth_up hb.1 hb.2.le, Finset.min'_mem _ _,
      fun s' hs' => Finset.le_max' _ _ hs'⟩
  · cases h

omit [LinearOrder (Left D)] in
theorem pred_depth {p u : P D} {c d : κ} (h : pred φ p c = some (u, d)) : u.depth < p.depth := by
  obtain ⟨s, hs, _, h2, _⟩ := pred_some h
  rw [h2]; exact (p.kept_bounds hs).2

theorem pred_records {p u : P D} {c d : κ} (occ : Occurs φ p c) (h : pred φ p c = some (u, d)) :
    Records φ p c u.depth d ∧ u = p.up u.depth := by
  obtain ⟨s, hs, h1, h2, h3, _⟩ := pred_some h
  subst h2
  exact ⟨⟨occ, hs, (mem_colours φ).mp h3⟩, h1⟩

theorem pred_occurs {p u : P D} {c d : κ} (occ : Occurs φ p c) (h : pred φ p c = some (u, d)) :
    Occurs φ u d := by
  obtain ⟨⟨_, _, y, _, h1, h2⟩, h3⟩ := pred_records occ h
  rw [← h3] at h1 h2
  exact ⟨y, h1, h2⟩

variable (φ)

/-- The pairs `(t₁, c₁), (t₂, c₂), ...`, each followed by its predecessor. -/
noncomputable def chain (p : P D) (c : κ) : List (P D × κ) :=
  (p, c) :: match _h : pred φ p c with
    | none => []
    | some (u, d) => chain u d
termination_by p.depth
decreasing_by exact pred_depth _h

/-- The history of the pair `(p, c)`. -/
noncomputable def history (p : P D) (c : κ) : Finset ℕ :=
  ((chain φ p c).map fun a => a.1.depth).toFinset

variable {φ}

theorem chain_none {p : P D} {c : κ} (h : pred φ p c = none) : chain φ p c = [(p, c)] := by
  rw [chain]; split
  · rfl
  · rename_i h'; rw [h] at h'; cases h'

theorem chain_some {p u : P D} {c d : κ} (h : pred φ p c = some (u, d)) :
    chain φ p c = (p, c) :: chain φ u d := by
  rw [chain]; split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i h'; rw [h] at h'; cases h'; rfl

/-- Induction along predecessors. -/
theorem pred_induction {motive : P D → κ → Prop}
    (none : ∀ p c, pred φ p c = none → motive p c)
    (some : ∀ p c u d, pred φ p c = some (u, d) → motive u d → motive p c) (p : P D) (c : κ) :
    motive p c := by
  have : ∀ n, ∀ p c, p.depth = n → motive p c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p c hn
      cases h : pred φ p c with
      | none => exact none p c h
      | some x => exact some p c x.1 x.2 h (ih _ (hn ▸ pred_depth h) _ _ rfl)
  exact this _ p c rfl

theorem history_none {p : P D} {c : κ} (h : pred φ p c = none) :
    history φ p c = {p.depth} := by simp [history, chain_none h]

theorem history_some {p u : P D} {c d : κ} (h : pred φ p c = some (u, d)) :
    history φ p c = insert p.depth (history φ u d) := by simp [history, chain_some h]

theorem self_mem_history (p : P D) (c : κ) : p.depth ∈ history φ p c := by
  unfold history; rw [chain]; simp

theorem history_le (p : P D) (c : κ) : ∀ s ∈ history φ p c, s ≤ p.depth := by
  induction p, c using pred_induction (φ := φ) with
  | none p c h => rw [history_none h]; simp
  | some p c u d h ih =>
    rw [history_some h]
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact le_rfl
    · exact (ih s hs).trans (pred_depth h).le

variable (φ)

/-- All nodes on the path from the root to `p`, except the root, are good. -/
def AllGood (p : P D) : Prop := ∀ s, 1 ≤ s → s ≤ p.depth → Good φ (p.up s)

variable {φ}

theorem AllGood.self {p : P D} (h : AllGood φ p) : Good φ p := by
  have := h p.depth p.depth_pos le_rfl
  rwa [p.up_self] at this

theorem AllGood.up {p : P D} (h : AllGood φ p) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ p.depth) :
    AllGood φ (p.up t) := by
  intro s hs hst
  rw [p.depth_up h1 h2] at hst
  rw [p.up_up hs hst]
  exact h s hs (hst.trans h2)

theorem AllGood.pred {p u : P D} {c d : κ} (h : AllGood φ p) (occ : Occurs φ p c)
    (hp : pred φ p c = some (u, d)) : AllGood φ u := by
  rw [(pred_records occ hp).2]
  exact h.up u.depth_pos (pred_depth hp).le

/-- **Inequality (2)**: the intervals of the pairs of a history increase. -/
theorem chain_intervals (mono : IsMonotone (Edge D) φ) (p : P D) (c : κ) (good : AllGood φ p)
    (occ : Occurs φ p c) :
    (chain φ p c).Pairwise fun a b => interval φ a.1 a.2 ⊆ interval φ b.1 b.2 := by
  induction p, c using pred_induction (φ := φ) with
  | none p c h => rw [chain_none h]; simp
  | some p c u d h ih =>
    have ih := ih (good.pred occ h) (pred_occurs occ h)
    have sub : interval φ p c ⊆ interval φ u d := by
      have r := pred_records occ h
      have := lemma_3_3b mono good.self r.1
      rwa [← r.2] at this
    rw [chain_some h, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih⟩
    rw [chain] at hb ih
    rcases List.mem_cons.mp hb with rfl | hb
    · exact sub
    · exact sub.trans ((List.pairwise_cons.mp ih).1 b hb)

/-- If `b` is a later pair of the history of `(p, c)`, then every edge of the colour of `b` whose
right vertex lies in `I(p, c)` has the left vertex of `b`. -/
theorem chain_only (mono : IsMonotone (Edge D) φ) (p : P D) (c : κ) (good : AllGood φ p)
    (occ : Occurs φ p c) : ∀ b ∈ (chain φ p c).tail, b.1.depth < p.depth ∧
      ∀ x, ∀ y ∈ interval φ p c, Edge D x y → φ x y = b.2 → x = ⟨b.1⟩ := by
  induction p, c using pred_induction (φ := φ) with
  | none p c h => rw [chain_none h]; simp
  | some p c u d h ih =>
    have ih := ih (good.pred occ h) (pred_occurs occ h)
    have r := pred_records occ h
    have sub := lemma_3_3b mono good.self r.1
    rw [← r.2] at sub
    rw [chain_some h, List.tail_cons]
    intro b hb
    rw [chain] at hb ih
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨pred_depth h, fun x y hy he hc => ?_⟩
      rw [lemma_3_3a mono good.self r.1 hy he hc, ← r.2]
    · have := ih b hb
      exact ⟨this.1.trans (pred_depth h), fun x y hy => this.2 x y (sub hy)⟩

/-- The colours of the pairs of a history are pairwise distinct. -/
theorem chain_colours (mono : IsMonotone (Edge D) φ) (p : P D) (c : κ) (good : AllGood φ p)
    (occ : Occurs φ p c) : ((chain φ p c).map Prod.snd).Nodup := by
  induction p, c using pred_induction (φ := φ) with
  | none p c h => rw [chain_none h]; simp
  | some p c u d h ih =>
    have only := chain_only mono p c good occ
    rw [chain_some h, List.tail_cons] at only
    rw [chain_some h, List.map_cons, List.nodup_cons]
    refine ⟨fun hc => ?_, ih (good.pred occ h) (pred_occurs occ h)⟩
    obtain ⟨b, hb, hbc⟩ := List.mem_map.mp hc
    obtain ⟨y, he, hy⟩ := occ
    have hy' : y ∈ interval φ p c := hy ▸ mem_interval φ he
    have e := (only b hb).2 _ y hy' he (hy.trans hbc.symm)
    have e : p = b.1 := congrArg Left.node e
    exact lt_irrefl _ (e ▸ (only b hb).1)

/-- **Lemma 3.4.** -/
theorem lemma_3_4 (mono : IsMonotone (Edge D) φ) (p : P D) (c : κ) (good : AllGood φ p)
    (occ : Occurs φ p c) : (history φ p c).card ≤ Fintype.card κ := by
  have h := (chain_colours mono p c good occ).length_le_card
  rw [List.length_map] at h
  exact ((List.toFinset_card_le _).trans (by rw [List.length_map])).trans h

variable (φ)

open Classical in
/-- The family `H_t`, for the path that ends at `p` after `t = depth p` steps: the empty set and
the histories of all pairs `(s, c)` with `s ≤ t`. It depends on this path only. -/
noncomputable def historyFamily (p : P D) : Finset (Finset ℕ) :=
  insert ∅ (((Finset.Icc 1 p.depth ×ˢ (Finset.univ : Finset κ)).filter
    fun x => Occurs φ (p.up x.1) x.2).image fun x => history φ (p.up x.1) x.2)

variable {φ}

theorem mem_historyFamily {p : P D} {H : Finset ℕ} : H ∈ historyFamily φ p ↔
    H = ∅ ∨ ∃ s c, 1 ≤ s ∧ s ≤ p.depth ∧ Occurs φ (p.up s) c ∧ history φ (p.up s) c = H := by
  simp only [historyFamily, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro (h | ⟨s, c, ⟨⟨h1, h2⟩, h3⟩, h4⟩)
    · exact .inl h
    · exact .inr ⟨s, c, h1, h2, h3, h4⟩
  · rintro (h | ⟨s, c, h1, h2, h3, h4⟩)
    · exact .inl h
    · exact .inr ⟨s, c, ⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem card_historyFamily (p : P D) :
    (historyFamily φ p).card ≤ 1 + p.depth * Fintype.card κ := by
  classical
  refine (Finset.card_insert_le _ _).trans ?_
  rw [add_comm]
  refine Nat.add_le_add_left (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)) 1
  rw [Finset.card_product, Nat.card_Icc, Finset.card_univ]
  simp

/-- **Lemma 3.5.** If `H` is a history, then `H ∩ {1, ..., t}` belongs to `H_t`. -/
theorem lemma_3_5 {p : P D} {H : Finset ℕ} (hH : H ∈ historyFamily φ p) {t : ℕ} (h1 : 1 ≤ t)
    (h2 : t ≤ p.depth) : H.filter (· ≤ t) ∈ historyFamily φ (p.up t) := by
  rw [mem_historyFamily] at hH
  rcases hH with rfl | ⟨s, c, hs1, hs2, occ, rfl⟩
  · rw [Finset.filter_empty]; exact mem_historyFamily.mpr (.inl rfl)
  have key : ∀ (q : P D) (c : κ), Occurs φ q c → q.depth ≤ p.depth → q = p.up q.depth →
      (history φ q c).filter (· ≤ t) ∈ historyFamily φ (p.up t) := by
    intro q c
    induction q, c using pred_induction (φ := φ) with
    | none q c h =>
      intro occ hq e
      by_cases ht : q.depth ≤ t
      · refine mem_historyFamily.mpr (.inr ⟨q.depth, c, q.depth_pos, ?_, ?_, ?_⟩)
        · rwa [p.depth_up h1 h2]
        · rwa [p.up_up q.depth_pos ht, ← e]
        · rw [p.up_up q.depth_pos ht, ← e, history_none h, Finset.filter_singleton,
            ite_eq_left ht]
      · rw [history_none h, Finset.filter_singleton, ite_eq_right ht]
        exact mem_historyFamily.mpr (.inl rfl)
    | some q c u d h ih =>
      intro occ hq e
      by_cases ht : q.depth ≤ t
      · refine mem_historyFamily.mpr (.inr ⟨q.depth, c, q.depth_pos, ?_, ?_, ?_⟩)
        · rwa [p.depth_up h1 h2]
        · rwa [p.up_up q.depth_pos ht, ← e]
        · rw [p.up_up q.depth_pos ht, ← e, Finset.filter_true_of_mem]
          exact fun s hs => (history_le q c s hs).trans ht
      · rw [history_some h, Finset.filter_insert, ite_eq_right ht]
        have hu := pred_depth h
        refine ih (pred_occurs occ h) (hu.le.trans hq) ?_
        have := (pred_records occ h).2
        rw [e, P.up_up _ u.depth_pos hu.le] at this
        exact this
  refine key (p.up s) c occ ?_ ?_
  · rw [p.depth_up hs1 hs2]; exact hs2
  · rw [p.depth_up hs1 hs2]

/-- **Lemma 3.6.** Some history of a pair of the last step contains every step `s` with `z_s` in
the active set of the last node. -/
theorem lemma_3_6 (mono : IsMonotone (Edge D) φ) (p : P D) (good : AllGood φ p) :
    ∃ c, Occurs φ p c ∧ p.act ⊆ history φ p c := by
  classical
  -- `y` is the right vertex of the last node
  let y : Right D := ⟨p⟩
  have key : ∀ (q : P D) (c : κ), AllGood φ q → Occurs φ q c → q.depth ≤ p.depth →
      q = p.up q.depth → y ∈ interval φ q c → ∀ s ∈ p.act, s ≤ q.depth → s ∈ history φ q c := by
    intro q c
    have cand : ∀ c, q.depth ≤ p.depth → q = p.up q.depth → y ∈ interval φ q c →
        ∀ s ∈ p.act, s < q.depth → s ∈ candidates φ q c := by
      intro c hq e hy s hs lt
      have hk : s ∈ q.kept := by rw [e]; exact p.kept_up hs lt hq
      have hb := p.act_bounds hs
      refine Finset.mem_filter.mpr ⟨hk, φ ⟨q.up s⟩ y, (mem_colours φ).mpr
        ⟨y, hy, ?_, rfl⟩⟩
      rw [e, P.up_up _ hb.1 lt.le]
      exact edge_up p hs
    induction q, c using pred_induction (φ := φ) with
    | none q c h =>
      intro _ _ hq e hy s hs le
      rcases le.eq_or_lt with rfl | lt
      · exact self_mem_history q c
      · exfalso
        have := cand c hq e hy s hs lt
        unfold pred at h
        rw [dite_eq_left ⟨s, this⟩] at h
        cases h
    | some q c u d h ih =>
      intro gq occ hq e hy s hs le
      rcases le.eq_or_lt with rfl | lt
      · exact self_mem_history q c
      · have r := pred_records occ h
        obtain ⟨s', _, _, h2, _, hmax⟩ := pred_some h
        rw [history_some h]
        have hu := pred_depth h
        have hy' : y ∈ interval φ u d := by
          have := lemma_3_3b mono gq.self r.1 hy
          rwa [← r.2] at this
        have eu : u = p.up u.depth := by
          have := r.2
          rw [e, P.up_up _ u.depth_pos hu.le] at this
          exact this
        have cand' : ∀ c, u.depth ≤ p.depth → u = p.up u.depth → y ∈ interval φ u c →
            ∀ s ∈ p.act, s < u.depth → s ∈ candidates φ u c := by
          intro c hq e hy s hs lt
          have hk : s ∈ u.kept := by rw [e]; exact p.kept_up hs lt hq
          have hb := p.act_bounds hs
          refine Finset.mem_filter.mpr ⟨hk, φ ⟨u.up s⟩ y, (mem_colours φ).mpr
            ⟨y, hy, ?_, rfl⟩⟩
          rw [e, P.up_up _ hb.1 lt.le]
          exact edge_up p hs
        exact Finset.mem_insert_of_mem (ih cand' (gq.pred occ h) (pred_occurs occ h)
          (hu.le.trans hq) eu hy' s hs (by rw [h2]; exact hmax s (cand c hq e hy s hs lt)))
  have he := edge_self p
  exact ⟨φ ⟨p⟩ y, ⟨y, he, rfl⟩, fun s hs => key p _ good ⟨y, he, rfl⟩ le_rfl p.up_self.symm
    (mem_interval φ he) s hs (p.act_bounds hs).2⟩

end QueuePaper
