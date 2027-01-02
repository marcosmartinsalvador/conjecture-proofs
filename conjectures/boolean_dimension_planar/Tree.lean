import conjectures.boolean_dimension_planar.Words

/-!
The least words give a search tree in the sense of `STree0`.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {P : PMap V} {E : V → V → Prop} {root : V}

/-- least words `W` with their last positions `ent` -/
structure LW (P : PMap V) (E : V → V → Prop) (root : V) (W : V → List ℕ) (ent : V → ℕ) : Prop where
  pth : ∀ v, Pth P E root (W v) v (ent v)
  min : ∀ v w e, Pth P E root w v e → W v ≤ w

/-- the letter of the step `x → y` -/
def rkk (P : PMap V) (ent : V → ℕ) (x y : V) : ℕ := cw P.M (ent x) (P.pos x y)

variable {W : V → List ℕ} {ent : V → ℕ}

theorem LW.rt (L : LW P E root W ent) : W root = [] ∧ ent root = 0 := by
  have h := L.min root [] 0 Pth.nil
  have h1 : W root = [] := by
    by_contra q
    exact absurd (pfx_lt (List.nil_prefix (l := W root)) (Ne.symm q)) (not_lt.2 h)
  have h2 := L.pth root
  rw [h1] at h2
  exact ⟨h1, h2.nil_inv.2⟩

theorem LW.inj (D : Dig P E root) (L : LW P E root W ent) {a b : V} (h : W a = W b) : a = b := by
  have h1 := L.pth a
  rw [h] at h1
  exact (D.det (L.pth b) h1).1

theorem LW.pfx (D : Dig P E root) (L : LW P E root W ent) {b : V} {w m : List ℕ}
    (h : W b = w ++ m) : ∃ v, W v = w ∧ Reach E v b := by
  have h1 := L.pth b
  rw [h] at h1
  obtain ⟨v, e, h2, h3⟩ := h1.split
  refine ⟨v, ?_, h3⟩
  rcases le_cases (L.min v w e h2) with q | q
  · obtain ⟨t, ht⟩ := q
    rcases List.eq_nil_or_concat t with rfl | ⟨t, a, rfl⟩
    · simpa using ht
    · exfalso
      rw [List.concat_eq_append, ← List.append_assoc] at ht
      rw [← ht] at h2
      obtain ⟨v', e', h4, h5, -, -⟩ := h2.snoc_inv
      obtain ⟨v2, e2, h6, h7⟩ := h4.split
      obtain ⟨rfl, -⟩ := D.det (L.pth v) h6
      exact D.noback h5 h7
  · exfalso
    obtain ⟨m', e', h4⟩ := (L.pth v).ext h3
    have h5 := L.min b _ _ h4
    rw [h] at h5
    exact absurd (q.app m' m).lt (not_lt.2 h5)

/-- the next step of `W b` after `W a` -/
theorem LW.next (D : Dig P E root) (L : LW P E root W ent) {a b : V} (h : W a <+: W b)
    (hne : a ≠ b) : ∃ c m, E a c ∧ W c = W a ++ [rkk P ent a c] ∧
      W b = W a ++ rkk P ent a c :: m := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | nil => exact absurd (L.inj D (by simpa using ht)) hne
  | cons r m =>
    have h1 : W b = (W a ++ [r]) ++ m := by rw [← ht]; simp
    obtain ⟨c, h2, h3⟩ := L.pfx D h1
    have h4 := L.pth c
    rw [h2] at h4
    obtain ⟨v, e, h5, h6, h7, -⟩ := h4.snoc_inv
    obtain ⟨rfl, rfl⟩ := D.det (L.pth a) h5
    subst h7
    exact ⟨c, m, h6, h2, ht.symm⟩

theorem LW.first (L : LW P E root W ent) {x b y : V} {r : ℕ} {m : List ℕ}
    (h : W b = W x ++ r :: m) (hE : E x y) (hy : Reach E y b) : r ≤ rkk P ent x y := by
  obtain ⟨m', e', h1⟩ := ((L.pth x).snoc hE).ext hy
  have h2 := L.min b _ _ h1
  rw [h] at h2
  refine letter_le (w := W x) (s := m) (t := m') ?_
  simpa [rkk] using h2

theorem LW.last (D : Dig P E root) (L : LW P E root W ent) {y : V} (hy : y ≠ root) :
    ∃ p, E p y ∧ W y = W p ++ [rkk P ent p y] ∧ ent y = P.pos y p := by
  rcases List.eq_nil_or_concat (W y) with h | ⟨t, a, h⟩
  · exact absurd (L.inj D (h.trans L.rt.1.symm)) hy
  · rw [List.concat_eq_append] at h
    have h1 := L.pth y
    rw [h] at h1
    obtain ⟨p, e, h2, h3, h4, h5⟩ := h1.snoc_inv
    obtain ⟨q, h6, h7⟩ := L.pfx D h
    have h8 := L.pth q
    rw [h6] at h8
    obtain ⟨rfl, rfl⟩ := D.det h8 h2
    exact ⟨p, h3, by rw [h, h6, h4]; rfl, h5⟩

theorem LW.dfs (L : LW P E root W ent) {a b : V} (h : Reach E a b) :
    W a <+: W b ∨ W b ≤ W a := by
  obtain ⟨m, e, h1⟩ := (L.pth a).ext h
  have h2 := L.min b _ _ h1
  rcases tri (W a) (W b) with q | q | q | q
  · exact Or.inl q
  · exact Or.inr (pfx_le q)
  · have := (q.app m []).lt
    rw [List.append_nil] at this
    exact absurd this (not_lt.2 h2)
  · exact Or.inr q.lt.le

/-- **The search tree.** -/
theorem Dig.tree (D : Dig P E root) : ∃ (T : SData V) (ent : V → ℕ),
    STree0 E (rkk P ent) root T ∧ ent root = 0 ∧ ∀ y, y ≠ root → ent y = P.pos y (T.par y) := by
  choose W ent hp hm using D.exists_min
  have L : LW P E root W ent := ⟨hp, hm⟩
  obtain ⟨k, hk⟩ := num_key W
  have hle : ∀ a b, k a ≤ k b ↔ W a ≤ W b := fun a b => by
    rw [← not_lt, ← not_lt, hk]
  let lst : V → ℕ := fun v => (Finset.univ.filter fun b => W v <+: W b).sup k
  have l1 : ∀ v b, W v <+: W b → k b ≤ lst v := fun v b h =>
    Finset.le_sup (f := k) (by simpa using h)
  have l2 : ∀ v, ∃ c, W v <+: W c ∧ lst v = k c := by
    intro v
    obtain ⟨c, h1, h2⟩ := Finset.exists_mem_eq_sup (Finset.univ.filter fun b => W v <+: W b)
      ⟨v, by simp⟩ k
    exact ⟨c, by simpa using h1, h2⟩
  have anc : ∀ a b, W a ≤ W b → k b ≤ lst a → W a <+: W b := by
    intro a b h1 h2
    obtain ⟨c, h3, h4⟩ := l2 a
    rw [h4, hle] at h2
    rcases le_cases h1 with q | q
    · exact q
    · obtain ⟨t, ht⟩ := h3
      have := (q.app t []).lt
      rw [List.append_nil, ht] at this
      exact absurd this (not_lt.2 h2)
  have nx : ∀ a b, ∃ c, W a <+: W b → a ≠ b → ∃ m, E a c ∧ W c = W a ++ [rkk P ent a c] ∧
      W b = W a ++ rkk P ent a c :: m := by
    intro a b
    by_cases h : W a <+: W b ∧ a ≠ b
    · obtain ⟨c, hc⟩ := L.next D h.1 h.2
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨a, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ch hch using nx
  have pr : ∀ y, ∃ p, y ≠ root → E p y ∧ W y = W p ++ [rkk P ent p y] ∧ ent y = P.pos y p := by
    intro y
    by_cases h : y = root
    · exact ⟨y, fun q => absurd h q⟩
    · obtain ⟨p, hp⟩ := L.last D h
      exact ⟨p, fun _ => hp⟩
  choose par hpar using pr
  have hlt : ∀ a b, k a < k b → k b ≤ lst a → W a <+: W b ∧ a ≠ b := by
    intro a b h1 h2
    exact ⟨anc a b ((hle a b).1 h1.le) h2, by rintro rfl; omega⟩
  refine ⟨⟨k, lst, par, ch⟩, ent, ?_, L.rt.2, fun y hy => (hpar y hy).2.2⟩
  refine
    { inj := ?_, le := ?_, lam := ?_, top := ?_, dfs := ?_, reach := ?_, child := ?_, first := ?_,
      mono := ?_, par := ?_, chpar := ?_, rkinj := ?_ }
  · intro a b h
    exact L.inj D (le_antisymm ((hle a b).1 (le_of_eq h)) ((hle b a).1 (le_of_eq h.symm)))
  · intro v; exact l1 v v (List.prefix_refl _)
  · intro a b h1 h2
    obtain ⟨c, h3, h4⟩ := l2 b
    show lst b ≤ lst a
    rw [h4]
    exact l1 a c ((anc a b ((hle a b).1 h1) h2).trans h3)
  · intro v
    have h0 : ∀ c, W root <+: W c := fun c => by rw [L.rt.1]; exact List.nil_prefix
    refine ⟨(hle _ _).2 (pfx_le (h0 v)), ?_⟩
    obtain ⟨c, -, h4⟩ := l2 v
    show lst v ≤ lst root
    rw [h4]; exact l1 _ _ (h0 c)
  · intro a b h
    show k b ≤ lst a
    rcases L.dfs h with q | q
    · exact l1 _ _ q
    · exact ((hle _ _).2 q).trans (l1 a a (List.prefix_refl _))
  · intro a b h1 h2
    obtain ⟨t, ht⟩ := anc a b ((hle a b).1 h1) h2
    obtain ⟨v, h3, h4⟩ := L.pfx D ht.symm
    rw [L.inj D h3] at h4; exact h4
  · intro x b h1 h2
    obtain ⟨q1, q2⟩ := hlt x b h1 h2
    obtain ⟨m, h3, h4, h5⟩ := hch x b q1 q2
    have h6 : W (ch x b) <+: W b := ⟨m, by rw [h4, h5]; simp⟩
    refine ⟨h3, (hk _ _).2 ?_, (hle _ _).2 (pfx_le h6), l1 _ _ h6⟩
    exact pfx_lt ⟨[rkk P ent x (ch x b)], h4.symm⟩ (by rw [h4]; simp)
  · intro x b y h1 h2 h3 h4
    obtain ⟨q1, q2⟩ := hlt x b h1 h2
    obtain ⟨m, -, -, h5⟩ := hch x b q1 q2
    exact L.first h5 h3 h4
  · intro h v b h1 h2 h3
    change k h < k v at h1
    change k v ≤ k b at h2
    obtain ⟨q1, q2⟩ := hlt h v h1 (le_trans h2 h3)
    obtain ⟨q3, q4⟩ := hlt h b (lt_of_lt_of_le h1 h2) h3
    obtain ⟨m, -, -, h5⟩ := hch h v q1 q2
    obtain ⟨m', -, -, h6⟩ := hch h b q3 q4
    have h7 := (hle _ _).1 h2
    rw [h5, h6] at h7
    exact letter_le h7
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := hpar y hy
    have h6 : W (par y) <+: W y := ⟨_, h2.symm⟩
    exact ⟨h1, (hk _ _).2 (pfx_lt h6 (by rw [h2]; simp)), l1 _ _ h6⟩
  · intro y b hy h1 h2
    obtain ⟨h3, h4, h5⟩ := hpar y hy
    have h6 := anc y b ((hle _ _).1 h1) h2
    have h7 : W (par y) <+: W y := ⟨_, h4.symm⟩
    have h8 : par y ≠ b := by
      rintro e
      rw [← e] at h6
      have := h6.length_le
      rw [h4] at this; simp at this
    obtain ⟨m, h9, h10, h11⟩ := hch (par y) b (h7.trans h6) h8
    apply L.inj D
    show W (ch (par y) b) = W y
    obtain ⟨t, ht⟩ := h6
    rw [h4, h11] at ht
    rw [h10, h4]
    simp at ht
    rw [ht.1]
  · intro x y z h1 h2 h
    have a1 := P.pos_lt _ _ (D.adj _ _ h1)
    have a2 := P.pos_lt _ _ (D.adj _ _ h2)
    exact P.pos_inj _ _ _ (D.adj _ _ h1) (D.adj _ _ h2)
      (cw_inj ((D.entry (L.pth x)).2 _ h1) a1.2 a2.2 h)

end BDP
