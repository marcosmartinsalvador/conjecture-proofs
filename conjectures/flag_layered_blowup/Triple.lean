import Mathlib
import conjectures.flag_layered_blowup.Statement

namespace FlagLayeredBlowup

open Finset

/-! ## Families whose layers are indexed by all integers -/

/-- Adjacency in a family whose layers are indexed by the integers. -/
def AdjZ {W : Type} (Λ : ℤ → Set (Finset W)) (u v : W) : Prop :=
  u ≠ v ∧ ∃ t, ∃ F ∈ Λ t, u ∈ F ∧ v ∈ F

/-- The properties of a flag 1-layered family, for layers indexed by the integers
(without asking that the layers be nonempty). -/
structure GoodZ {W : Type} (r : ℕ) (Λ : ℤ → Set (Finset W)) : Prop where
  card : ∀ t, ∀ F ∈ Λ t, F.card = r
  disj : ∀ t t', ∀ F, F ∈ Λ t → F ∈ Λ t' → t = t'
  interval : ∀ S : Finset W, S.Nonempty → ∀ a b c : ℤ, a ≤ b → b ≤ c →
    (∃ F ∈ Λ a, S ⊆ F) → (∃ F ∈ Λ c, S ⊆ F) → ∃ F ∈ Λ b, S ⊆ F
  flag : ∀ t, ∀ F ∈ Λ t, ¬ ∃ w, w ∉ F ∧ ∀ u ∈ F, AdjZ Λ u w

/-- The layers `0, ..., N - 1` of such a family, pulled back to `Fin m` along an
injective map whose image contains all the vertices that these layers use. -/
theorem pullback {W : Type} [DecidableEq W] {r : ℕ} {Λ : ℤ → Set (Finset W)}
    (hΛ : GoodZ r Λ) {m N : ℕ} (φ : Fin m ↪ W)
    (hne : ∀ t : ℤ, 0 ≤ t → t < N → (Λ t).Nonempty)
    (hcov : ∀ t : ℤ, 0 ≤ t → t < N → ∀ F ∈ Λ t, ∀ x ∈ F, x ∈ Set.range φ) :
    IsOneLayered r (fun t : Fin N => {F : Finset (Fin m) | F.map φ ∈ Λ ((t : ℕ) : ℤ)}) ∧
    IsFlag (fun t : Fin N => {F : Finset (Fin m) | F.map φ ∈ Λ ((t : ℕ) : ℤ)}) := by
  have h0 : ∀ t : Fin N, (0 : ℤ) ≤ ((t : ℕ) : ℤ) := fun t => Int.natCast_nonneg _
  have hN : ∀ t : Fin N, (((t : ℕ) : ℤ)) < N := fun t => by exact_mod_cast t.isLt
  -- every member of a layer in the window is the image of a subset of `Fin m`
  have lift : ∀ t : Fin N, ∀ G ∈ Λ ((t : ℕ) : ℤ), ∃ F : Finset (Fin m), F.map φ = G := by
    intro t G hG
    refine ⟨univ.filter (fun i => φ i ∈ G), ?_⟩
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      obtain ⟨i, rfl⟩ := hcov _ (h0 t) (hN t) G hG x hx
      exact ⟨i, hx, rfl⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    obtain ⟨G, hG⟩ := hne _ (h0 t) (hN t)
    obtain ⟨F, rfl⟩ := lift t G hG
    exact ⟨F, hG⟩
  · intro t F hF
    have := hΛ.card _ _ hF
    rwa [card_map] at this
  · intro t t' F hF hF'
    have := hΛ.disj _ _ _ hF hF'
    exact Fin.ext (by exact_mod_cast this)
  · rintro S hS a b c hab hbc ⟨F, hF, hSF⟩ ⟨F', hF', hSF'⟩
    have hab' : ((a : ℕ) : ℤ) ≤ ((b : ℕ) : ℤ) := by exact_mod_cast hab
    have hbc' : ((b : ℕ) : ℤ) ≤ ((c : ℕ) : ℤ) := by exact_mod_cast hbc
    obtain ⟨G, hG, hSG⟩ := hΛ.interval (S.map φ) (hS.map) _ _ _ hab' hbc'
      ⟨_, hF, map_subset_map.mpr hSF⟩ ⟨_, hF', map_subset_map.mpr hSF'⟩
    obtain ⟨F'', rfl⟩ := lift b G hG
    exact ⟨F'', hG, map_subset_map.mp hSG⟩
  · rintro t F hF ⟨w, hw, hadj⟩
    refine hΛ.flag _ _ hF ⟨φ w, ?_, ?_⟩
    · simpa using hw
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨hne', t', F', hF', huF', hwF'⟩ := hadj u hu
      exact ⟨fun h => hne' (φ.injective h), _, _, hF', mem_map_of_mem φ huF', mem_map_of_mem φ hwF'⟩

/-! ## The blow-up of a layered graph -/

/-- A graph whose edges carry integer colours such that the colours at each vertex form
an interval. `E` is the set of edges inside the type `Ed`; an edge joins `src e` and
`dst e`; two vertices are joined by at most one edge. -/
structure Base (P Ed : Type) where
  E : Set Ed
  src : Ed → P
  dst : Ed → P
  col : Ed → ℤ
  ne : ∀ e ∈ E, src e ≠ dst e
  simple : ∀ e ∈ E, ∀ e' ∈ E,
    (src e = src e' ∧ dst e = dst e') ∨ (src e = dst e' ∧ dst e = src e') → e = e'
  interval : ∀ p, ∀ e ∈ E, ∀ e' ∈ E, (src e = p ∨ dst e = p) → (src e' = p ∨ dst e' = p) →
    ∀ c, col e ≤ c → c ≤ col e' → ∃ e'' ∈ E, (src e'' = p ∨ dst e'' = p) ∧ col e'' = c

variable {P Ed : Type} [DecidableEq P] [DecidableEq Ed]

/-- The triple made of the `a`-th copy of `src e`, the `b`-th copy of `dst e` and the
label of `e`. -/
def M (G : Base P Ed) (e : Ed) (a b : ℤ) : Finset ((P × ℤ) ⊕ Ed) :=
  {Sum.inl (G.src e, a), Sum.inl (G.dst e, b), Sum.inr e}

/-- Layer `t` of the blow-up with class size `s`. -/
def Blow (G : Base P Ed) (s : ℤ) (t : ℤ) : Set (Finset ((P × ℤ) ⊕ Ed)) :=
  {F | ∃ e ∈ G.E, ∃ a b : ℤ, 0 ≤ a ∧ a < s ∧ 0 ≤ b ∧ b < s ∧ F = M G e a b ∧
    s * G.col e + a + b = t}

omit [DecidableEq P] [DecidableEq Ed] in
lemma mem_Blow {G : Base P Ed} {s t : ℤ} {e : Ed} {a b : ℤ} [DecidableEq P] [DecidableEq Ed]
    (he : e ∈ G.E) (ha : 0 ≤ a) (ha' : a < s)
    (hb : 0 ≤ b) (hb' : b < s) (ht : s * G.col e + a + b = t) : M G e a b ∈ Blow G s t :=
  ⟨e, he, a, b, ha, ha', hb, hb', rfl, ht⟩

lemma mem_M {G : Base P Ed} {e : Ed} {a b : ℤ} {x : (P × ℤ) ⊕ Ed} :
    x ∈ M G e a b ↔ x = Sum.inl (G.src e, a) ∨ x = Sum.inl (G.dst e, b) ∨ x = Sum.inr e := by
  simp [M]

lemma card_M {G : Base P Ed} {e : Ed} (he : e ∈ G.E) (a b : ℤ) : (M G e a b).card = 3 := by
  have h := G.ne e he
  refine card_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · intro h'
    exact h (congrArg Prod.fst (Sum.inl.inj h'))
  · simp
  · simp

/-- A core vertex of a member: it is a copy of an endpoint, and `j` is the index of the
copy of the other endpoint. -/
lemma core_of_mem {G : Base P Ed} {e : Ed} {a b : ℤ} {p : P} {i : ℤ}
    (hx : Sum.inl (p, i) ∈ M G e a b) :
    (G.src e = p ∧ i = a) ∨ (G.dst e = p ∧ i = b) := by
  rw [mem_M] at hx
  rcases hx with h | h | h
  · left
    have := Sum.inl.inj h
    exact ⟨(congrArg Prod.fst this).symm, congrArg Prod.snd this⟩
  · right
    have := Sum.inl.inj h
    exact ⟨(congrArg Prod.fst this).symm, congrArg Prod.snd this⟩
  · exact absurd h (by simp)

lemma label_of_mem {G : Base P Ed} {e e' : Ed} {a b : ℤ}
    (hx : Sum.inr e' ∈ M G e a b) : e' = e := by
  rw [mem_M] at hx
  rcases hx with h | h | h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact Sum.inr.inj h

lemma src_mem_M (G : Base P Ed) (e : Ed) (a b : ℤ) : Sum.inl (G.src e, a) ∈ M G e a b :=
  mem_M.mpr (Or.inl rfl)

lemma dst_mem_M (G : Base P Ed) (e : Ed) (a b : ℤ) : Sum.inl (G.dst e, b) ∈ M G e a b :=
  mem_M.mpr (Or.inr (Or.inl rfl))

lemma label_mem_M (G : Base P Ed) (e : Ed) (a b : ℤ) : Sum.inr e ∈ M G e a b :=
  mem_M.mpr (Or.inr (Or.inr rfl))

/-- The member determines the edge and the two indices. -/
lemma M_inj {G : Base P Ed} {e e' : Ed} {a b a' b' : ℤ} (he : e ∈ G.E)
    (h : M G e a b = M G e' a' b') : e = e' ∧ a = a' ∧ b = b' := by
  have h1 : e = e' := label_of_mem (h ▸ label_mem_M G e a b)
  subst h1
  have hne := G.ne e he
  refine ⟨rfl, ?_, ?_⟩
  · rcases core_of_mem (h ▸ src_mem_M G e a b) with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact h2
    · exact absurd h2.symm hne
  · rcases core_of_mem (h ▸ dst_mem_M G e a b) with ⟨h2, _⟩ | ⟨_, h2⟩
    · exact absurd h2 hne
    · exact h2

/-- Two different core vertices of a member are the copies of its two endpoints. -/
lemma two_core {G : Base P Ed} {e : Ed} {a b : ℤ} {p p' : P} {i i' : ℤ}
    (hx : Sum.inl (p, i) ∈ M G e a b) (hy : Sum.inl (p', i') ∈ M G e a b)
    (hne : (Sum.inl (p', i') : (P × ℤ) ⊕ Ed) ≠ Sum.inl (p, i)) :
    (G.src e = p ∧ i = a ∧ G.dst e = p' ∧ i' = b) ∨
      (G.dst e = p ∧ i = b ∧ G.src e = p' ∧ i' = a) := by
  rcases core_of_mem hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases core_of_mem hy with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · subst h1 h3 h2 h4
    exact absurd rfl hne
  · exact Or.inl ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨h1, h2, h3, h4⟩
  · subst h1 h3 h2 h4
    exact absurd rfl hne

/-- Every `d` with `0 ≤ d ≤ 2s - 2` is a sum of two indices in `[0, s)`. -/
lemma split_sum {s d : ℤ} (h0 : 0 ≤ d) (h1 : d ≤ 2 * s - 2) :
    ∃ a b : ℤ, 0 ≤ a ∧ a < s ∧ 0 ≤ b ∧ b < s ∧ a + b = d := by
  by_cases h : d < s
  · exact ⟨d, 0, h0, h, le_refl _, by omega, by ring⟩
  · exact ⟨s - 1, d - (s - 1), by omega, by omega, by omega, by omega, by ring⟩

/-- **The blow-up theorem** (for graphs): the blow-up of an interval-coloured graph is a
flag 1-layered family of triples. -/
theorem blow_good (G : Base P Ed) (s : ℤ) (hs : 0 < s) : GoodZ 3 (Blow G s) where
  card := by
    rintro t F ⟨e, he, a, b, -, -, -, -, rfl, -⟩
    exact card_M he a b
  disj := by
    rintro t t' F ⟨e, he, a, b, -, -, -, -, rfl, ht⟩ ⟨e', he', a', b', -, -, -, -, h, ht'⟩
    obtain ⟨rfl, rfl, rfl⟩ := M_inj he h
    rw [← ht, ← ht']
  interval := by
    rintro S hS t1 t2 t3 h12 h23 ⟨F1, ⟨e1, he1, a1, b1, ha1, ha1', hb1, hb1', rfl, ht1⟩, hS1⟩
      ⟨F3, ⟨e3, he3, a3, b3, ha3, ha3', hb3, hb3', rfl, ht3⟩, hS3⟩
    by_cases hlab : ∃ e, Sum.inr e ∈ S
    · -- `S` contains a label: both members belong to the same edge
      obtain ⟨e, he⟩ := hlab
      obtain rfl : e = e1 := label_of_mem (hS1 he)
      obtain rfl : e = e3 := label_of_mem (hS3 he)
      have hne := G.ne e he1
      by_cases hsrc : ∃ a, Sum.inl (G.src e, a) ∈ S
      · obtain ⟨a, ha⟩ := hsrc
        have e1' : a = a1 := by
          rcases core_of_mem (hS1 ha) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h.symm hne
        have e3' : a = a3 := by
          rcases core_of_mem (hS3 ha) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h.symm hne
        by_cases hdst : ∃ b, Sum.inl (G.dst e, b) ∈ S
        · obtain ⟨b, hb⟩ := hdst
          have f1 : b = b1 := by
            rcases core_of_mem (hS1 hb) with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h hne
            · exact h
          have f3 : b = b3 := by
            rcases core_of_mem (hS3 hb) with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h hne
            · exact h
          exact ⟨_, mem_Blow he1 ha1 ha1' hb1 hb1' (by omega), hS1⟩
        · refine ⟨_, mem_Blow (b := t2 - s * G.col e - a1) he1 ha1 ha1' (by omega) (by omega)
            (by ring), ?_⟩
          intro x hx
          have hx1 := hS1 hx
          rw [mem_M] at hx1 ⊢
          rcases hx1 with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd ⟨b1, hx⟩ hdst
          · exact Or.inr (Or.inr rfl)
      · by_cases hdst : ∃ b, Sum.inl (G.dst e, b) ∈ S
        · obtain ⟨b, hb⟩ := hdst
          have f1 : b = b1 := by
            rcases core_of_mem (hS1 hb) with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h hne
            · exact h
          have f3 : b = b3 := by
            rcases core_of_mem (hS3 hb) with ⟨h, _⟩ | ⟨_, h⟩
            · exact absurd h hne
            · exact h
          refine ⟨_, mem_Blow (a := t2 - s * G.col e - b1) he1 (by omega) (by omega) hb1 hb1'
            (by ring), ?_⟩
          intro x hx
          have hx1 := hS1 hx
          rw [mem_M] at hx1 ⊢
          rcases hx1 with rfl | rfl | rfl
          · exact absurd ⟨a1, hx⟩ hsrc
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · obtain ⟨a2, b2, h1, h2, h3, h4, h5⟩ :=
            split_sum (s := s) (d := t2 - s * G.col e) (by omega) (by omega)
          refine ⟨_, mem_Blow he1 h1 h2 h3 h4 (by omega), ?_⟩
          intro x hx
          have hx1 := hS1 hx
          rw [mem_M] at hx1 ⊢
          rcases hx1 with rfl | rfl | rfl
          · exact absurd ⟨a1, hx⟩ hsrc
          · exact absurd ⟨b1, hx⟩ hdst
          · exact Or.inr (Or.inr rfl)
    · -- `S` consists of core vertices
      obtain ⟨x, hx⟩ := hS
      rcases x with ⟨p, i⟩ | e
      swap
      · exact absurd ⟨e, hx⟩ hlab
      have c1 := core_of_mem (hS1 hx)
      have c3 := core_of_mem (hS3 hx)
      by_cases h2 : ∃ y ∈ S, y ≠ Sum.inl (p, i)
      · -- two core vertices: the edge is determined
        obtain ⟨y, hy, hyx⟩ := h2
        rcases y with ⟨p', i'⟩ | e
        swap
        · exact absurd ⟨e, hy⟩ hlab
        have key : t1 = t3 := by
          rcases two_core (hS1 hx) (hS1 hy) hyx with ⟨p1, i1, q1, j1⟩ | ⟨p1, i1, q1, j1⟩ <;>
            rcases two_core (hS3 hx) (hS3 hy) hyx with ⟨p3, i3, q3, j3⟩ | ⟨p3, i3, q3, j3⟩
          · obtain rfl := G.simple e1 he1 e3 he3 (Or.inl ⟨p1.trans p3.symm, q1.trans q3.symm⟩)
            omega
          · obtain rfl := G.simple e1 he1 e3 he3 (Or.inr ⟨p1.trans p3.symm, q1.trans q3.symm⟩)
            omega
          · obtain rfl := G.simple e1 he1 e3 he3 (Or.inr ⟨q1.trans q3.symm, p1.trans p3.symm⟩)
            omega
          · obtain rfl := G.simple e1 he1 e3 he3 (Or.inl ⟨q1.trans q3.symm, p1.trans p3.symm⟩)
            omega
        exact ⟨_, mem_Blow he1 ha1 ha1' hb1 hb1' (by omega), hS1⟩
      · -- one core vertex: use the interval of colours at its base vertex
        push Not at h2
        have d1 : (G.src e1 = p ∨ G.dst e1 = p) ∧ 0 ≤ i ∧ i < s ∧
            ∃ j, 0 ≤ j ∧ j < s ∧ s * G.col e1 + i + j = t1 := by
          rcases c1 with ⟨h, rfl⟩ | ⟨h, rfl⟩
          · exact ⟨Or.inl h, ha1, ha1', b1, hb1, hb1', ht1⟩
          · exact ⟨Or.inr h, hb1, hb1', a1, ha1, ha1', by omega⟩
        have d3 : (G.src e3 = p ∨ G.dst e3 = p) ∧
            ∃ j, 0 ≤ j ∧ j < s ∧ s * G.col e3 + i + j = t3 := by
          rcases c3 with ⟨h, rfl⟩ | ⟨h, rfl⟩
          · exact ⟨Or.inl h, b3, hb3, hb3', ht3⟩
          · exact ⟨Or.inr h, a3, ha3, ha3', by omega⟩
        obtain ⟨inc1, hi0, hi1, j1, hj1, hj1', eq1⟩ := d1
        obtain ⟨inc3, j3, hj3, hj3', eq3⟩ := d3
        obtain ⟨d, hd⟩ : ∃ d, d = t2 - i := ⟨_, rfl⟩
        have hc1 : G.col e1 ≤ d / s := by
          apply Int.le_ediv_of_mul_le hs
          rw [mul_comm]
          omega
        have hc3 : d / s ≤ G.col e3 := by
          have h : d / s < G.col e3 + 1 := by
            apply Int.ediv_lt_of_lt_mul hs
            have : (G.col e3 + 1) * s = s * G.col e3 + s := by ring
            omega
          omega
        obtain ⟨e2, he2, inc2, hcol2⟩ := G.interval p e1 he1 e3 he3 inc1 inc3 (d / s) hc1 hc3
        have hmod0 : 0 ≤ d % s := Int.emod_nonneg _ (ne_of_gt hs)
        have hmod1 : d % s < s := Int.emod_lt_of_pos _ hs
        have hdec : s * (d / s) + d % s = d := Int.mul_ediv_add_emod d s
        rcases inc2 with h | h
        · refine ⟨_, mem_Blow (a := i) (b := d % s) he2 hi0 hi1 hmod0 hmod1
            (by rw [hcol2]; omega), ?_⟩
          intro y hy
          rw [h2 y hy, ← h]
          exact src_mem_M G e2 _ _
        · refine ⟨_, mem_Blow (a := d % s) (b := i) he2 hmod0 hmod1 hi0 hi1
            (by rw [hcol2]; omega), ?_⟩
          intro y hy
          rw [h2 y hy, ← h]
          exact dst_mem_M G e2 _ _
  flag := by
    rintro t F ⟨e, he, a, b, ha, ha', hb, hb', rfl, ht⟩ ⟨w, hw, hadj⟩
    obtain ⟨hne, t', F', ⟨e', he', a', b', -, -, -, -, rfl, -⟩, hlab, hw'⟩ :=
      hadj (Sum.inr e) (label_mem_M G e a b)
    obtain rfl : e = e' := label_of_mem hlab
    rw [mem_M] at hw'
    rcases hw' with rfl | rfl | rfl
    · obtain ⟨hne2, t'', F'', ⟨e'', he'', a'', b'', -, -, -, -, rfl, -⟩, h1, h2⟩ :=
        hadj (Sum.inl (G.src e, a)) (src_mem_M G e a b)
      rcases core_of_mem h1 with ⟨h1p, h1i⟩ | ⟨h1p, h1i⟩ <;>
        rcases core_of_mem h2 with ⟨h2p, h2i⟩ | ⟨h2p, h2i⟩
      · exact hne2 (by rw [h1i, h2i])
      · exact G.ne e'' he'' (h1p.trans h2p.symm)
      · exact G.ne e'' he'' (h2p.trans h1p.symm)
      · exact hne2 (by rw [h1i, h2i])
    · obtain ⟨hne2, t'', F'', ⟨e'', he'', a'', b'', -, -, -, -, rfl, -⟩, h1, h2⟩ :=
        hadj (Sum.inl (G.dst e, b)) (dst_mem_M G e a b)
      rcases core_of_mem h1 with ⟨h1p, h1i⟩ | ⟨h1p, h1i⟩ <;>
        rcases core_of_mem h2 with ⟨h2p, h2i⟩ | ⟨h2p, h2i⟩
      · exact hne2 (by rw [h1i, h2i])
      · exact G.ne e'' he'' (h1p.trans h2p.symm)
      · exact G.ne e'' he'' (h2p.trans h1p.symm)
      · exact hne2 (by rw [h1i, h2i])
    · exact hne rfl

/-! ## A graph with about twice as many colours as vertices

Vertices: `Sum.inl j` (regular) and `Sum.inr k` (hubs), `j k : ℤ`. Edges:
`Sum.inl (i, d)` joins the regular vertices `i` and `i + d + 1` and has colour
`2 * i + d + 1`; `Sum.inr (k, e)` joins the hub `k` and the regular vertex `k * B + e`
and has colour `2 * (k * B + e)` if `e < B`, and `2 * (k * B + e) - 2 * B + 1` otherwise.
In both cases the second coordinate runs over `0, ..., 2 * B - 2`. -/

/-- The pairs that are edges. -/
def gE (B : ℤ) : (ℤ × ℤ) ⊕ (ℤ × ℤ) → Prop
  | Sum.inl (_, d) => 0 ≤ d ∧ d < 2 * B - 1
  | Sum.inr (_, e) => 0 ≤ e ∧ e < 2 * B - 1

/-- First endpoint. -/
def gsrc : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ ⊕ ℤ
  | Sum.inl (i, _) => Sum.inl i
  | Sum.inr (k, _) => Sum.inr k

/-- Second endpoint. -/
def gdst (B : ℤ) : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ ⊕ ℤ
  | Sum.inl (i, d) => Sum.inl (i + d + 1)
  | Sum.inr (k, e) => Sum.inl (k * B + e)

/-- Colour. -/
def gcol (B : ℤ) : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ
  | Sum.inl (i, d) => 2 * i + d + 1
  | Sum.inr (k, e) => if e < B then 2 * (k * B + e) else 2 * (k * B + e) - 2 * B + 1

/-- The colours at the regular vertex `j` lie in `[2j - (2B - 1), 2j + (2B - 1)]`. -/
lemma reg_bound (B : ℤ) (j : ℤ) : ∀ x, gE B x →
    (gsrc x = Sum.inl j ∨ gdst B x = Sum.inl j) →
    2 * j - (2 * B - 1) ≤ gcol B x ∧ gcol B x ≤ 2 * j + (2 * B - 1) := by
  rintro (⟨i, d⟩ | ⟨k, e⟩) ⟨h0, h1⟩ h
  · simp only [gsrc, gdst, gcol, Sum.inl.injEq] at h ⊢
    omega
  · simp only [gsrc, gdst, gcol, Sum.inl.injEq, reduceCtorEq, false_or] at h ⊢
    split_ifs <;> omega

/-- Every colour of that interval occurs at the regular vertex `j`. -/
lemma reg_exists (B : ℤ) (hB : 2 ≤ B) (j c : ℤ) (h1 : 2 * j - (2 * B - 1) ≤ c)
    (h2 : c ≤ 2 * j + (2 * B - 1)) :
    ∃ x, gE B x ∧ (gsrc x = Sum.inl j ∨ gdst B x = Sum.inl j) ∧ gcol B x = c := by
  have hBpos : 0 < B := by omega
  rcases lt_trichotomy c (2 * j) with h | h | h
  · refine ⟨Sum.inl (c - j, 2 * j - c - 1), ⟨by omega, by omega⟩, Or.inr ?_, ?_⟩
    · simp only [gdst, Sum.inl.injEq]
      omega
    · simp only [gcol]
      omega
  · have hm0 : 0 ≤ j % B := Int.emod_nonneg _ (by omega)
    have hm1 : j % B < B := Int.emod_lt_of_pos _ hBpos
    have hdec : B * (j / B) + j % B = j := Int.mul_ediv_add_emod j B
    have hcomm : j / B * B = B * (j / B) := mul_comm _ _
    refine ⟨Sum.inr (j / B, j % B), ⟨hm0, by omega⟩, Or.inr ?_, ?_⟩
    · simp only [gdst, Sum.inl.injEq]
      omega
    · simp only [gcol]
      rw [if_pos hm1]
      omega
  · refine ⟨Sum.inl (j, c - 2 * j - 1), ⟨by omega, by omega⟩, Or.inl rfl, ?_⟩
    simp only [gcol]
    omega

/-- The colours at the hub `k` lie in `[2kB, 2kB + 2B - 2]`. -/
lemma hub_bound (B : ℤ) (k : ℤ) : ∀ x, gE B x →
    (gsrc x = Sum.inr k ∨ gdst B x = Sum.inr k) →
    2 * (k * B) ≤ gcol B x ∧ gcol B x ≤ 2 * (k * B) + 2 * B - 2 := by
  rintro (⟨i, d⟩ | ⟨k', e⟩) ⟨h0, h1⟩ h
  · simp [gsrc, gdst] at h
  · simp only [gsrc, gdst, gcol, Sum.inr.injEq, reduceCtorEq, or_false] at h ⊢
    subst h
    split_ifs <;> omega

/-- Every colour of that interval occurs at the hub `k`. -/
lemma hub_exists (B : ℤ) (k c : ℤ) (h1 : 2 * (k * B) ≤ c)
    (h2 : c ≤ 2 * (k * B) + 2 * B - 2) :
    ∃ x, gE B x ∧ (gsrc x = Sum.inr k ∨ gdst B x = Sum.inr k) ∧ gcol B x = c := by
  rcases Int.emod_two_eq_zero_or_one (c - 2 * (k * B)) with h | h
  · refine ⟨Sum.inr (k, (c - 2 * (k * B)) / 2), ⟨by omega, by omega⟩, Or.inl rfl, ?_⟩
    simp only [gcol]
    rw [if_pos (by omega)]
    omega
  · refine ⟨Sum.inr (k, (c - 2 * (k * B)) / 2 + B), ⟨by omega, by omega⟩, Or.inl rfl, ?_⟩
    simp only [gcol]
    rw [if_neg (by omega)]
    omega

/-- Every integer is a colour. -/
lemma col_exists (B : ℤ) (hB : 2 ≤ B) (c : ℤ) : ∃ x, gE B x ∧ gcol B x = c := by
  rcases Int.emod_two_eq_zero_or_one c with h | h
  · refine ⟨Sum.inl (c / 2 - 1, 1), ⟨by omega, by omega⟩, ?_⟩
    simp only [gcol]
    omega
  · refine ⟨Sum.inl ((c - 1) / 2, 0), ⟨by omega, by omega⟩, ?_⟩
    simp only [gcol]
    omega

/-- The graph as a `Base`. -/
def graph (B : ℤ) (hB : 2 ≤ B) : Base (ℤ ⊕ ℤ) ((ℤ × ℤ) ⊕ (ℤ × ℤ)) where
  E := {x | gE B x}
  src := gsrc
  dst := gdst B
  col := gcol B
  ne := by
    rintro (⟨i, d⟩ | ⟨k, e⟩) ⟨h0, h1⟩
    · simp only [gsrc, gdst, ne_eq, Sum.inl.injEq]
      omega
    · simp [gsrc, gdst]
  simple := by
    rintro (⟨i, d⟩ | ⟨k, e⟩) ⟨h0, h1⟩ (⟨i', d'⟩ | ⟨k', e'⟩) ⟨h0', h1'⟩ h
    · simp only [gsrc, gdst, Sum.inl.injEq] at h
      simp only [Sum.inl.injEq, Prod.mk.injEq]
      omega
    · simp [gsrc, gdst] at h
    · simp [gsrc, gdst] at h
    · simp only [gsrc, gdst, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, false_and, and_false,
        or_false] at h
      obtain ⟨rfl, h⟩ := h
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]
      omega
  interval := by
    intro p e he e' he' hinc hinc' c hc hc'
    rcases p with j | k
    · exact reg_exists B hB j c (le_trans (reg_bound B j e he hinc).1 hc)
        (le_trans hc' (reg_bound B j e' he' hinc').2)
    · exact hub_exists B k c (le_trans (hub_bound B k e he hinc).1 hc)
        (le_trans hc' (hub_bound B k e' he' hinc').2)

/-! ## A window of the blow-up, on a finite vertex set -/

/-- Every layer of the blow-up of the graph is nonempty. -/
lemma blow_nonempty (B : ℤ) (hB : 2 ≤ B) (s : ℤ) (hs : 0 < s) (t : ℤ) :
    (Blow (graph B hB) s t).Nonempty := by
  obtain ⟨e, he, hcol⟩ := col_exists B hB (t / s)
  refine ⟨_, mem_Blow (G := graph B hB) (e := e) (a := t % s) (b := 0) he
    (Int.emod_nonneg _ (ne_of_gt hs)) (Int.emod_lt_of_pos _ hs) (le_refl _) hs ?_⟩
  have hdec : s * (t / s) + t % s = t := Int.mul_ediv_add_emod t s
  show s * gcol B e + t % s + 0 = t
  rw [hcol]
  omega

/-- The finite vertex set: `R` regular vertices and `H` hubs, each with `s` copies and
with `w` labels. -/
abbrev Vfin (R H s w : ℕ) : Type := (Fin R ⊕ Fin H) × (Fin s ⊕ Fin w)

/-- Its embedding into the vertices of the blow-up; regular vertices are shifted by `B`. -/
def emb (B : ℤ) (R H s w : ℕ) :
    Vfin R H s w → ((ℤ ⊕ ℤ) × ℤ) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℤ))
  | (Sum.inl i, Sum.inl a) => Sum.inl (Sum.inl (((i : ℕ) : ℤ) - B), ((a : ℕ) : ℤ))
  | (Sum.inr k, Sum.inl a) => Sum.inl (Sum.inr ((k : ℕ) : ℤ), ((a : ℕ) : ℤ))
  | (Sum.inl i, Sum.inr d) => Sum.inr (Sum.inl (((i : ℕ) : ℤ) - B, ((d : ℕ) : ℤ)))
  | (Sum.inr k, Sum.inr e) => Sum.inr (Sum.inr (((k : ℕ) : ℤ), ((e : ℕ) : ℤ)))

lemma emb_injective (B : ℤ) (R H s w : ℕ) : Function.Injective (emb B R H s w) := by
  rintro ⟨i | k, a | d⟩ ⟨i' | k', a' | d'⟩ h <;>
    simp only [emb, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false,
      false_and] at h <;>
    simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] <;>
    omega

lemma emb_reg_core (B : ℤ) (R H s w : ℕ) {j a : ℤ} (hj : -B ≤ j) (hj' : j < R - B)
    (ha : 0 ≤ a) (ha' : a < s) :
    Sum.inl (Sum.inl j, a) ∈ Set.range (emb B R H s w) := by
  refine ⟨(Sum.inl ⟨(j + B).toNat, by omega⟩, Sum.inl ⟨a.toNat, by omega⟩), ?_⟩
  simp only [emb, Sum.inl.injEq, Prod.mk.injEq]
  omega

lemma emb_hub_core (B : ℤ) (R H s w : ℕ) {k a : ℤ} (hk : 0 ≤ k) (hk' : k < H)
    (ha : 0 ≤ a) (ha' : a < s) :
    Sum.inl (Sum.inr k, a) ∈ Set.range (emb B R H s w) := by
  refine ⟨(Sum.inr ⟨k.toNat, by omega⟩, Sum.inl ⟨a.toNat, by omega⟩), ?_⟩
  simp only [emb, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
  omega

lemma emb_reg_label (B : ℤ) (R H s w : ℕ) {i d : ℤ} (hi : -B ≤ i) (hi' : i < R - B)
    (hd : 0 ≤ d) (hd' : d < w) :
    Sum.inr (Sum.inl (i, d)) ∈ Set.range (emb B R H s w) := by
  refine ⟨(Sum.inl ⟨(i + B).toNat, by omega⟩, Sum.inr ⟨d.toNat, by omega⟩), ?_⟩
  simp only [emb, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
  omega

lemma emb_hub_label (B : ℤ) (R H s w : ℕ) {k e : ℤ} (hk : 0 ≤ k) (hk' : k < H)
    (he : 0 ≤ e) (he' : e < w) :
    Sum.inr (Sum.inr (k, e)) ∈ Set.range (emb B R H s w) := by
  refine ⟨(Sum.inr ⟨k.toNat, by omega⟩, Sum.inr ⟨e.toNat, by omega⟩), ?_⟩
  simp only [emb, Sum.inr.injEq, Prod.mk.injEq]
  omega

/-- The layers `0, ..., s * 2BK - 1` of the blow-up only use vertices of the finite
vertex set with `BK + 2B` regular vertices and `K` hubs. -/
lemma window_cover (B K s : ℕ) (hB : 2 ≤ B) (hs : 0 < s) (t : ℤ) (ht0 : 0 ≤ t)
    (htN : t < ((s * (2 * (B * K)) : ℕ) : ℤ)) :
    ∀ F ∈ Blow (graph (B : ℤ) (by exact_mod_cast hB)) (s : ℤ) t, ∀ x ∈ F,
      x ∈ Set.range (emb (B : ℤ) (B * K + 2 * B) K s (2 * B - 1)) := by
  rintro F ⟨e, he, a, b, ha, ha', hb, hb', rfl, ht⟩ x hx
  have hB' : (2 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
  have hs' : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs
  have hK0 : (0 : ℤ) ≤ (K : ℤ) := Int.natCast_nonneg _
  have hw : (((2 * B - 1 : ℕ)) : ℤ) = 2 * (B : ℤ) - 1 := by omega
  have hR : (((B * K + 2 * B : ℕ)) : ℤ) = (B : ℤ) * (K : ℤ) + 2 * (B : ℤ) := by push_cast; ring
  have hN : (((s * (2 * (B * K)) : ℕ)) : ℤ) = (s : ℤ) * (2 * ((B : ℤ) * (K : ℤ))) := by
    push_cast; ring
  rw [hN] at htN
  change (s : ℤ) * gcol (B : ℤ) e + a + b = t at ht
  have he' : gE (B : ℤ) e := he
  -- the colour of the edge lies in `[-1, 2BK - 1]`
  have hc0 : -1 ≤ gcol (B : ℤ) e := by
    by_contra h
    have h' : gcol (B : ℤ) e ≤ -2 := by omega
    have := mul_le_mul_of_nonneg_left h' (le_of_lt hs')
    omega
  have hc1 : gcol (B : ℤ) e ≤ 2 * ((B : ℤ) * (K : ℤ)) - 1 := by
    by_contra h
    have h' : 2 * ((B : ℤ) * (K : ℤ)) ≤ gcol (B : ℤ) e := by omega
    have := mul_le_mul_of_nonneg_left h' (le_of_lt hs')
    omega
  rw [mem_M] at hx
  rcases e with ⟨i, d⟩ | ⟨k, e⟩
  · obtain ⟨hd0, hd1⟩ := he'
    simp only [gcol] at hc0 hc1
    rcases hx with rfl | rfl | rfl
    · exact emb_reg_core _ _ _ _ _ (by omega) (by rw [hR]; omega) ha (by exact_mod_cast ha')
    · exact emb_reg_core _ _ _ _ _ (by omega) (by rw [hR]; omega) hb (by exact_mod_cast hb')
    · exact emb_reg_label _ _ _ _ _ (by omega) (by rw [hR]; omega) hd0 (by rw [hw]; omega)
  · obtain ⟨he0, he1⟩ := he'
    simp only [gcol] at hc0 hc1
    have hk0 : 0 ≤ k := by
      by_contra h
      have h1 : k * (B : ℤ) ≤ -(B : ℤ) := by nlinarith
      split_ifs at hc0 <;> omega
    have hk1 : k < (K : ℤ) := by
      by_contra h
      have h1 : (B : ℤ) * (K : ℤ) ≤ k * (B : ℤ) := by nlinarith
      split_ifs at hc1 <;> omega
    have h2 : 0 ≤ k * (B : ℤ) := by nlinarith
    have h3 : k * (B : ℤ) ≤ (B : ℤ) * (K : ℤ) - (B : ℤ) := by nlinarith
    rcases hx with rfl | rfl | rfl
    · exact emb_hub_core _ _ _ _ _ hk0 hk1 ha (by exact_mod_cast ha')
    · exact emb_reg_core _ _ _ _ _ (by omega) (by rw [hR]; omega) hb (by exact_mod_cast hb')
    · exact emb_hub_label _ _ _ _ _ hk0 hk1 he0 (by rw [hw]; omega)

/-- The families: `s * 2BK` layers on `(BK + 2B + K) * (s + 2B - 1)` vertices. -/
theorem family (B K s : ℕ) (hB : 2 ≤ B) (hs : 0 < s) :
    ∃ L : Fin (s * (2 * (B * K))) →
        Set (Finset (Fin ((B * K + 2 * B + K) * (s + (2 * B - 1))))),
      IsOneLayered 3 L ∧ IsFlag L := by
  have hcard : Fintype.card (Vfin (B * K + 2 * B) K s (2 * B - 1)) =
      (B * K + 2 * B + K) * (s + (2 * B - 1)) := by
    simp [Vfin, Fintype.card_prod, Fintype.card_sum]
  have hB' : (2 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
  have hs' : (0 : ℤ) < (s : ℤ) := by exact_mod_cast hs
  let ψ : Fin ((B * K + 2 * B + K) * (s + (2 * B - 1))) ↪
      ((ℤ ⊕ ℤ) × ℤ) ⊕ ((ℤ × ℤ) ⊕ (ℤ × ℤ)) :=
    (Fintype.equivFinOfCardEq hcard).symm.toEmbedding.trans
      ⟨emb (B : ℤ) (B * K + 2 * B) K s (2 * B - 1), emb_injective _ _ _ _ _⟩
  have h := pullback (blow_good (graph (B : ℤ) hB') (s : ℤ) hs') ψ
    (fun t _ _ => blow_nonempty (B : ℤ) hB' (s : ℤ) hs' t)
    (fun t ht0 htN F hF x hx => by
      obtain ⟨v, rfl⟩ := window_cover B K s hB hs t ht0 htN F hF x hx
      exact ⟨Fintype.equivFinOfCardEq hcard v, by simp [ψ]⟩)
  exact ⟨_, h.1, h.2⟩

end FlagLayeredBlowup

/-- For every `k ≥ 1` there is a flag 1-layered family of triples with more than
`(2 - 1/k) * m` layers on `m` vertices. -/
theorem triple_result : TripleClaim := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨L, h1, h2⟩ := FlagLayeredBlowup.family (10 * (j + 1)) (10 * (j + 1))
    (100 * (j + 1) * (j + 1)) (by omega) (by positivity)
  refine ⟨_, _, L, h1, h2, ?_⟩
  have hw : 2 * (10 * (j + 1)) - 1 = 20 * j + 19 := by omega
  rw [hw]
  nlinarith [Nat.zero_le j, Nat.zero_le (j ^ 2), Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 4)]
