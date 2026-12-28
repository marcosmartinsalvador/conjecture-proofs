import conjectures.queue_paper.Layout

/-! Subdivisions given by a number of subdivision vertices on each half of each edge.

For every ordered pair `(v, w)` of adjacent vertices, `h v w` new vertices are placed on the
half of the edge `vw` at `v`. All subdivisions built in this folder are of this kind. -/

namespace QueuePaper

open SimpleGraph

/-! ### Walks from sequences of vertices -/

section WalkOf

variable {W : Type} {H : SimpleGraph W}

/-- The walk through `f 0, f 1, ..., f n`. -/
def walkOf (f : ℕ → W) : (n : ℕ) → (∀ j < n, H.Adj (f j) (f (j + 1))) → H.Walk (f 0) (f n)
  | 0, _ => Walk.nil
  | n + 1, h => (walkOf f n fun j hj => h j (by omega)).concat (h n (by omega))

theorem walkOf_length (f : ℕ → W) (n : ℕ) (h : ∀ j < n, H.Adj (f j) (f (j + 1))) :
    (walkOf f n h).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walkOf, Walk.length_concat, ih]

theorem walkOf_support (f : ℕ → W) (n : ℕ) (h : ∀ j < n, H.Adj (f j) (f (j + 1))) :
    (walkOf f n h).support = (List.range (n + 1)).map f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walkOf, Walk.support_concat, ih, List.range_succ (n := n + 1), List.map_append]
    rfl

theorem walkOf_edges (f : ℕ → W) (n : ℕ) (h : ∀ j < n, H.Adj (f j) (f (j + 1))) :
    (walkOf f n h).edges = (List.range n).map fun j => s(f j, f (j + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walkOf, Walk.edges_concat, ih, List.range_succ (n := n), List.map_append,
      List.concat_eq_append]
    rfl

end WalkOf

/-! ### The subdivision -/

variable {V : Type} (G : SimpleGraph V) (h : V → V → ℕ)

/-- The vertices: those of `G`, and `(v, w, i)` with `1 ≤ i ≤ h v w` for adjacent `v, w`. -/
abbrev SubV : Type := V ⊕ {x : V × V × ℕ // G.Adj x.1 x.2.1 ∧ 1 ≤ x.2.2 ∧ x.2.2 ≤ h x.1 x.2.1}

instance [Finite V] : Finite (SubV G h) := by
  have : Finite {x : V × V × ℕ // G.Adj x.1 x.2.1 ∧ 1 ≤ x.2.2 ∧ x.2.2 ≤ h x.1 x.2.1} := by
    let f : {x : V × V × ℕ // G.Adj x.1 x.2.1 ∧ 1 ≤ x.2.2 ∧ x.2.2 ≤ h x.1 x.2.1} →
        Σ p : V × V, Fin (h p.1 p.2 + 1) :=
      fun x => ⟨(x.1.1, x.1.2.1), ⟨x.1.2.2, Nat.lt_succ_of_le x.2.2.2⟩⟩
    refine Finite.of_injective f ?_
    rintro ⟨⟨a, b, i⟩, h1⟩ ⟨⟨a', b', i'⟩, h2⟩ e
    simp only [f, Sigma.mk.injEq, Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, e⟩ := e
    simp only [heq_eq_eq, Fin.mk.injEq] at e
    subst e
    rfl
  infer_instance

variable {G}

/-- The point at distance `i` from `v` on the half of the edge `vw` at `v`; `i = 0` is `v`. -/
def hp {v w : V} (a : G.Adj v w) (i : ℕ) : SubV G h :=
  if H : 1 ≤ i ∧ i ≤ h v w then .inr ⟨(v, w, i), a, H⟩ else .inl v

theorem hp_zero {v w : V} (a : G.Adj v w) : hp h a 0 = .inl v := by simp [hp]

theorem hp_pos {v w : V} (a : G.Adj v w) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ h v w) :
    hp h a i = .inr ⟨(v, w, i), a, h1, h2⟩ := by simp [hp, h1, h2]

/-- The number of edges of the path that replaces `vw`. -/
def hlen (v w : V) : ℕ := h v w + h w v + 1

theorem hlen_symm (v w : V) : hlen h w v = hlen h v w := by unfold hlen; omega

/-- The `j`-th vertex on the path that replaces `vw`. -/
def pp {v w : V} (a : G.Adj v w) (j : ℕ) : SubV G h :=
  if j ≤ h v w then hp h a j else hp h a.symm (hlen h v w - j)

theorem pp_symm {v w : V} (a : G.Adj v w) {j : ℕ} (hj : j ≤ hlen h v w) :
    pp h a.symm j = pp h a (hlen h v w - j) := by
  unfold pp
  by_cases h1 : j ≤ h w v
  · have h2 : ¬ hlen h v w - j ≤ h v w := by unfold hlen at *; omega
    rw [ite_eq_left h1, ite_eq_right h2]
    congr 1; omega
  · have h2 : hlen h v w - j ≤ h v w := by unfold hlen at *; omega
    rw [ite_eq_right h1, ite_eq_left h2, hlen_symm]

theorem pp_zero {v w : V} (a : G.Adj v w) : pp h a 0 = .inl v := by simp [pp, hp_zero]

theorem pp_last {v w : V} (a : G.Adj v w) : pp h a (hlen h v w) = .inl w := by
  have := pp_symm h a (Nat.zero_le _)
  rw [pp_zero] at this
  exact this.symm

/-- An inner point of the path, as one of the new vertices. -/
theorem pp_inner {v w : V} (a : G.Adj v w) {j : ℕ} (h0 : 0 < j) (h1 : j < hlen h v w) :
    (∃ H, j ≤ h v w ∧ pp h a j = .inr ⟨(v, w, j), H⟩) ∨
    (∃ H, h v w < j ∧ pp h a j = .inr ⟨(w, v, hlen h v w - j), H⟩) := by
  unfold pp
  by_cases h2 : j ≤ h v w
  · exact .inl ⟨⟨a, h0, h2⟩, h2, by rw [ite_eq_left h2, hp_pos h a h0 h2]⟩
  · have h3 : 1 ≤ hlen h v w - j := by omega
    have h4 : hlen h v w - j ≤ h w v := by unfold hlen; omega
    exact .inr ⟨⟨a.symm, h3, h4⟩, by omega, by rw [ite_eq_right h2, hp_pos h a.symm h3 h4]⟩

theorem pp_inj {v w : V} (a : G.Adj v w) {i j : ℕ} (hi : i ≤ hlen h v w) (hj : j ≤ hlen h v w)
    (e : pp h a i = pp h a j) : i = j := by
  have ends : ∀ {i j : ℕ}, i ≤ hlen h v w → j ≤ hlen h v w → pp h a i = pp h a j → i < j →
      False := by
    intro i j hi hj e hij
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rcases hj.lt_or_eq with h1 | rfl
      · rw [pp_zero] at e
        rcases pp_inner h a hij h1 with ⟨_, _, e'⟩ | ⟨_, _, e'⟩ <;> rw [e'] at e <;> cases e
      · rw [pp_zero, pp_last] at e
        exact a.ne (Sum.inl_injective e)
    · have h1 : i < hlen h v w := by omega
      rcases hj.lt_or_eq with h2 | rfl
      · rcases pp_inner h a h0 h1 with ⟨_, b1, e1⟩ | ⟨_, b1, e1⟩ <;>
          rcases pp_inner h a (h0.trans hij) h2 with ⟨_, b2, e2⟩ | ⟨_, b2, e2⟩ <;>
          rw [e1, e2] at e <;> have e := Subtype.mk.inj (Sum.inr_injective e) <;>
          simp only [Prod.mk.injEq] at e
        · omega
        · exact a.ne e.1
        · exact a.ne e.2.1
        · omega
      · rw [pp_last] at e
        rcases pp_inner h a h0 h1 with ⟨_, _, e'⟩ | ⟨_, _, e'⟩ <;> rw [e'] at e <;> cases e
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact (ends hi hj e h1).elim
  · exact h1
  · exact (ends hj hi e.symm h1).elim

variable (G) in
/-- The subdivided graph. -/
def halfSub : SimpleGraph (SubV G h) where
  Adj x y := ∃ (v w : V) (a : G.Adj v w) (j : ℕ), j < hlen h v w ∧ x = pp h a j ∧ y = pp h a (j + 1)
  symm := ⟨by
    rintro x y ⟨v, w, a, j, hj, rfl, rfl⟩
    refine ⟨w, v, a.symm, hlen h v w - (j + 1), by have := hlen_symm h v w; omega, ?_, ?_⟩
    · rw [pp_symm h a (by omega)]; congr 1; omega
    · rw [pp_symm h a (by omega)]; congr 1; omega⟩
  loopless := ⟨by
    rintro x ⟨v, w, a, j, hj, h1, h2⟩
    have := pp_inj h a (by omega) (by omega) (h1.symm.trans h2)
    omega⟩

/-- An edge of the subdivided graph joins consecutive points of one half, or it is the middle
edge between the two halves. -/
theorem halfSub_cases {x y : SubV G h} (H : (halfSub G h).Adj x y) :
    ∃ (v w : V) (a : G.Adj v w),
      (∃ i < h v w, (x = hp h a i ∧ y = hp h a (i + 1)) ∨ (x = hp h a (i + 1) ∧ y = hp h a i)) ∨
      (x = hp h a (h v w) ∧ y = hp h a.symm (h w v)) := by
  obtain ⟨v, w, a, j, hj, rfl, rfl⟩ := H
  unfold hlen at hj
  rcases lt_trichotomy j (h v w) with h1 | h1 | h1
  · exact ⟨v, w, a, .inl ⟨j, h1, .inl ⟨by simp [pp, h1.le], by simp [pp, Nat.succ_le_of_lt h1]⟩⟩⟩
  · refine ⟨v, w, a, .inr ⟨by simp [pp, h1], ?_⟩⟩
    rw [pp, ite_eq_right (by omega)]; congr 1; unfold hlen; omega
  · refine ⟨w, v, a.symm, .inl ⟨hlen h v w - (j + 1), by unfold hlen; omega, .inr ⟨?_, ?_⟩⟩⟩
    · rw [pp, ite_eq_right (by omega)]; congr 1; unfold hlen; omega
    · rw [pp, ite_eq_right (by omega)]

theorem halfSub_adj {v w : V} (a : G.Adj v w) {j : ℕ} (hj : j < hlen h v w) :
    (halfSub G h).Adj (pp h a j) (pp h a (j + 1)) := ⟨v, w, a, j, hj, rfl, rfl⟩

/-- The path that replaces the edge `vw`. -/
def hpath {v w : V} (a : G.Adj v w) : (halfSub G h).Walk (.inl v) (.inl w) :=
  (walkOf (pp h a) (hlen h v w) fun _ hj => halfSub_adj h a hj).copy
    (pp_zero h a) (pp_last h a)

theorem hpath_support {v w : V} (a : G.Adj v w) :
    (hpath h a).support = (List.range (hlen h v w + 1)).map (pp h a) := by
  rw [hpath, Walk.support_copy, walkOf_support]

theorem hpath_length {v w : V} (a : G.Adj v w) : (hpath h a).length = hlen h v w := by
  rw [hpath, Walk.length_copy, walkOf_length]

theorem mem_hpath_interior {v w : V} (a : G.Adj v w) {x : SubV G h}
    (hx : x ∈ interior (hpath h a)) : ∃ j, 0 < j ∧ j < hlen h v w ∧ x = pp h a j := by
  obtain ⟨h1, h2, h3⟩ := hx
  rw [hpath_support, List.mem_map] at h1
  obtain ⟨j, hj, rfl⟩ := h1
  rw [List.mem_range] at hj
  refine ⟨j, Nat.pos_of_ne_zero ?_, lt_of_le_of_ne (by omega) ?_, rfl⟩
  · rintro rfl; exact h2 (pp_zero h a)
  · rintro rfl; exact h3 (pp_last h a)

variable (G) in
/-- `halfSub G h` is a subdivision of `G`. -/
def halfSubdivision : Subdivision G (halfSub G h) where
  emb := .inl
  emb_injective := Sum.inl_injective
  path a := hpath h a
  isPath a := by
    rw [Walk.isPath_def, hpath_support]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    rw [List.mem_range] at hi hj
    exact pp_inj h a (by omega) (by omega) e
  path_symm {v w} a := by
    apply Walk.ext_support
    rw [Walk.support_reverse, hpath_support, hpath_support, hlen_symm, ← List.map_reverse]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
      rw [pp_symm h a (by omega)]
      congr 1
  interior_new a x hx := by
    obtain ⟨j, h0, h1, rfl⟩ := mem_hpath_interior h a hx
    rintro ⟨u, hu⟩
    rcases pp_inner h a h0 h1 with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] at hu <;> cases hu
  interior_disjoint a a' ne := by
    rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨j, h0, h1, rfl⟩ := mem_hpath_interior h a hx
    obtain ⟨j', h0', h1', e⟩ := mem_hpath_interior h a' hx'
    rcases pp_inner h a h0 h1 with ⟨_, _, e1⟩ | ⟨_, _, e1⟩ <;>
      rcases pp_inner h a' h0' h1' with ⟨_, _, e2⟩ | ⟨_, _, e2⟩ <;>
      rw [e1, e2] at e <;> have e := Subtype.mk.inj (Sum.inr_injective e) <;>
      simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, _⟩ := e
    · exact ne rfl
    · exact ne Sym2.eq_swap
    · exact ne Sym2.eq_swap
    · exact ne rfl
  vertex x := by
    rcases x with v | ⟨⟨v, w, i⟩, a, h1, h2⟩
    · exact .inl ⟨v, rfl⟩
    · have hi : i < hlen h v w := by unfold hlen; simp only at h2; omega
      have e : pp h a i = .inr ⟨(v, w, i), a, h1, h2⟩ := by
        simp only at h1 h2
        rw [pp, ite_eq_left h2, hp_pos h a h1 h2]
      refine .inr ⟨v, w, a, ?_, ?_, ?_⟩
      · rw [hpath_support, List.mem_map]
        exact ⟨i, List.mem_range.mpr (by omega), e⟩
      · exact Sum.inr_ne_inl
      · exact Sum.inr_ne_inl
  edge e := by
    induction e using Sym2.ind with
    | _ x y =>
      rintro ⟨v, w, a, j, hj, rfl, rfl⟩
      refine ⟨v, w, a, ?_⟩
      rw [hpath, Walk.edges_copy, walkOf_edges, List.mem_map]
      exact ⟨j, List.mem_range.mpr hj, rfl⟩

theorem halfSubdivision_count {v w : V} (a : G.Adj v w) :
    (halfSubdivision G h).count a = h v w + h w v := by
  have : ((halfSubdivision G h).path a).length = hlen h v w := hpath_length h a
  unfold Subdivision.count
  rw [this, hlen]
  omega

end QueuePaper
