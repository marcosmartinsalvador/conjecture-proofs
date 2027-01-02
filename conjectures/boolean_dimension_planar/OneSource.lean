import conjectures.boolean_dimension_planar.Rule

/-!
PROOF.md, A3 and A4: levels, and the theorem for two search trees.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {E : V → V → Prop} {rk rk' : V → V → ℕ} {root : V}
  {T T' : SData V} {K : V → V → Prop}

/-- the number of turns -/
noncomputable def lev (T T' : SData V) (K : V → V → Prop) (v : V) : ℕ :=
  (Finset.univ.filter fun x => Turn T T' K v x).card

/-- the turn of `v` of level `j`, or `v` itself -/
noncomputable def up (T T' : SData V) (K : V → V → Prop) (v : V) (j : ℕ) : V :=
  if h : ∃ x, Turn T T' K v x ∧ lev T T' K x = j then h.choose else v

theorem Two.chain (H : Two E rk rk' root T T' K) {b x y : V} (hx : Turn T T' K b x)
    (hy : Turn T T' K b y) (hne : x ≠ y) : Turn T T' K y x ∨ Turn T T' K x y := by
  have hc : Reach E x y ∨ Reach E y x := by
    obtain ⟨⟨a1, a2⟩, -⟩ := hx
    obtain ⟨⟨b1, b2⟩, -⟩ := hy
    rcases le_total (T.pre x) (T.pre y) with h | h
    · exact Or.inl (H.s.reach _ _ h (by omega))
    · exact Or.inr (H.s.reach _ _ h (by omega))
  rcases hc with h | h
  · exact Or.inl ((H.turn_anc hy.1 hy.2.1).2 ⟨hx, hne, h⟩)
  · exact Or.inr ((H.turn_anc hx.1 hx.2.1).2 ⟨hy, hne.symm, h⟩)

theorem Two.lev_lt (H : Two E rk rk' root T T' K) {b x : V} (hx : Turn T T' K b x) :
    lev T T' K x < lev T T' K b := by
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ((H.turn_anc hx.1 hx.2.1).1 hy).1
  · intro h
    have : x ∈ Finset.univ.filter fun y => Turn T T' K x y := h (by simpa using hx)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    have := this.1.1
    omega

theorem Two.lev_inj (H : Two E rk rk' root T T' K) {b x y : V} (hx : Turn T T' K b x)
    (hy : Turn T T' K b y) (h : lev T T' K x = lev T T' K y) : x = y := by
  by_contra hne
  rcases H.chain hx hy hne with q | q
  · have := H.lev_lt q; omega
  · have := H.lev_lt q; omega

theorem Two.lev_ex (H : Two E rk rk' root T T' K) {b : V} {j : ℕ} (hj : j < lev T T' K b) :
    ∃ x, Turn T T' K b x ∧ lev T T' K x = j := by
  have h1 : (Finset.univ.filter fun x => Turn T T' K b x).image (lev T T' K) =
      Finset.range (lev T T' K b) := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨x, hx, rfl⟩ := hi
      exact Finset.mem_range.2 (H.lev_lt hx)
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      · exact le_rfl
      · intro x hx y hy hxy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
        exact H.lev_inj hx hy hxy
  have h2 : j ∈ (Finset.univ.filter fun x => Turn T T' K b x).image (lev T T' K) := by
    rw [h1]; exact Finset.mem_range.2 hj
  simpa using h2

theorem Two.up_turn (H : Two E rk rk' root T T' K) {b : V} {j : ℕ} (hj : j < lev T T' K b) :
    Turn T T' K b (up T T' K b j) ∧ lev T T' K (up T T' K b j) = j := by
  have h := H.lev_ex hj
  unfold up
  rw [dite_eq_left h]
  exact h.choose_spec

theorem Two.up_self (H : Two E rk rk' root T T' K) {b : V} : up T T' K b (lev T T' K b) = b := by
  unfold up
  rw [dite_eq_right]
  rintro ⟨x, h1, h2⟩
  have := H.lev_lt h1; omega

/-- the turns of a turn -/
theorem Two.up_turns (H : Two E rk rk' root T T' K) {b x : V} {j : ℕ} (hj : j ≤ lev T T' K b) :
    Turn T T' K (up T T' K b j) x ↔ Turn T T' K b x ∧ lev T T' K x < j := by
  rcases Nat.lt_or_ge j (lev T T' K b) with h | h
  · obtain ⟨h1, h2⟩ := H.up_turn h
    constructor
    · intro hx
      have h3 := H.lev_lt hx
      exact ⟨((H.turn_anc h1.1 h1.2.1).1 hx).1, by omega⟩
    · rintro ⟨hx, hl⟩
      have hne : x ≠ up T T' K b j := by rintro rfl; omega
      rcases H.chain hx h1 hne with q | q
      · exact q
      · have := H.lev_lt q; omega
  · have : j = lev T T' K b := by omega
    subst this
    rw [H.up_self]
    exact ⟨fun h => ⟨h, H.lev_lt h⟩, fun h => h.1⟩

theorem Two.up_lev (H : Two E rk rk' root T T' K) {b : V} {j : ℕ} (hj : j ≤ lev T T' K b) :
    lev T T' K (up T T' K b j) = j := by
  rcases Nat.lt_or_ge j (lev T T' K b) with h | h
  · exact (H.up_turn h).2
  · have : j = lev T T' K b := by omega
    subst this; rw [H.up_self]

/-- a first vertex in the order of `T` that `u` reaches -/
theorem exists_low (T : SData V) (E : V → V → Prop) (u : V) :
    ∃ v, Reach E u v ∧ ∀ z, Reach E u z → T.pre v ≤ T.pre z := by
  obtain ⟨v, h1, h2⟩ := Finset.exists_min_image (Finset.univ.filter fun z => Reach E u z) T.pre
    ⟨u, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Relation.ReflTransGen.refl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact ⟨v, h1, h2⟩

noncomputable def low (T : SData V) (E : V → V → Prop) (u : V) : V := (exists_low T E u).choose

theorem low_reach (T : SData V) (E : V → V → Prop) (u : V) : Reach E u (low T E u) :=
  (exists_low T E u).choose_spec.1

theorem low_le (T : SData V) (E : V → V → Prop) {u z : V} (h : Reach E u z) :
    T.pre (low T E u) ≤ T.pre z := (exists_low T E u).choose_spec.2 z h

noncomputable def lo (T : SData V) (E : V → V → Prop) (u : V) : ℕ := T.pre (low T E u)

/-- the conditions under which the levels decide -/
def Ja (T T' : SData V) (E : V → V → Prop) (u b : V) : Prop :=
  J T T' u b ∧ lo T E u ≤ T.pre b ∧ lo T' E u ≤ T'.pre b

theorem Two.ja_turns (H : Two E rk rk' root T T' K) {u b : V} (h : Ja T T' E u b) (x : V) :
    Turn T T' K u x ↔ Turn T T' K b x ∧ lev T T' K x < lev T T' K u := by
  have h1 : ∀ x, Turn T T' K u x ↔ Turn T T' K b x ∧ Reach E x u := fun x =>
    H.claim1 h.1 (low_reach T E u) h.2.1 (low_reach T' E u) h.2.2
  constructor
  · intro hx; exact ⟨((h1 x).1 hx).1, H.lev_lt hx⟩
  · rintro ⟨hx, hl⟩
    obtain ⟨y, hy, he⟩ := H.lev_ex hl
    rw [H.lev_inj hx ((h1 y).1 hy).1 he.symm]; exact hy

theorem Two.ja_lev (H : Two E rk rk' root T T' K) {u b : V} (h : Ja T T' E u b) :
    lev T T' K u ≤ lev T T' K b := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact ((H.ja_turns h x).1 hx).1

theorem Two.ja_eq (H : Two E rk rk' root T T' K) {u b : V} (h : Ja T T' E u b)
    (he : lev T T' K u = lev T T' K b) : Reach E u b := by
  refine H.claim2 h.1 (fun y hy => ((H.ja_turns h y).1 hy).1) (low_reach T E u) h.2.1 ?_
  intro y hy
  exact H.turn_reach ((H.ja_turns h y).2 ⟨hy, by rw [he]; exact H.lev_lt hy⟩)

/-- reaching `b` and reaching the turn of `b` two levels up is the same -/
theorem Two.ja_up (H : Two E rk rk' root T T' K) {u b : V} (h : Ja T T' E u b)
    (hl : lev T T' K u < lev T T' K b) :
    (Reach E u b ↔ Reach E u (up T T' K b (lev T T' K u + 1))) ∧
      J T T' u (up T T' K b (lev T T' K u + 1)) := by
  obtain ⟨d1, d2⟩ := H.up_turn hl
  set d := up T T' K b (lev T T' K u) with hd
  have hdu : ¬ Reach E d u := by
    intro q
    have := (H.ja_turns h d).1 (H.turn_down h.1 d1 q)
    omega
  rcases Nat.lt_or_ge (lev T T' K u + 1) (lev T T' K b) with q | q
  · obtain ⟨w1, w2⟩ := H.up_turn q
    set w := up T T' K b (lev T T' K u + 1) with hw
    have hdw : Turn T T' K w d := (H.up_turns q.le).2 ⟨d1, by omega⟩
    have hwu : ¬ Reach E w u := fun r => hdu ((H.turn_reach hdw).trans r)
    refine ⟨⟨fun r => H.claim3 r d1 w1 (H.turn_reach hdw) (by rintro e; rw [e] at d2; omega) hdu,
      fun r => r.trans (H.turn_reach w1)⟩, ?_⟩
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ := w1
    obtain ⟨j1, j2⟩ := h.1
    have l1 := H.s.le b
    have l2 := H.s'.le b
    constructor
    · by_contra r; exact hwu (H.s.reach _ _ (by omega) (by omega))
    · by_contra r; exact hwu (H.s'.reach _ _ (by omega) (by omega))
  · have : lev T T' K u + 1 = lev T T' K b := by omega
    rw [this, H.up_self]
    exact ⟨Iff.rfl, h.1⟩

/-- the set `D` of Claim 4 -/
noncomputable def dset (T T' : SData V) (K E : V → V → Prop) (w : V) : Finset V :=
  Finset.univ.filter fun u => Ja T T' E u w ∧ lev T T' K u + 1 = lev T T' K w ∧ ¬ Reach E u w

/-- the number `β` of Claim 4: no element of `D` has a smaller `lo` -/
theorem exists_beta (D : Finset V) (f : V → ℕ) : ∃ B : ℕ, ∀ u, f u < B ↔ ∀ x ∈ D, f u < f x := by
  rcases D.eq_empty_or_nonempty with rfl | h
  · refine ⟨Finset.univ.sup f + 1, fun u => ?_⟩
    have : f u ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ u)
    simp; omega
  · obtain ⟨x, hx, hm⟩ := Finset.exists_min_image D f h
    exact ⟨f x, fun u => ⟨fun h y hy => lt_of_lt_of_le h (hm y hy), fun h => h x hx⟩⟩

theorem Two.ja_last (H : Two E rk rk' root T T' K) {u w : V} (hj : J T T' u w)
    (hl : lev T T' K u + 1 = lev T T' K w) :
    Reach E u w ↔ (lo T E u ≤ T.pre w ∧ lo T' E u ≤ T'.pre w) ∧
      ((∀ x ∈ dset T T' K E w, lo T E u < lo T E x) ∨
        (∀ x ∈ dset T T' K E w, lo T' E u < lo T' E x)) := by
  constructor
  · intro h
    have a : lo T E u ≤ T.pre w ∧ lo T' E u ≤ T'.pre w := ⟨low_le T E h, low_le T' E h⟩
    refine ⟨a, ?_⟩
    by_contra q
    push Not at q
    obtain ⟨⟨u1, m1, l1⟩, ⟨u2, m2, l2⟩⟩ := q
    simp only [dset, Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2
    obtain ⟨d1, d2⟩ := H.up_turn (b := w) (j := lev T T' K u) (by omega)
    have tt : ∀ z, Ja T T' E z w → lev T T' K z + 1 = lev T T' K w →
        ∀ x, Turn T T' K z x ↔ Turn T T' K w x ∧ x ≠ up T T' K w (lev T T' K u) := by
      intro z hz hz2 x
      rw [H.ja_turns hz]
      constructor
      · rintro ⟨g1, g2⟩
        refine ⟨g1, ?_⟩
        rintro rfl; omega
      · rintro ⟨g1, g2⟩
        refine ⟨g1, ?_⟩
        have := H.lev_lt g1
        rcases Nat.lt_or_ge (lev T T' K x) (lev T T' K z) with r | r
        · exact r
        · exact absurd (H.lev_inj g1 d1 (by omega)) g2
    refine H.claim4 d1 ?_ (tt u ⟨hj, a⟩ hl) (tt u1 m1.1 m1.2.1) (tt u2 m2.1 m2.2.1) hj m1.1.1 m2.1.1
      h m1.2.2 m2.2.2 (low_reach T E u1) (fun z hz => l1.trans (low_le T E hz))
      (low_reach T' E u1) m1.1.2.2 (low_reach T E u2) m2.1.2.1 (low_reach T' E u2)
      (fun z hz => l2.trans (low_le T' E hz))
    intro x hx
    by_cases e : x = up T T' K w (lev T T' K u)
    · rw [e]
    · have := H.lev_lt hx
      have h3 : lev T T' K x < lev T T' K u := by
        rcases Nat.lt_or_ge (lev T T' K x) (lev T T' K u) with r | r
        · exact r
        · exact absurd (H.lev_inj hx d1 (by omega)) e
      exact H.turn_reach ((H.up_turns (by omega)).2 ⟨hx, h3⟩)
  · rintro ⟨a, q⟩
    by_contra h
    have hm : u ∈ dset T T' K E w := by
      simp only [dset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hj, a⟩, hl, h⟩
    rcases q with q | q
    · exact lt_irrefl _ (q u hm)
    · exact lt_irrefl _ (q u hm)

/-- the rule -/
def Phi (p : Fin 20 → Prop) : Prop :=
  -- above in `T`, above in `T'`
  (p 0 ∧ ¬ p 1) ∨ (p 2 ∧ ¬ p 3) ∨
  -- left in both, and the first vertices reached in the right order
  ((¬ p 0 ∧ p 4) ∧ (¬ p 2 ∧ p 5) ∧ ¬ p 6 ∧ ¬ p 7 ∧
    -- same number of turns
    (¬ p 8 ∨
      -- even, odd
      ((((p 9 ∧ ¬ p 10) ∨ (¬ p 9 ∧ p 10) ∨ p 11) ∧ (p 12 ∧ p 13) ∧ (p 14 ∨ p 15)) ∨
        (¬ ((p 9 ∧ ¬ p 10) ∨ (¬ p 9 ∧ p 10) ∨ p 11) ∧ (p 16 ∧ p 17) ∧ (p 18 ∨ p 19)))))

/-- **One source.** -/
theorem Two.rep (H : Two E rk rk' root T T' K) : Rep 20 Phi (Reach E) := by
  set l := lev T T' K with hl
  set U := up T T' K with hU
  choose β hβ using fun w => exists_beta (dset T T' K E w) (lo T E)
  choose β' hβ' using fun w => exists_beta (dset T T' K E w) (lo T' E)
  obtain ⟨g1, g2, g3, hg⟩ := class_key (fun v => l v % 2 = 0)
  have key : ∀ (α γ : V → ℕ) (t : ℕ), ∃ k : V → ℕ, ∀ u b, l u % 2 = t → l u < l b →
      (∀ j, j < l u → U u j = U b j) → (k u < k b ↔ α u < γ (U b (l u + 1))) := by
    intro α γ t
    obtain ⟨k, hk⟩ := num_key (lkey l U α γ t)
    exact ⟨k, fun u b h1 h2 h3 => (hk u b).trans (lkey_lt l U α γ t u b h1 h2 h3)⟩
  choose k hk using key
  obtain ⟨M, hM⟩ : ∃ M, ∀ v, T.lst v ≤ M ∧ T'.lst v ≤ M ∧ lo T E v ≤ M ∧ lo T' E v ≤ M := by
    refine ⟨Finset.univ.sup fun v => T.lst v + T'.lst v + lo T E v + lo T' E v, fun v => ?_⟩
    have := Finset.le_sup (f := fun v => T.lst v + T'.lst v + lo T E v + lo T' E v)
      (Finset.mem_univ v)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  refine ⟨![T.pre, T.lst, T'.pre, T'.lst, fun v => M - T.lst v, fun v => M - T'.lst v,
    fun v => M - lo T E v, fun v => M - lo T' E v, l, g1, g2, g3,
    k (lo T E) (fun w => T.pre w + 1) 0, k (lo T' E) (fun w => T'.pre w + 1) 0,
    k (lo T E) β 0, k (lo T' E) β' 0,
    k (lo T E) (fun w => T.pre w + 1) 1, k (lo T' E) (fun w => T'.pre w + 1) 1,
    k (lo T E) β 1, k (lo T' E) β' 1], ?_⟩
  intro u b hne
  show Reach E u b ↔
    ((T.pre u < T.pre b ∧ ¬ T.lst u < T.lst b) ∨ (T'.pre u < T'.pre b ∧ ¬ T'.lst u < T'.lst b) ∨
    ((¬ T.pre u < T.pre b ∧ M - T.lst u < M - T.lst b) ∧
      (¬ T'.pre u < T'.pre b ∧ M - T'.lst u < M - T'.lst b) ∧
      ¬ M - lo T E u < M - lo T E b ∧ ¬ M - lo T' E u < M - lo T' E b ∧
      (¬ l u < l b ∨
        ((((g1 u < g1 b ∧ ¬ g2 u < g2 b) ∨ (¬ g1 u < g1 b ∧ g2 u < g2 b) ∨ g3 u < g3 b) ∧
          (k (lo T E) (fun w => T.pre w + 1) 0 u < k (lo T E) (fun w => T.pre w + 1) 0 b ∧
            k (lo T' E) (fun w => T'.pre w + 1) 0 u < k (lo T' E) (fun w => T'.pre w + 1) 0 b) ∧
          (k (lo T E) β 0 u < k (lo T E) β 0 b ∨ k (lo T' E) β' 0 u < k (lo T' E) β' 0 b)) ∨
        (¬ ((g1 u < g1 b ∧ ¬ g2 u < g2 b) ∨ (¬ g1 u < g1 b ∧ g2 u < g2 b) ∨ g3 u < g3 b) ∧
          (k (lo T E) (fun w => T.pre w + 1) 1 u < k (lo T E) (fun w => T.pre w + 1) 1 b ∧
            k (lo T' E) (fun w => T'.pre w + 1) 1 u < k (lo T' E) (fun w => T'.pre w + 1) 1 b) ∧
          (k (lo T E) β 1 u < k (lo T E) β 1 b ∨ k (lo T' E) β' 1 u < k (lo T' E) β' 1 b))))))
  rw [← hg u b hne]
  have n1 : T.pre u ≠ T.pre b := fun h => hne (H.s.inj _ _ h)
  have n2 : T'.pre u ≠ T'.pre b := fun h => hne (H.s'.inj _ _ h)
  have l1 := H.s.le u
  have l2 := H.s.le b
  have l3 := H.s'.le u
  have l4 := H.s'.le b
  have m1 := hM u
  have m2 := hM b
  have lb : lo T E b ≤ T.pre b := low_le T E Relation.ReflTransGen.refl
  have lb' : lo T' E b ≤ T'.pre b := low_le T' E Relation.ReflTransGen.refl
  -- the last part, for a pair with the conditions `Ja`
  have main : Ja T T' E u b → l u < l b → ∀ t, l u % 2 = t →
      (Reach E u b ↔ (k (lo T E) (fun w => T.pre w + 1) t u < k (lo T E) (fun w => T.pre w + 1) t b ∧
            k (lo T' E) (fun w => T'.pre w + 1) t u < k (lo T' E) (fun w => T'.pre w + 1) t b) ∧
          (k (lo T E) β t u < k (lo T E) β t b ∨ k (lo T' E) β' t u < k (lo T' E) β' t b)) := by
    intro hj hlt t ht
    have hpre : ∀ j, j < l u → U u j = U b j := by
      intro j hjl
      obtain ⟨x1, x2⟩ := H.up_turn hjl
      obtain ⟨y1, y2⟩ := H.up_turn (lt_trans hjl hlt)
      exact H.lev_inj ((H.ja_turns hj _).1 x1).1 y1 (x2.trans y2.symm)
    rw [hk _ _ t u b ht hlt hpre, hk _ _ t u b ht hlt hpre, hk _ _ t u b ht hlt hpre,
      hk _ _ t u b ht hlt hpre, hβ, hβ']
    obtain ⟨q1, q2⟩ := H.ja_up hj hlt
    rw [q1, H.ja_last q2 (H.up_lev (show l u + 1 ≤ l b from hlt)).symm]
    simp only [Nat.lt_succ_iff]
    exact Iff.rfl
  constructor
  · intro h
    by_cases c1 : T.pre u < T.pre b
    · left
      have := H.s.lam u b c1.le (H.s.dfs _ _ h)
      exact ⟨c1, by omega⟩
    by_cases c2 : T'.pre u < T'.pre b
    · right; left
      have := H.s'.lam u b c2.le (H.s'.dfs _ _ h)
      exact ⟨c2, by omega⟩
    right; right
    have nbu : ¬ Reach E b u := fun q => hne (H.ac _ _ h q)
    have j1 : T.lst b < T.pre u := by
      by_contra q; exact nbu (H.s.reach _ _ (by omega) (by omega))
    have j2 : T'.lst b < T'.pre u := by
      by_contra q; exact nbu (H.s'.reach _ _ (by omega) (by omega))
    have o1 : lo T E u ≤ lo T E b := low_le T E (h.trans (low_reach T E b))
    have o2 : lo T' E u ≤ lo T' E b := low_le T' E (h.trans (low_reach T' E b))
    have hj : Ja T T' E u b := ⟨⟨j1, j2⟩, by omega, by omega⟩
    refine ⟨⟨c1, by omega⟩, ⟨c2, by omega⟩, by omega, by omega, ?_⟩
    by_cases hlt : l u < l b
    · right
      rcases Nat.mod_two_eq_zero_or_one (l u) with e | e
      · left; exact ⟨e, (main hj hlt 0 e).1 h⟩
      · right; exact ⟨by omega, (main hj hlt 1 e).1 h⟩
    · left; exact hlt
  · rintro (⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5, a6, a7⟩)
    · exact H.s.reach _ _ a1.le (by omega)
    · exact H.s'.reach _ _ a1.le (by omega)
    · have j1 : T.lst b < T.pre u := by
        by_contra q
        have := H.s.lam b u (by omega) (by omega); omega
      have j2 : T'.lst b < T'.pre u := by
        by_contra q
        have := H.s'.lam b u (by omega) (by omega); omega
      have hj : Ja T T' E u b := ⟨⟨j1, j2⟩, by omega, by omega⟩
      have hle : l u ≤ l b := H.ja_lev hj
      rcases a7 with a7 | ⟨e, a7⟩ | ⟨e, a7⟩
      · exact H.ja_eq hj (show l u = l b by omega)
      · by_cases hlt : l u < l b
        · exact (main hj hlt 0 e).2 a7
        · exact H.ja_eq hj (show l u = l b by omega)
      · by_cases hlt : l u < l b
        · exact (main hj hlt 1 (by omega)).2 a7
        · exact H.ja_eq hj (show l u = l b by omega)

end BDP
