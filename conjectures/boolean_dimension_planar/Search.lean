import Mathlib

/-!
PROOF.md, A1 to A3: two search trees of a planar digraph with one source.
`pre`, `lst`: the subtree of `v` is the interval `[pre v, lst v]`.
-/

namespace BDP

variable {V : Type*}

/-- "a reaches b" -/
abbrev Reach (E : V → V → Prop) : V → V → Prop := Relation.ReflTransGen E

/-- the data of a search tree: number of the visit, last number in the subtree, parent,
and the child of `x` on the way to `b` -/
structure SData (V : Type*) where
  pre : V → ℕ
  lst : V → ℕ
  par : V → V
  ch : V → V → V

/-- `u` lies under the edge `x → y`, in the walk round the tree; `rk` is the rotation -/
def Under (T : SData V) (rk : V → V → ℕ) (x y u : V) : Prop :=
  (T.lst y < T.pre u ∨ (T.pre y < T.pre u ∧ T.pre u ≤ T.lst y ∧ rk y x < rk y (T.ch y u))) ∧
  (T.lst u < T.pre x ∨ (T.pre x < T.pre u ∧ T.pre u ≤ T.lst x ∧ rk x (T.ch x u) < rk x y))

/-- the facts (D1), (D2), (D3) of PROOF.md, A1 -/
structure STree0 (E : V → V → Prop) (rk : V → V → ℕ) (root : V) (T : SData V) : Prop where
  inj : ∀ a b, T.pre a = T.pre b → a = b
  le : ∀ v, T.pre v ≤ T.lst v
  lam : ∀ a b, T.pre a ≤ T.pre b → T.pre b ≤ T.lst a → T.lst b ≤ T.lst a
  top : ∀ v, T.pre root ≤ T.pre v ∧ T.lst v ≤ T.lst root
  dfs : ∀ a b, Reach E a b → T.pre b ≤ T.lst a
  reach : ∀ a b, T.pre a ≤ T.pre b → T.pre b ≤ T.lst a → Reach E a b
  child : ∀ x b, T.pre x < T.pre b → T.pre b ≤ T.lst x →
    E x (T.ch x b) ∧ T.pre x < T.pre (T.ch x b) ∧ T.pre (T.ch x b) ≤ T.pre b ∧
      T.pre b ≤ T.lst (T.ch x b)
  first : ∀ x b y, T.pre x < T.pre b → T.pre b ≤ T.lst x → E x y → Reach E y b →
    rk x (T.ch x b) ≤ rk x y
  mono : ∀ h v b, T.pre h < T.pre v → T.pre v ≤ T.pre b → T.pre b ≤ T.lst h →
    rk h (T.ch h v) ≤ rk h (T.ch h b)
  par : ∀ y, y ≠ root → E (T.par y) y ∧ T.pre (T.par y) < T.pre y ∧ T.pre y ≤ T.lst (T.par y)
  chpar : ∀ y b, y ≠ root → T.pre y ≤ T.pre b → T.pre b ≤ T.lst y → T.ch (T.par y) b = y
  rkinj : ∀ x y z, E x y → E x z → rk x y = rk x z → y = z

/-- with (N): no crossing -/
structure STree (E : V → V → Prop) (rk : V → V → ℕ) (root : V) (T : SData V) : Prop
    extends STree0 E rk root T where
  arc : ∀ x y, E x y → ∀ u z, Reach E u z → ¬ Reach E u y →
    (Under T rk x y u ↔ Under T rk x y z)

/-- the facts (R): `K y o` says that the edge `y → o` is inner -/
structure Rot (E : V → V → Prop) (rk rk' : V → V → ℕ) (root : V) (T T' : SData V)
    (K : V → V → Prop) : Prop where
  kT : ∀ y o, E y o → (K y o ↔ y ≠ root ∧ T.par y ≠ T'.par y ∧ rk y (T'.par y) < rk y o)
  kT' : ∀ y o, E y o → (K y o ↔ y ≠ root ∧ T.par y ≠ T'.par y ∧ rk' y (T.par y) < rk' y o)
  r2 : ∀ y o o', E y o → E y o' → ¬ K y o → K y o' → rk y o < rk y o' ∧ rk' y o < rk' y o'
  r3 : ∀ y o o', E y o → E y o' → (K y o ↔ K y o') → (rk y o < rk y o' ↔ rk' y o' < rk' y o)
  r4 : ∀ x y o o', E x y → (T.par y ≠ x ∨ T'.par y ≠ x) → E y o → E y o' → ¬ K y o → ¬ K y o' → rk y o ≤ rk y o' →
    ¬ (rk y x < rk y o ∧ rk' y x < rk' y o')

/-- everything about one digraph -/
structure Two (E : V → V → Prop) (rk rk' : V → V → ℕ) (root : V) (T T' : SData V)
    (K : V → V → Prop) : Prop where
  ac : ∀ a b, Reach E a b → Reach E b a → a = b
  s : STree E rk root T
  s' : STree E rk' root T'
  r : Rot E rk rk' root T T' K

variable {E : V → V → Prop} {rk rk' : V → V → ℕ} {root : V} {T T' : SData V} {K : V → V → Prop}

theorem Two.symm (H : Two E rk rk' root T T' K) : Two E rk' rk root T' T K where
  ac := H.ac
  s := H.s'
  s' := H.s
  r :=
    { kT := fun y o h => by rw [H.r.kT' y o h]; constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b.symm, c⟩
      kT' := fun y o h => by rw [H.r.kT y o h]; constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b.symm, c⟩
      r2 := fun y o o' h h' k k' => (H.r.r2 y o o' h h' k k').symm
      r3 := fun y o o' h h' k => (H.r.r3 y o' o h' h k.symm).symm
      r4 := by
        intro x y o o' hx hp h h' k k' hle hh
        have h3 := H.r.r3 y o o' h h' (by tauto)
        exact H.r.r4 x y o' o hx hp.symm h' h k' k (by omega) ⟨hh.2, hh.1⟩ }

/-- `x` is a turn of `b` -/
def Turn (T T' : SData V) (K : V → V → Prop) (b x : V) : Prop :=
  (T.pre x < T.pre b ∧ T.pre b ≤ T.lst x) ∧ (T'.pre x < T'.pre b ∧ T'.pre b ≤ T'.lst x) ∧
    K x (T.ch x b)

/-- `b` is left of `u` in `T`, and in `T'` -/
def J (T T' : SData V) (u b : V) : Prop := T.lst b < T.pre u ∧ T'.lst b < T'.pre u

/-- both trees leave a common ancestor of `b` by edges of the same class -/
theorem Two.same (H : Two E rk rk' root T T' K) {x b : V}
    (h : T.pre x < T.pre b ∧ T.pre b ≤ T.lst x) (h' : T'.pre x < T'.pre b ∧ T'.pre b ≤ T'.lst x) :
    (K x (T.ch x b) ↔ K x (T'.ch x b)) ∧ rk x (T.ch x b) ≤ rk x (T'.ch x b) ∧
      rk' x (T'.ch x b) ≤ rk' x (T.ch x b) := by
  obtain ⟨e1, a1, a2, a3⟩ := H.s.child x b h.1 h.2
  obtain ⟨e2, b1, b2, b3⟩ := H.s'.child x b h'.1 h'.2
  have h1 := H.s.first x b _ h.1 h.2 e2 (H.s'.reach _ _ b2 b3)
  have h2 := H.s'.first x b _ h'.1 h'.2 e1 (H.s.reach _ _ a2 a3)
  refine ⟨?_, h1, h2⟩
  by_cases k1 : K x (T.ch x b) <;> by_cases k2 : K x (T'.ch x b)
  · simp [k1, k2]
  · have := (H.r.r2 x _ _ e2 e1 k2 k1).1; omega
  · have := (H.r.r2 x _ _ e1 e2 k1 k2).2; omega
  · simp [k1, k2]

theorem Two.turn_symm (H : Two E rk rk' root T T' K) {x b : V} :
    Turn T T' K b x ↔ Turn T' T K b x := by
  unfold Turn
  constructor
  · rintro ⟨h, h', k⟩; exact ⟨h', h, (H.same h h').1.1 k⟩
  · rintro ⟨h', h, k⟩; exact ⟨h, h', (H.same h h').1.2 k⟩

theorem Two.turn_reach (H : Two E rk rk' root T T' K) {x b : V} (h : Turn T T' K b x) :
    Reach E x b := H.s.reach _ _ h.1.1.le h.1.2

theorem J.symm {u b : V} (h : J T T' u b) : J T' T u b := ⟨h.2, h.1⟩

/-- a turn of `b`: then `b` lies under the edge by which the other tree enters the turn -/
theorem Two.turn_under (H : Two E rk rk' root T T' K) {u h : V} (ht : Turn T T' K u h) :
    h ≠ root ∧ T.par h ≠ T'.par h ∧ E (T'.par h) h ∧ Under T rk (T'.par h) h u := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, k⟩ := ht
  obtain ⟨e1, c1, c2, c3⟩ := H.s.child h u a1 a2
  obtain ⟨hr, hp, hk⟩ := (H.r.kT h _ e1).1 k
  obtain ⟨p1, p2, p3⟩ := H.s'.par h hr
  refine ⟨hr, hp, p1, ?_⟩
  · refine ⟨Or.inr ⟨a1, a2, hk⟩, ?_⟩
    have d := H.s.dfs _ _ (Relation.ReflTransGen.single p1)
    have l1 := H.s.le h
    have l2 := H.s.lam h u a1.le a2
    rcases lt_or_ge (T.lst h) (T.pre (T'.par h)) with q | q
    · left; omega
    · rcases le_or_gt (T.pre h) (T.pre (T'.par h)) with q2 | q2
      · exfalso
        have r1 := H.s.reach _ _ q2 q
        have := H.ac _ _ r1 (Relation.ReflTransGen.single p1)
        rw [← this] at p2; omega
      · right
        have l3 := H.s.lam (T'.par h) h q2.le d
        refine ⟨by omega, by omega, ?_⟩
        -- the edge of the other tree is not the tree edge
        obtain ⟨f1, f2, f3, f4⟩ := H.s.child (T'.par h) h q2 d
        have g1 := H.s.first (T'.par h) h h q2 d p1 Relation.ReflTransGen.refl
        have g2 := H.s.mono (T'.par h) h u q2 a1.le (by omega)
        have g3 := H.s.first (T'.par h) u (T.ch (T'.par h) h) (by omega) (by omega) f1
          ((H.s.reach _ _ f3 f4).trans (H.s.reach _ _ a1.le a2))
        rcases Nat.lt_or_ge (rk (T'.par h) (T.ch (T'.par h) u)) (rk (T'.par h) h) with q3 | q3
        · exact q3
        · exfalso
          have h5 : T.ch (T'.par h) h = h := H.s.rkinj _ _ _ f1 p1 (by omega)
          obtain ⟨t1, t2, t3⟩ := H.s.par h hr
          have t4 := H.s.chpar h h hr le_rfl (H.s.le h)
          -- the tree parent and `T'.par h` are both ancestors of `h`
          rcases lt_trichotomy (T.pre (T'.par h)) (T.pre (T.par h)) with w | w | w
          · obtain ⟨s1, s2, s3, s4⟩ := H.s.child (T'.par h) (T.par h) w (by
              have := H.s.lam (T.par h) h t2.le t3; have := H.s.le (T.par h)
              have := H.s.lam (T'.par h) h q2.le d
              rcases Nat.lt_or_ge (T.lst (T'.par h)) (T.pre (T.par h)) with z | z
              · omega
              · exact z)
            have s5 := H.s.first (T'.par h) h _ q2 d s1
              ((H.s.reach _ _ s3 s4).trans (Relation.ReflTransGen.single t1))
            have s6 := H.s.mono (T'.par h) (T.par h) h w t2.le d
            have s7 := H.s.rkinj _ _ _ f1 s1 (by omega)
            rw [h5] at s7
            rw [← s7] at s3; omega
          · exact hp (H.s.inj _ _ w.symm)
          · obtain ⟨s1, s2, s3, s4⟩ := H.s.child (T.par h) (T'.par h) w (by
              have := H.s.lam (T.par h) h t2.le t3; have := H.s.le (T'.par h)
              rcases Nat.lt_or_ge (T.lst (T.par h)) (T.pre (T'.par h)) with z | z
              · omega
              · exact z)
            have s6 := H.s.mono (T.par h) (T'.par h) h w q2.le t3
            have s5 := H.s.first (T.par h) h _ t2 t3 s1
              ((H.s.reach _ _ s3 s4).trans (Relation.ReflTransGen.single p1))
            rw [t4] at s5 s6
            have s7 := H.s.rkinj _ _ _ t1 s1 (by omega)
            rw [← s7] at s3; omega

/-- one half of Claim 1 -/
theorem Two.turn_half (H : Two E rk rk' root T T' K) {u b v h : V}
    (hJ : T.lst b < T.pre u) (hv : Reach E u v) (hb : T.pre v ≤ T.pre b)
    (ht : Turn T T' K u h) :
    (T.pre h < T.pre b ∧ T.pre b ≤ T.lst h) ∧ K h (T.ch h b) := by
  obtain ⟨hr, hp, p1, hU⟩ := H.turn_under ht
  obtain ⟨⟨a1, a2⟩, -, -⟩ := ht
  have hn : ¬ Reach E u h := by
    intro q
    have := H.ac _ _ q (H.s.reach _ _ a1.le a2)
    rw [this] at a1; omega
  have hV := ((H.s.arc _ _ p1 u v hv hn).1 hU).1
  have l2 := H.s.lam h u a1.le a2
  have l3 := H.s.le b
  rcases hV with q | ⟨q1, q2, q3⟩
  · omega
  · have b1 : T.pre h < T.pre b := by omega
    have b2 : T.pre b ≤ T.lst h := by omega
    have m1 := H.s.mono h v b q1 hb b2
    refine ⟨⟨b1, b2⟩, ?_⟩
    obtain ⟨e2, -⟩ := H.s.child h b b1 b2
    exact (H.r.kT h _ e2).2 ⟨hr, hp, by omega⟩

theorem STree0.ch_eq {E : V → V → Prop} {rk : V → V → ℕ} {root : V} {T : SData V}
    (S : STree0 E rk root T) {x d w : V} (h1 : T.pre x < T.pre d) (h2 : T.pre d ≤ T.pre w)
    (h3 : T.pre w ≤ T.lst d) (h4 : T.pre w ≤ T.lst x) : T.ch x d = T.ch x w := by
  obtain ⟨e1, a1, a2, a3⟩ := S.child x d h1 (by omega)
  obtain ⟨e2, b1, b2, b3⟩ := S.child x w (by omega) h4
  have g1 := S.mono x d w h1 h2 h4
  have g2 := S.first x w _ (by omega) h4 e1 ((S.reach _ _ a2 a3).trans (S.reach _ _ h2 h3))
  exact S.rkinj _ _ _ e1 e2 (by omega)

theorem STree0.under_tree {E : V → V → Prop} {rk : V → V → ℕ} {root : V} {T : SData V}
    (S : STree0 E rk root T) {x y u : V} (hy : y ≠ root) (h : T.par y = x) :
    ¬ Under T rk x y u := by
  subst h
  obtain ⟨e, p1, p2⟩ := S.par y hy
  have l0 := S.le y
  have cy := S.chpar y y hy le_rfl l0
  rintro ⟨h1, h2⟩
  have l1 := S.le u
  have l2 := S.le (T.par y)
  have l3 := S.lam _ _ p1.le p2
  rcases h2 with h2 | ⟨h2, h3, h4⟩
  · rcases h1 with h1 | h1 <;> omega
  · rcases h1 with h1 | ⟨h1, h5, h6⟩
    · have := S.mono (T.par y) y u p1 (by omega) h3
      rw [cy] at this; omega
    · rw [S.chpar y u hy h1.le h5] at h4; omega

theorem STree0.par_max {E : V → V → Prop} {rk : V → V → ℕ} {root : V} {T : SData V}
    (S : STree0 E rk root T) {d w : V} (hw : w ≠ root) (h1 : T.pre d < T.pre w)
    (h2 : T.pre w ≤ T.lst d) : T.pre d ≤ T.pre (T.par w) ∧ T.pre (T.par w) ≤ T.lst d := by
  obtain ⟨p1, p2, p3⟩ := S.par w hw
  have q : T.pre d ≤ T.pre (T.par w) := by
    by_contra h
    have c1 := S.ch_eq (x := T.par w) (d := d) (w := w) (by omega) h1.le h2 p3
    rw [S.chpar w w hw le_rfl (S.le w)] at c1
    obtain ⟨e1, a1, a2, a3⟩ := S.child (T.par w) d (by omega) (by omega)
    rw [c1] at a2; omega
  exact ⟨q, by omega⟩

/-- second half of Claim 1 -/
theorem Two.turn_down (H : Two E rk rk' root T T' K) {u b x : V} (hJ : J T T' u b)
    (ht : Turn T T' K b x) (hx : Reach E x u) : Turn T T' K u x := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, k⟩ := ht
  obtain ⟨j1, j2⟩ := hJ
  have l1 := H.s.le b
  have l2 := H.s'.le b
  have d1 := H.s.dfs _ _ hx
  have d2 := H.s'.dfs _ _ hx
  have m := H.s.mono x b u a1 (by omega) d1
  obtain ⟨e1, -⟩ := H.s.child x b a1 a2
  obtain ⟨e2, -⟩ := H.s.child x u (by omega) d1
  refine ⟨⟨by omega, d1⟩, ⟨by omega, d2⟩, ?_⟩
  by_contra k2
  have := (H.r.r2 x _ _ e2 e1 k2 k).1
  omega

theorem Two.claim1 (H : Two E rk rk' root T T' K) {u b v v' h : V} (hJ : J T T' u b)
    (hv : Reach E u v) (hb : T.pre v ≤ T.pre b) (hv' : Reach E u v') (hb' : T'.pre v' ≤ T'.pre b) :
    Turn T T' K u h ↔ Turn T T' K b h ∧ Reach E h u := by
  constructor
  · intro ht
    have h1 := H.turn_half hJ.1 hv hb ht
    have h2 := H.symm.turn_half hJ.2 hv' hb' (H.turn_symm.1 ht)
    exact ⟨⟨h1.1, h2.1, h1.2⟩, H.turn_reach ht⟩
  · rintro ⟨ht, hr⟩
    exact H.turn_down hJ ht hr

/-- the turns of a common ancestor -/
theorem Two.turn_anc (H : Two E rk rk' root T T' K) {d w x : V}
    (h1 : T.pre d < T.pre w ∧ T.pre w ≤ T.lst d) (h2 : T'.pre d < T'.pre w ∧ T'.pre w ≤ T'.lst d) :
    Turn T T' K d x ↔ Turn T T' K w x ∧ x ≠ d ∧ Reach E x d := by
  constructor
  · intro ht
    have hr := H.turn_reach ht
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, k⟩ := ht
    have l1 := H.s.lam x d a1.le a2
    have l2 := H.s'.lam x d a3.le a4
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩, ?_, hr⟩
    · rwa [← H.s.ch_eq a1 h1.1.le h1.2 (by omega)]
    · rintro rfl; omega
  · rintro ⟨⟨⟨a1, a2⟩, ⟨a3, a4⟩, k⟩, hne, hr⟩
    have d1 := H.s.dfs _ _ hr
    have d2 := H.s'.dfs _ _ hr
    have b1 : T.pre x < T.pre d := by
      by_contra q
      exact hne (H.ac _ _ hr (H.s.reach _ _ (by omega) (by omega)))
    have b2 : T'.pre x < T'.pre d := by
      by_contra q
      exact hne (H.ac _ _ hr (H.s'.reach _ _ (by omega) (by omega)))
    refine ⟨⟨b1, d1⟩, ⟨b2, d2⟩, ?_⟩
    rwa [H.s.ch_eq b1 h1.1.le h1.2 a2]

end BDP
