import conjectures.boolean_dimension_planar.Search

/-!
PROOF.md, A2 and A3: Claims 2, 3, 4.
-/

namespace BDP

variable {V : Type*} {E : V → V → Prop} {rk rk' : V → V → ℕ} {root : V} {T T' : SData V}
  {K : V → V → Prop}

/-- the edge of `T'` on the way to `b` that passes over `u` in `T` -/
theorem Two.switch (H : Two E rk rk' root T T' K) {u b : V} (hJ : T.lst b < T.pre u) :
    ∃ y, y ≠ root ∧ (T'.pre y ≤ T'.pre b ∧ T'.pre b ≤ T'.lst y) ∧ T.lst y < T.pre u ∧
      T.pre u ≤ T.lst (T'.par y) := by
  have key : ∀ n z, T'.pre z ≤ n → (T'.pre z ≤ T'.pre b ∧ T'.pre b ≤ T'.lst z) →
      T.lst z < T.pre u → ∃ y, y ≠ root ∧ (T'.pre y ≤ T'.pre b ∧ T'.pre b ≤ T'.lst y) ∧
        T.lst y < T.pre u ∧ T.pre u ≤ T.lst (T'.par y) := by
    intro n
    induction n with
    | zero =>
      intro z hz h1 h2
      have hr : z ≠ root := by
        rintro rfl
        have := H.s.top u; have := H.s.le u; omega
      obtain ⟨-, p2, p3⟩ := H.s'.par z hr
      omega
    | succ n ih =>
      intro z hz h1 h2
      have hr : z ≠ root := by
        rintro rfl
        have := H.s.top u; have := H.s.le u; omega
      obtain ⟨-, p2, p3⟩ := H.s'.par z hr
      rcases Nat.lt_or_ge (T.lst (T'.par z)) (T.pre u) with q | q
      · have l := H.s'.lam (T'.par z) z p2.le p3
        exact ih (T'.par z) (by omega) ⟨by omega, by omega⟩ q
      · exact ⟨z, hr, h1, h2, q⟩
  exact key _ b le_rfl ⟨le_rfl, H.s'.le b⟩ hJ

theorem Two.claim2 (H : Two E rk rk' root T T' K) {u b v : V} (hJ : J T T' u b)
    (hs : ∀ y, Turn T T' K u y → Turn T T' K b y) (hv : Reach E u v)
    (hb : T.pre v ≤ T.pre b) (ht : ∀ y, Turn T T' K b y → Reach E y u) : Reach E u b := by
  by_contra hub
  obtain ⟨y, hr, ⟨y1, y2⟩, hyu, hup⟩ := H.switch hJ.1
  obtain ⟨p1, p2, p3⟩ := H.s'.par y hr
  set p := T'.par y with hp
  have hyb : Reach E y b := H.s'.reach _ _ y1 y2
  have hpy : Reach E p y := Relation.ReflTransGen.single p1
  have nup : ¬ Reach E u p := fun q => hub (q.trans (hpy.trans hyb))
  have nuy : ¬ Reach E u y := fun q => hub (q.trans hyb)
  have nyu : ¬ Reach E y u := fun q => by have := H.s.dfs _ _ q; omega
  have j2 := hJ.2
  have lb := H.s'.le b
  have lb1 := H.s.le b
  have hU : Under T rk p y u := by
    refine ⟨Or.inl hyu, ?_⟩
    rcases Nat.lt_or_ge (T.pre u) (T.pre p) with q | q
    · left
      by_contra h
      exact nup (H.s.reach _ _ q.le (by omega))
    · right
      have hne : T.pre p ≠ T.pre u := fun h => nup (by rw [H.s.inj _ _ h])
      have a1 : T.pre p < T.pre u := by omega
      have a2 := H.s'.dfs _ _ (H.s.reach _ _ q hup)
      have a3 : T'.pre p < T'.pre u := by omega
      refine ⟨a1, hup, ?_⟩
      obtain ⟨k1, k2, k3⟩ := H.same ⟨a1, hup⟩ ⟨a3, a2⟩
      obtain ⟨e1, c1, c2, c3⟩ := H.s.child p u a1 hup
      obtain ⟨e2, d1, d2, d3⟩ := H.s'.child p u a3 a2
      have m := H.s'.mono p b u (by omega) (by omega) a2
      rw [H.s'.chpar y b hr y1 y2] at m
      have hne1 : T'.ch p u ≠ y := by
        intro h; rw [h] at d2 d3; exact nyu (H.s'.reach _ _ d2 d3)
      have m' : rk' p y < rk' p (T'.ch p u) := by
        rcases Nat.lt_or_ge (rk' p y) (rk' p (T'.ch p u)) with h | h
        · exact h
        · exact absurd (H.s'.rkinj _ _ _ e2 p1 (by omega)) hne1
      by_cases ky : K p y <;> by_cases ko : K p (T'.ch p u)
      · have := (H.r.r3 p (T'.ch p u) y e2 p1 (by tauto)).2 m'; omega
      · have := (H.r.r2 p _ _ e2 p1 ko ky).2; omega
      · exfalso
        have t1 : Turn T T' K u p := ⟨⟨a1, hup⟩, ⟨a3, a2⟩, k1.2 ko⟩
        have t2 := H.turn_symm.1 (hs p t1)
        have := t2.2.2
        rw [H.s'.chpar y b hr y1 y2] at this
        exact ky this
      · have := (H.r.r3 p (T'.ch p u) y e2 p1 (by tauto)).2 m'; omega
  have hV := ((H.s.arc _ _ p1 u v hv nuy).1 hU).1
  have hby := H.s.dfs _ _ hyb
  have ly := H.s.le y
  rcases hV with q | ⟨q1, q2, q3⟩
  · omega
  · have m := H.s.mono y v b q1 hb hby
    obtain ⟨e1, -⟩ := H.s.child y b (by omega) hby
    have hpp : T.par y ≠ T'.par y := by
      intro h
      have h1 := H.s.par y hr
      rw [h, ← hp] at h1
      have h2 := H.s.chpar y y hr le_rfl ly
      rw [h, ← hp] at h2
      rcases hU.2 with w | ⟨w1, w2, w3⟩
      · have := H.s.le u; omega
      · have := H.s.mono p y u h1.2.1 (by omega) w2
        rw [h2] at this; omega
    have hby' : T'.pre y < T'.pre b := by
      rcases Nat.lt_or_ge (T'.pre y) (T'.pre b) with h | h
      · exact h
      · have := H.s'.inj y b (by omega); rw [this] at q1; omega
    have t : Turn T T' K b y :=
      ⟨⟨by omega, hby⟩, ⟨hby', y2⟩, (H.r.kT y _ e1).2 ⟨hr, hpp, by rw [← hp]; omega⟩⟩
    exact nyu (ht y t)

theorem Two.claim3 (H : Two E rk rk' root T T' K) {u b d w : V} (hub : Reach E u b)
    (hd : Turn T T' K b d) (hw : Turn T T' K b w) (hdw : Reach E d w) (hne : d ≠ w)
    (hdu : ¬ Reach E d u) : Reach E u w := by
  by_contra huw
  obtain ⟨hr, hp, p1, hU⟩ := H.turn_under hw
  have h1 := (H.s.arc _ _ p1 u b hub huw).2 hU
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -⟩ := hd
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ := hw
  have d1 := H.s.dfs _ _ hdw
  have d2 := H.s'.dfs _ _ hdw
  have c1 : T.pre d < T.pre w := by
    by_contra q
    exact hne (H.ac _ _ hdw (H.s.reach _ _ (by omega) (by omega)))
  have c2 : T'.pre d < T'.pre w := by
    by_contra q
    exact hne (H.ac _ _ hdw (H.s'.reach _ _ (by omega) (by omega)))
  obtain ⟨m1, m2⟩ := H.s'.par_max hr c2 d2
  have hdx : Reach E d (T'.par w) := H.s'.reach _ _ m1 m2
  have d3 := H.s.dfs _ _ hdx
  have lu := H.s.le u
  have lw := H.s.le w
  rcases h1.1 with q | ⟨q1, q2, -⟩
  · rcases h1.2 with r | ⟨r1, r2, -⟩
    · exact hdu (H.s.reach _ _ (by omega) (by omega))
    · exact hdu (hdx.trans (H.s.reach _ _ r1.le r2))
  · exact hdu (hdw.trans (H.s.reach _ _ q1.le q2))

/-- step (ii) of Claim 4 -/
theorem Two.under_other (H : Two E rk rk' root T T' K) {x y u v : V} (hxy : E x y)
    (n1 : ¬ Reach E u x) (n2 : ¬ Reach E u y) (l : T.lst y < T.pre u) (l' : T'.lst y < T'.pre u)
    (ht : ∀ h, Turn T T' K u h ↔ Turn T T' K x h) (hv : Reach E u v)
    (p1 : T.pre v ≤ T.pre x) (p2 : T.pre v ≤ T.pre y) : Under T' rk' x y u := by
  have hn : ¬ Under T rk x y u := by
    intro h
    have ly := H.s.le y
    rcases ((H.s.arc _ _ hxy u v hv n2).1 h).1 with q | ⟨q, -⟩ <;> omega
  have hx1 : T.pre x < T.pre u := by
    rcases Nat.lt_or_ge (T.pre x) (T.pre u) with q | q
    · exact q
    · exfalso
      apply hn
      refine ⟨Or.inl l, Or.inl ?_⟩
      by_contra h
      exact n1 (H.s.reach _ _ q (by omega))
  refine ⟨Or.inl l', ?_⟩
  rcases Nat.lt_or_ge (T'.pre x) (T'.pre u) with q | q
  swap
  · left
    by_contra h
    exact n1 (H.s'.reach _ _ q (by omega))
  right
  rcases Nat.lt_or_ge (T'.lst x) (T'.pre u) with q1 | q1
  · exfalso
    rcases Nat.lt_or_ge (T.lst x) (T.pre u) with q2 | q2
    · exact n1 (H.claim2 ⟨q2, q1⟩ (fun y h => (ht y).1 h) hv p1
        (fun y h => H.turn_reach ((ht y).2 h)))
    · have := H.s'.dfs _ _ (H.s.reach _ _ hx1.le q2); omega
  refine ⟨q, q1, ?_⟩
  have hxu := H.s'.reach _ _ q.le q1
  have q2 := H.s.dfs _ _ hxu
  have nyu : ¬ Reach E y u := fun q => by have := H.s.dfs _ _ q; omega
  obtain ⟨k1, k2, k3⟩ := H.same ⟨hx1, q2⟩ ⟨q, q1⟩
  obtain ⟨e1, c1, c2, c3⟩ := H.s.child x u hx1 q2
  obtain ⟨e2, d1, d2, d3⟩ := H.s'.child x u q q1
  have k : ¬ K x (T.ch x u) := by
    intro k
    have := ((ht x).1 ⟨⟨hx1, q2⟩, ⟨q, q1⟩, k⟩).1.1
    omega
  have hne : T.ch x u ≠ y := by
    intro h; rw [h] at c2 c3; exact nyu (H.s.reach _ _ c2 c3)
  have hne' : T'.ch x u ≠ y := by
    intro h; rw [h] at d2 d3; exact nyu (H.s'.reach _ _ d2 d3)
  have r1 : rk x y < rk x (T.ch x u) := by
    rcases Nat.lt_or_ge (rk x y) (rk x (T.ch x u)) with h | h
    · exact h
    · exfalso
      rcases Nat.lt_or_ge (rk x (T.ch x u)) (rk x y) with h1 | h1
      · exact hn ⟨Or.inl l, Or.inr ⟨hx1, q2, h1⟩⟩
      · exact hne (H.s.rkinj _ _ _ e1 hxy (by omega))
  have ky : ¬ K x y := by
    intro ky
    have := (H.r.r2 x _ _ e1 hxy k ky).1; omega
  have ko : ¬ K x (T'.ch x u) := fun h => k (k1.2 h)
  by_contra h
  have h2 : rk' x y < rk' x (T'.ch x u) := by
    rcases Nat.lt_or_ge (rk' x y) (rk' x (T'.ch x u)) with h1 | h1
    · exact h1
    · exact absurd (H.s'.rkinj _ _ _ e2 hxy (by omega)) hne'
  have := (H.r.r3 x _ _ e2 hxy (by tauto)).2 h2
  omega

theorem first_edge {E : V → V → Prop} {P : V → Prop} {u w : V} (h : Reach E u w) (hu : ¬ P u)
    (hw : P w) : ∃ x y, Reach E u x ∧ E x y ∧ Reach E y w ∧ ¬ P x ∧ P y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hw hu
  | head e h ih =>
    rename_i a c
    by_cases hc : P c
    · exact ⟨a, c, Relation.ReflTransGen.refl, e, h, hu, hc⟩
    · obtain ⟨x, y, h1, h2⟩ := ih hc
      exact ⟨x, y, h1.head e, h2⟩

theorem Two.claim4 (H : Two E rk rk' root T T' K) {u u1 u2 w d v1 v1' v2 v2' : V}
    (hd : Turn T T' K w d) (hl : ∀ x, Turn T T' K w x → Reach E x d)
    (tu : ∀ x, Turn T T' K u x ↔ Turn T T' K w x ∧ x ≠ d)
    (tu1 : ∀ x, Turn T T' K u1 x ↔ Turn T T' K w x ∧ x ≠ d)
    (tu2 : ∀ x, Turn T T' K u2 x ↔ Turn T T' K w x ∧ x ≠ d)
    (ju : J T T' u w) (j1 : J T T' u1 w) (j2 : J T T' u2 w)
    (huw : Reach E u w) (h1 : ¬ Reach E u1 w) (h2 : ¬ Reach E u2 w)
    (r1 : Reach E u1 v1) (m1 : ∀ z, Reach E u z → T.pre v1 ≤ T.pre z)
    (r1' : Reach E u1 v1') (a1 : T'.pre v1' ≤ T'.pre w)
    (r2 : Reach E u2 v2) (a2 : T.pre v2 ≤ T.pre w)
    (r2' : Reach E u2 v2') (m2 : ∀ z, Reach E u z → T'.pre v2' ≤ T'.pre z) : False := by
  have hdw := H.turn_reach hd
  obtain ⟨D1, D2, -⟩ := id hd
  have lw := H.s.le w
  have lw' := H.s'.le w
  have tdw : ∀ x, Turn T T' K d x ↔ Turn T T' K w x ∧ x ≠ d := fun x =>
    (H.turn_anc D1 D2).trans ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hl x h.1⟩⟩
  have nd : ∀ z, J T T' z w → (∀ x, Turn T T' K z x ↔ Turn T T' K w x ∧ x ≠ d) →
      ¬ Reach E d z := fun z j t r => ((t d).1 (H.turn_down j hd r)).2 rfl
  have du := nd u ju tu
  have d1 := nd u1 j1 tu1
  have d2 := nd u2 j2 tu2
  -- everything that `d` does not reach and that is right of `w` is right of `I(d)`
  have right : ∀ z y, J T T' z w → ¬ Reach E d z → (T.pre d ≤ T.pre y ∧ T.pre y ≤ T.lst d) →
      (T'.pre d ≤ T'.pre y ∧ T'.pre y ≤ T'.lst d) → T.lst y < T.pre z ∧ T'.lst y < T'.pre z := by
    intro z y j n hy hy'
    have l1 := H.s.lam d y hy.1 hy.2
    have l2 := H.s'.lam d y hy'.1 hy'.2
    obtain ⟨g1, g2⟩ := j
    constructor
    · by_contra q; exact n (H.s.reach _ _ (by omega) (by omega))
    · by_contra q; exact n (H.s'.reach _ _ (by omega) (by omega))
  have nud : ¬ Reach E u d := by
    intro q
    refine h1 (Relation.ReflTransGen.trans (H.claim2 (right u1 d j1 d1 ⟨le_rfl, H.s.le d⟩ ⟨le_rfl, H.s'.le d⟩)
      (fun y h => (tdw y).2 ((tu1 y).1 h)) r1 (m1 d q)
      (fun y h => H.turn_reach ((tu1 y).2 ((tdw y).1 h)))) hdw)
  obtain ⟨x, y, hux, hxy, hyw, ndx, hdy⟩ := first_edge (P := fun z => Reach E d z) huw du hdw
  have huy := hux.tail hxy
  have hxw : Reach E x w := hyw.head hxy
  -- `d` is above `y` in both trees
  have Y : T.pre d ≤ T.pre y ∧ T.pre y ≤ T.lst d := by
    refine ⟨?_, H.s.dfs _ _ hdy⟩
    by_contra q
    have := H.s.dfs _ _ hyw
    have e := H.ac _ _ hdy (H.s.reach _ _ (by omega) (by omega))
    rw [e] at q; omega
  have Y' : T'.pre d ≤ T'.pre y ∧ T'.pre y ≤ T'.lst d := by
    refine ⟨?_, H.s'.dfs _ _ hdy⟩
    by_contra q
    have := H.s'.dfs _ _ hyw
    have e := H.ac _ _ hdy (H.s'.reach _ _ (by omega) (by omega))
    rw [e] at q; omega
  have jx : J T T' x w := by
    have g1 := H.s.dfs _ _ hxw
    have g2 := H.s'.dfs _ _ hxw
    constructor
    · by_contra q
      rcases Nat.lt_or_ge (T.pre w) (T.pre x) with q1 | q1
      · exact ndx (hdw.trans (H.s.reach _ _ q1.le (by omega)))
      · rcases Nat.lt_or_ge (T.pre d) (T.pre x) with q2 | q2
        · exact ndx (H.s.reach _ _ q2.le (by omega))
        · exact nud (hux.trans (H.s.reach _ _ q2 (by omega)))
    · by_contra q
      rcases Nat.lt_or_ge (T'.pre w) (T'.pre x) with q1 | q1
      · exact ndx (hdw.trans (H.s'.reach _ _ q1.le (by omega)))
      · rcases Nat.lt_or_ge (T'.pre d) (T'.pre x) with q2 | q2
        · exact ndx (H.s'.reach _ _ q2.le (by omega))
        · exact nud (hux.trans (H.s'.reach _ _ q2 (by omega)))
  have tx : ∀ h, Turn T T' K x h ↔ Turn T T' K w h ∧ h ≠ d := by
    intro h
    rw [H.claim1 jx hxw le_rfl hxw le_rfl]
    constructor
    · rintro ⟨g1, g2⟩
      refine ⟨g1, ?_⟩
      rintro rfl; exact ndx g2
    · intro g
      exact ⟨g.1, (H.turn_reach ((tu h).2 g)).trans hux⟩
  have n1x : ¬ Reach E u1 x := fun q => h1 (q.trans hxw)
  have n1y : ¬ Reach E u1 y := fun q => h1 (q.trans hyw)
  have n2x : ¬ Reach E u2 x := fun q => h2 (q.trans hxw)
  have n2y : ¬ Reach E u2 y := fun q => h2 (q.trans hyw)
  obtain ⟨R1, R1'⟩ := right u1 y j1 d1 Y Y'
  obtain ⟨R2, R2'⟩ := right u2 y j2 d2 Y Y'
  have U1 := H.under_other hxy n1x n1y R1 R1' (fun h => (tu1 h).trans (tx h).symm) r1
    (m1 x hux) (m1 y huy)
  have U2 := H.symm.under_other hxy n2x n2y R2' R2
    (fun h => H.turn_symm.symm.trans (((tu2 h).trans (tx h).symm).trans H.turn_symm)) r2'
    (m2 x hux) (m2 y huy)
  have W1 := ((H.s'.arc _ _ hxy u1 v1' r1' n1y).1 U1).1
  have W2 := ((H.s.arc _ _ hxy u2 v2 r2 n2y).1 U2).1
  have g1 := H.s.dfs _ _ hyw
  have g2 := H.s'.dfs _ _ hyw
  have ly := H.s.le y
  have ly' := H.s'.le y
  rcases W1 with q | ⟨b1, b2, b3⟩
  · omega
  rcases W2 with q | ⟨c1, c2, c3⟩
  · omega
  have m3 := H.s.mono y v2 w c1 a2 g1
  have m4 := H.s'.mono y v1' w b1 a1 g2
  have A1 : T.pre y < T.pre w ∧ T.pre w ≤ T.lst y := ⟨by omega, g1⟩
  have A2 : T'.pre y < T'.pre w ∧ T'.pre w ≤ T'.lst y := ⟨by omega, g2⟩
  obtain ⟨k1, k2, k3⟩ := H.same A1 A2
  have nk : ¬ K y (T.ch y w) := by
    intro k
    have e := H.ac _ _ (hl y ⟨A1, A2, k⟩) hdy
    rw [e] at hxy
    exact nud (hux.tail hxy)
  obtain ⟨e1, -⟩ := H.s.child y w A1.1 A1.2
  obtain ⟨e2, -⟩ := H.s'.child y w A2.1 A2.2
  have hy : y ≠ root := by
    rintro rfl
    have := H.ac x y (.single hxy) (H.s.reach _ _ (H.s.top x).1
      (by have := (H.s.top x).2; have := H.s.le x; omega))
    rw [this] at ndx; exact ndx hdy
  exact H.r.r4 x y _ _ hxy (Or.inl fun q => H.s.under_tree hy q U2) e1 e2 nk (fun h => nk (k1.2 h)) k2 ⟨by omega, by omega⟩

end BDP
