import conjectures.boolean_dimension_planar.ArcB

/-!
**One source.** For every plane map and every digraph on its edges without cycles and with one source,
20 comparisons with a fixed rule decide who reaches whom.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {P : PMap V} {E : V → V → Prop} {root : V} {T : SData V}
  {ent : V → ℕ}

/-- away from the ancestors of `y` the potential says who is under the edge -/
theorem TE.gg_under (D : Dig P E root) (S : TE P E root T ent) {x y z : V} (hE : E x y)
    (h : T.par y ≠ x) (hz : ¬ Reach E z y) :
    gg T (rkk P ent) x y z = ind (Under T (rkk P ent) x y z) := by
  have hy : y ≠ root := by rintro rfl; exact D.noback hE (D.src x)
  have hxy := S.s.dfs x y (Relation.ReflTransGen.single hE)
  have zy : ¬ (T.pre z ≤ T.pre y ∧ T.pre y ≤ T.lst z) := fun q => hz (S.s.reach _ _ q.1 q.2)
  have zx : ¬ (T.pre z ≤ T.pre x ∧ T.pre x ≤ T.lst z) := fun q =>
    hz ((S.s.reach _ _ q.1 q.2).tail hE)
  have nyx : T.pre y ≤ T.pre x → T.lst y < T.pre x := by
    intro q; by_contra q2
    exact D.noback hE (S.s.reach _ _ q (by omega))
  have l1 := S.s.le x
  have l2 := S.s.le y
  have l3 := S.s.le z
  have xne : T.pre x ≠ T.pre y := by
    intro q; rw [S.s.inj _ _ q] at hE; exact D.irr _ hE
  have rx := S.rk_pos D hE
  have ry : 0 < rkk P ent y x := by
    unfold rkk cw
    obtain ⟨p1, -, -⟩ := S.s.par y hy
    have a1 := P.pos_lt _ _ (P.symm _ _ (D.adj _ _ p1))
    have a2 := P.pos_lt _ _ (P.symm _ _ (D.adj _ _ hE))
    have a3 : P.pos y (T.par y) ≠ P.pos y x := fun e =>
      h (P.pos_inj _ _ _ (P.symm _ _ (D.adj _ _ p1)) (P.symm _ _ (D.adj _ _ hE)) e)
    rw [S.e1 y hy]; split_ifs <;> omega
  have lxz := S.s.lam x z
  have lzx := S.s.lam z x
  have lyz := S.s.lam y z
  have lzy := S.s.lam z y
  have lxy := S.s.lam x y
  have hne : An T x z → rkk P ent x (T.ch x z) ≠ rkk P ent x y := by
    intro q e
    obtain ⟨e1, -⟩ := S.s.child x z q.1 q.2
    have := S.s.rkinj _ _ _ e1 hE e
    have h3 := (S.s.par_ch q).2
    rw [this] at h3; exact h h3
  have i0 : ∀ q : Prop, ¬ q → ind q = 0 := fun q hq => by unfold ind; rw [ite_eq_right hq]
  have i1 : ∀ q : Prop, q → ind q = 1 := fun q hq => by unfold ind; rw [ite_eq_left hq]
  unfold gg
  by_cases c1 : T.lst y < T.pre z
  · -- `z` right of `y`
    rw [i1 _ c1, i0 (An T y z ∧ _) (by rintro ⟨⟨q1, q2⟩, -⟩; omega)]
    by_cases c2 : T.lst x < T.pre z
    · rw [i1 _ c2, i0 (An T x z ∧ _) (by rintro ⟨⟨q1, q2⟩, -⟩; omega), i0 (Under _ _ _ _ _)]
      · decide
      · rintro ⟨-, q | ⟨q1, q2, -⟩⟩ <;> omega
    · rw [i0 _ c2]
      by_cases c3 : An T x z
      · have hne := hne c3
        by_cases c4 : rkk P ent x y < rkk P ent x (T.ch x z)
        · rw [i1 _ ⟨c3, rx, c4⟩, i0 (Under _ _ _ _ _)]
          · decide
          · rintro ⟨-, q | ⟨q1, q2, q3⟩⟩
            · have := c3.1; omega
            · omega
        · rw [i0 (An T x z ∧ _) (fun q => c4 q.2.2), i1 (Under _ _ _ _ _)]
          · decide
          · exact ⟨Or.inl c1, Or.inr ⟨c3.1, c3.2, by omega⟩⟩
      · rw [i0 (An T x z ∧ _) (fun q => c3 q.1), i1 (Under _ _ _ _ _)]
        · decide
        · refine ⟨Or.inl c1, Or.inl ?_⟩
          unfold An at c3; omega
  · rw [i0 _ c1]
    by_cases c3 : An T y z
    · have q1 := c3.1
      have q2 := c3.2
      by_cases c5 : T.pre x < T.pre y
      · -- `x` above `y`
        have lx := lxy c5.le hxy
        have ax : An T x z := ⟨by omega, by omega⟩
        have hyx : T.ch x z = T.ch x y :=
          (S.s.ch_eq (x := x) (d := y) (w := z) c5 q1.le q2 ax.2).symm
        have hh : rkk P ent x (T.ch x z) ≤ rkk P ent x y := by
          rw [hyx]; exact S.s.first x y y c5 hxy hE Relation.ReflTransGen.refl
        have hne := hne ax
        rw [i0 (T.lst x < _) (by omega), i0 (An T x z ∧ _) (by rintro ⟨-, -, q⟩; omega)]
        simp only [zero_add]
        refine ind_congr ⟨fun q => ⟨Or.inr ⟨q1, q2, q.2.2⟩, Or.inr ⟨ax.1, ax.2, by omega⟩⟩, ?_⟩
        rintro ⟨q | q, -⟩
        · omega
        · exact ⟨c3, ry, q.2.2⟩
      · have := nyx (by omega)
        have := lyz q1.le q2
        rw [i0 (T.lst x < _) (by omega), i0 (An T x z ∧ _) (by rintro ⟨⟨q, -⟩, -⟩; omega)]
        simp only [zero_add]
        refine ind_congr ⟨fun q => ⟨Or.inr ⟨q1, q2, q.2.2⟩, Or.inl (by omega)⟩, ?_⟩
        rintro ⟨q | q, -⟩
        · omega
        · exact ⟨c3, ry, q.2.2⟩
    · rw [i0 (An T y z ∧ _) (fun q => c3 q.1), i0 (Under _ _ _ _ _)]
      · have c6 : T.pre z < T.pre y := by unfold An at c3; omega
        have c7 : T.lst z < T.pre y := by omega
        rw [i0 (T.lst x < _) (by omega), i0 (An T x z ∧ _)]
        · decide
        · rintro ⟨⟨q1, q2⟩, -, q3⟩
          have m := S.s.mono x z y q1 c6.le hxy
          have := S.s.first x y y (by omega) hxy hE Relation.ReflTransGen.refl
          omega
      · rintro ⟨q | ⟨q1, q2, -⟩, -⟩
        · exact c1 q
        · exact c3 ⟨q1, q2⟩

theorem TE.arc (D : Dig P E root) (S : TE P E root T ent) {x y : V} (hE : E x y) {u z : V}
    (huz : Reach E u z) (hu : ¬ Reach E u y) :
    Under T (rkk P ent) x y u ↔ Under T (rkk P ent) x y z := by
  have hy : y ≠ root := by rintro rfl; exact D.noback hE (D.src x)
  by_cases h : T.par y = x
  · exact iff_of_false (S.s.under_tree hy h) (S.s.under_tree hy h)
  have h2 : ∀ v c, ¬ P.adj v c → clw T root x y v c = 0 := by
    intro v c hv
    by_contra q
    rcases (clw_edge S.s hE q).1 with r | r
    · exact hv (D.adj _ _ r)
    · exact hv (P.symm _ _ (D.adj _ _ r))
  have h3 := clw_even S.s x y
  obtain ⟨base, hb⟩ := P.planar (clw T root x y) (clw_symm x y) h2 h3
  have main : ∀ n z, T.pre z = n → fst' P ent (clw T root x y) base z =
      base root + gg T (rkk P ent) x y z := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro z hn
      by_cases hz : z = root
      · subst hz
        have h4 : gg T (rkk P ent) x y z = 0 := by
          have a1 := S.s.top x
          have a2 := S.s.top y
          have a3 := S.s.le x
          have a4 := S.s.le y
          unfold gg An ind
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
          simp
        rw [h4, add_zero]
        unfold fst'
        rw [Finset.sum_eq_zero, add_zero]
        intro c _
        by_cases hc : P.adj z c
        · have := P.pos_lt _ _ hc
          rw [S.e0, ite_eq_right (by omega)]
        · rw [h2 z c hc]; simp
      · rw [S.fst_step D h2 h3 hb hz, S.gg_step D hz x y,
          ih _ (by have := (S.s.par z hz).2.1; omega) (T.par z) rfl]
        ring
  have out : ∀ z, ¬ Reach E z y → ∀ c, clw T root x y z c = 0 := by
    intro z hz c
    by_contra q
    exact hz (clw_edge S.s hE q).2
  have f0 : ∀ z, ¬ Reach E z y → base z = base root + ind (Under T (rkk P ent) x y z) := by
    intro z hz
    rw [← S.gg_under D hE h hz, ← main _ z rfl]
    unfold fst'
    rw [Finset.sum_eq_zero, add_zero]
    intro c _; rw [out z hz]; simp
  have f1 : base u = base z ∧ ¬ Reach E z y := by
    induction huz with
    | refl => exact ⟨rfl, hu⟩
    | @tail b c _ h5 ih =>
      have h6 : ¬ Reach E c y := fun q => ih.2 (Relation.ReflTransGen.head h5 q)
      refine ⟨ih.1.trans ?_, h6⟩
      have := hb b c (D.adj _ _ h5)
      simpa [out _ ih.2, out _ h6] using this
  have h7 := f1.1
  rw [f0 u hu, f0 z f1.2] at h7
  have h8 := add_left_cancel h7
  unfold ind at h8
  by_cases a : Under T (rkk P ent) x y u
  · by_cases b : Under T (rkk P ent) x y z
    · exact iff_of_true a b
    · rw [ite_eq_left a, ite_eq_right b] at h8; exact absurd h8 (by decide)
  · by_cases b : Under T (rkk P ent) x y z
    · rw [ite_eq_right a, ite_eq_left b] at h8; exact absurd h8 (by decide)
    · exact iff_of_false a b

theorem TE.stree (D : Dig P E root) (S : TE P E root T ent) : STree E (rkk P ent) root T :=
  { S.s with arc := fun _ _ hE _ _ h1 h2 => S.arc D hE h1 h2 }

/-! ### rotations: arithmetic of positions -/

theorem cw_k {M e f o : ℕ} (h1 : e < M) (h2 : f < M) (h3 : o < M) (h : e ≠ f) (ho : o ≠ e)
    (ho' : o ≠ f) : cw M e f < cw M e o ↔ cw M (M - f) (M - e) < cw M (M - f) (M - o) := by
  unfold cw; split_ifs <;> omega

theorem cw_2 {M e f o p : ℕ} (h1 : e < M) (h2 : f < M) (h3 : o < M) (h4 : p < M)
    (ho : o ≠ e) (ho' : o ≠ f) (hp : p ≠ e) (hp' : p ≠ f) (k : ¬ cw M e f < cw M e o)
    (k' : cw M e f < cw M e p) : cw M e o < cw M e p ∧ cw M (M - f) (M - o) < cw M (M - f) (M - p) := by
  unfold cw at *; constructor <;> (split_ifs at * <;> omega)

theorem cw_3 {M e f o p : ℕ} (h1 : e < M) (h2 : f < M) (h3 : o < M) (h4 : p < M)
    (ho : o ≠ e) (ho' : o ≠ f) (hp : p ≠ e) (hp' : p ≠ f)
    (k : cw M e f < cw M e o ↔ cw M e f < cw M e p) :
    cw M e o < cw M e p ↔ cw M (M - f) (M - p) < cw M (M - f) (M - o) := by
  unfold cw at *; split_ifs at * <;> omega

theorem cw_4 {M e f o p x : ℕ} (h1 : e < M) (h2 : f < M) (h3 : o < M) (h4 : p < M) (h5 : x < M)
    (ho : o ≠ e) (ho' : o ≠ f) (hp : p ≠ e) (hp' : p ≠ f) (hx : o ≠ x) (hx' : p ≠ x) (hh : x ≠ e ∨ x ≠ f)
    (k : e ≠ f → ¬ cw M e f < cw M e o) (k' : e ≠ f → ¬ cw M e f < cw M e p)
    (hle : cw M e o ≤ cw M e p) (q1 : cw M e x < cw M e o) :
    ¬ cw M (M - f) (M - x) < cw M (M - f) (M - p) := by
  by_cases h : e = f
  · subst h; clear k k'; unfold cw at *; split_ifs at * <;> omega
  · have k := k h; have k' := k' h
    unfold cw at *; split_ifs at * <;> omega

theorem Dig.mirror (D : Dig P E root) : Dig P.mirror E root := ⟨D.adj, D.irr, D.ac, D.src⟩

theorem rot (D : Dig P E root) {T' : SData V} {ent' : V → ℕ} (S : TE P E root T ent)
    (S' : TE P.mirror E root T' ent') : Rot E (rkk P ent) (rkk P.mirror ent') root T T'
      (fun y o => y ≠ root ∧ T.par y ≠ T'.par y ∧ rkk P ent y (T'.par y) < rkk P ent y o) := by
  have nr : ∀ x y, E x y → y ≠ root := by rintro x y hE rfl; exact D.noback hE (D.src x)
  have hp : ∀ y, y ≠ root → (0 < P.pos y (T.par y) ∧ P.pos y (T.par y) < P.M) ∧
      (0 < P.pos y (T'.par y) ∧ P.pos y (T'.par y) < P.M) ∧
      (P.pos y (T.par y) = P.pos y (T'.par y) → T.par y = T'.par y) ∧
      ent y = P.pos y (T.par y) ∧ ent' y = P.M - P.pos y (T'.par y) := by
    intro y hy
    have a1 := P.symm _ _ (D.adj _ _ (S.s.par y hy).1)
    have a2 := P.symm _ _ (D.adj _ _ (S'.s.par y hy).1)
    exact ⟨P.pos_lt _ _ a1, P.pos_lt _ _ a2, P.pos_inj _ _ _ a1 a2, S.e1 y hy, S'.e1 y hy⟩
  have ho : ∀ y o, E y o → (0 < P.pos y o ∧ P.pos y o < P.M) ∧
      (∀ x, E x y → P.pos y o ≠ P.pos y x) := by
    intro y o h
    refine ⟨P.pos_lt _ _ (D.adj _ _ h), fun x hx e => ?_⟩
    have := P.pos_inj _ _ _ (D.adj _ _ h) (P.symm _ _ (D.adj _ _ hx)) e
    rw [this] at h; exact D.noback hx (Relation.ReflTransGen.single h)
  have hpr : ∀ y, y ≠ root → E (T.par y) y ∧ E (T'.par y) y := fun y hy =>
    ⟨(S.s.par y hy).1, (S'.s.par y hy).1⟩
  have rk0 : ∀ c, rkk P ent root c = P.pos root c := by
    intro c; unfold rkk cw; rw [S.e0]; simp
  have rk0' : ∀ c, rkk P.mirror ent' root c = P.M - P.pos root c := by
    intro c; unfold rkk cw; rw [S'.e0]; simp; rfl
  have rk1' : ∀ y c, rkk P.mirror ent' y c = cw P.M (ent' y) (P.M - P.pos y c) := fun _ _ => rfl
  refine ⟨fun y o _ => Iff.rfl, ?_, ?_, ?_, ?_⟩
  · intro y o h
    by_cases hy : y = root
    · simp [hy]
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6, b7⟩ := hp y hy
    obtain ⟨⟨c1, c2⟩, c3⟩ := ho y o h
    have c4 := c3 _ (hpr y hy).1
    have c5 := c3 _ (hpr y hy).2
    have : T.par y ≠ T'.par y → (rkk P ent y (T'.par y) < rkk P ent y o ↔
        rkk P.mirror ent' y (T.par y) < rkk P.mirror ent' y o) := by
      intro hne
      rw [rk1', rk1', b7]; unfold rkk; rw [b6]
      exact cw_k b2 b4 c2 (fun e => hne (b5 e)) c4 c5
    constructor
    · rintro ⟨q1, q2, q3⟩; exact ⟨q1, q2, (this q2).1 q3⟩
    · rintro ⟨q1, q2, q3⟩; exact ⟨q1, q2, (this q2).2 q3⟩
  · rintro y o o' h h' k ⟨hy, hne, k'⟩
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6, b7⟩ := hp y hy
    obtain ⟨⟨c1, c2⟩, c3⟩ := ho y o h
    obtain ⟨⟨d1, d2⟩, d3⟩ := ho y o' h'
    have c4 := c3 _ (hpr y hy).1
    have c5 := c3 _ (hpr y hy).2
    have d4 := d3 _ (hpr y hy).1
    have d5 := d3 _ (hpr y hy).2
    have k2 : ¬ rkk P ent y (T'.par y) < rkk P ent y o := fun q => k ⟨hy, hne, q⟩
    rw [rk1', rk1', b7]
    unfold rkk at *
    rw [b6] at k2 k' ⊢
    exact cw_2 b2 b4 c2 d2 c4 c5 d4 d5 k2 k'
  · intro y o o' h h' k
    obtain ⟨⟨c1, c2⟩, c3⟩ := ho y o h
    obtain ⟨⟨d1, d2⟩, d3⟩ := ho y o' h'
    by_cases hy : y = root
    · subst hy; rw [rk0, rk0, rk0', rk0']; omega
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6, b7⟩ := hp y hy
    have c4 := c3 _ (hpr y hy).1
    have c5 := c3 _ (hpr y hy).2
    have d4 := d3 _ (hpr y hy).1
    have d5 := d3 _ (hpr y hy).2
    rw [rk1', rk1', b7]
    have k2 : T.par y ≠ T'.par y → (rkk P ent y (T'.par y) < rkk P ent y o ↔
        rkk P ent y (T'.par y) < rkk P ent y o') := fun hne =>
      ⟨fun q => (k.1 ⟨hy, hne, q⟩).2.2, fun q => (k.2 ⟨hy, hne, q⟩).2.2⟩
    unfold rkk at *
    rw [b6] at k2 ⊢
    apply cw_3 b2 b4 c2 d2 c4 c5 d4 d5
    by_cases hne : T.par y = T'.par y
    · rw [hne] at c4 d4 b2 ⊢
      unfold cw; split_ifs <;> omega
    · exact k2 hne
  · rintro x y o o' hx hpar h h' k k' hle ⟨q1, q2⟩
    have hy := nr _ _ hx
    obtain ⟨⟨c1, c2⟩, c3⟩ := ho y o h
    obtain ⟨⟨d1, d2⟩, d3⟩ := ho y o' h'
    obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6, b7⟩ := hp y hy
    have c4 := c3 _ (hpr y hy).1
    have c5 := c3 _ (hpr y hy).2
    have d4 := d3 _ (hpr y hy).1
    have d5 := d3 _ (hpr y hy).2
    have c6 := c3 _ hx
    have d6 := d3 _ hx
    have x1 := P.pos_lt _ _ (P.symm _ _ (D.adj _ _ hx))
    rw [rk1', rk1', b7] at q2
    have k1 : T.par y ≠ T'.par y → ¬ rkk P ent y (T'.par y) < rkk P ent y o := fun hne q =>
      k ⟨hy, hne, q⟩
    have k2 : T.par y ≠ T'.par y → ¬ rkk P ent y (T'.par y) < rkk P ent y o' := fun hne q =>
      k' ⟨hy, hne, q⟩
    unfold rkk at *
    rw [b6] at k1 k2 hle q1
    exact cw_4 b2 b4 c2 d2 x1.2 c4 c5 d4 d5 c6 d6
      (hpar.imp (fun q e => q (P.pos_inj _ _ _ (P.symm _ _ (D.adj _ _ (hpr y hy).1))
          (P.symm _ _ (D.adj _ _ hx)) e.symm))
        (fun q e => q (P.pos_inj _ _ _ (P.symm _ _ (D.adj _ _ (hpr y hy).2))
          (P.symm _ _ (D.adj _ _ hx)) e.symm)))
      (fun e => k1 fun e' => e (by rw [e']))
      (fun e => k2 fun e' => e (by rw [e'])) hle q1 q2

/-- **One source** (Blake, Micek and Trotter; here with our own proof). -/
theorem one_source (P : PMap V) {E : V → V → Prop} {root : V} (D : Dig P E root) :
    Rep 20 Phi (Reach E) := by
  obtain ⟨T, ent, a1, a2, a3⟩ := D.tree
  obtain ⟨T', ent', b1, b2, b3⟩ := D.mirror.tree
  have S : TE P E root T ent := ⟨a1, a2, a3⟩
  have S' : TE P.mirror E root T' ent' := ⟨b1, b2, b3⟩
  have H : Two E (rkk P ent) (rkk P.mirror ent') root T T' _ :=
    ⟨D.ac, S.stree D, S'.stree D.mirror, rot D S S'⟩
  exact H.rep

end BDP
