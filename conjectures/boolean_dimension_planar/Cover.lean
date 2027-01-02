import conjectures.boolean_dimension_planar.Mid

/-!
PROOF.md, C5, "Cover": the ports that reach `x` are those that reach `D(x)` and those that
enter `x` from the right or from the left.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {P P' : PMap V} {E : V → V → Prop} {root : V} {T T' : SData V}
  {ent ent' : V → ℕ} {K : V → V → Prop}

/-- the closed walk root, `x`, `y`, root -/
theorem TE.loop (D : Dig P E root) (S : TE P E root T ent) {x y : V} (hE : E x y) :
    ∃ fs : V → ZMod 2, (∀ v c, clw T root x y v c = clw T root x y c v) ∧
      (∀ v c, P.adj v c → ca P ent (clw T root x y) fs v c + clw T root x y v c =
        ca P ent (clw T root x y) fs c v) ∧
      ∀ z, fs z = fs root + gg T (rkk P ent) x y z := by
  have h2 : ∀ v c, ¬ P.adj v c → clw T root x y v c = 0 := by
    intro v c hv
    by_contra q
    rcases (clw_edge S.s hE q).1 with r | r
    · exact hv (D.adj _ _ r)
    · exact hv (P.symm _ _ (D.adj _ _ r))
  have hP : Pc P (clw T root x y) root root :=
    ⟨clw_symm x y, h2, fun v => by rw [clw_even S.s x y, two0]⟩
  obtain ⟨fs, hf⟩ := hP.col D S
  refine ⟨fs, clw_symm x y, hf, fun z => ?_⟩
  have g0 : gg T (rkk P ent) x y root = 0 := by
    have a1 := S.s.top x
    have a2 := S.s.top y
    have a3 := S.s.le x
    have a4 := S.s.le y
    unfold gg
    rw [ind0 (by omega), ind0 (by omega), ind0, ind0]
    · simp
    · rintro ⟨⟨h, -⟩, -⟩; omega
    · rintro ⟨⟨h, -⟩, -⟩; omega
  rw [S.col_walk D h2 hf (gg T (rkk P ent) x y) z (fun v hv _ _ => S.gg_step D hv x y), g0, add_zero]

/-- at the end of the edge `x → y` the closed walk has colour 0 first, 1 after the edge -/
theorem TE.loop_at (D : Dig P E root) (S : TE P E root T ent) {x y o : V} (hE : E x y)
    (hp : T.par y ≠ x) (h : rkk P ent y x < rkk P ent y o) {fs : V → ZMod 2}
    (hg : ∀ z, fs z = fs root + gg T (rkk P ent) x y z) :
    ca P ent (clw T root x y) fs y o = fs root + 1 := by
  have hy : y ≠ root := by rintro rfl; exact D.noback hE (D.src x)
  have a0 := P.symm _ _ (D.adj _ _ hE)
  have a1 := P.symm _ _ (D.adj _ _ (S.s.par y hy).1)
  have r0 : 0 < rkk P ent y x := by
    have b1 := P.pos_lt _ _ a0
    have b2 := P.pos_lt _ _ a1
    have b3 : P.pos y x ≠ P.pos y (T.par y) := fun e => hp (P.pos_inj _ _ _ a0 a1 e).symm
    have := S.e1 y hy
    unfold rkk cw; split_ifs <;> omega
  have d := S.s.dfs _ _ (Relation.ReflTransGen.single hE)
  have ly := S.s.le y
  have nx : ¬ AE T y x := fun q => D.noback hE (S.s.reach _ _ q.1 q.2)
  have g : gg T (rkk P ent) x y y = 0 := by
    unfold gg
    rw [ind0 (by omega), ind0 (by omega), ind0, ind0]
    · simp
    · rintro ⟨⟨h, -⟩, -⟩; omega
    · rintro ⟨h1, -, h2⟩
      have := S.s.first x y y h1.1 h1.2 hE Relation.ReflTransGen.refl; omega
  unfold ca
  rw [hg y, g, add_zero, sum_clw S.s x y y (fun d => 0 < rkk P ent y d ∧ rkk P ent y d ≤ rkk P ent y o)]
  have k : ∀ q : Prop, ind (y ≠ root ∧ (0 < rkk P ent y (T.par y) ∧
      rkk P ent y (T.par y) ≤ rkk P ent y o) ∧ q) = 0 := by
    intro q; apply ind0; rintro ⟨h1, h2, -⟩; rw [S.rk_par h1] at h2; omega
  have hne : y ≠ x := by rintro rfl; exact D.irr _ hE
  rw [k, k, ind0 (p := An T y x ∧ _) (fun q => nx ⟨q.1.1.le, q.1.2⟩),
    ind0 (p := An T y y ∧ _) (fun q => by have := q.1.1; omega),
    ind0 (p := y = x ∧ _) (fun q => hne q.1), ind1 (p := y = y ∧ _) ⟨rfl, r0, h.le⟩]
  simp

theorem Wf_congr {rk : V → V → ℕ} (S : STree0 E rk root T) {d x y v : V} (h1 : AE T d x)
    (h2 : AE T d y) (hv : ¬ AE T d v) (c : V) : Wf T root x v c = Wf T root y v c := by
  have h3 := S.le d
  have up : ∀ a, AE T a d → (AE T a x ↔ AE T a y) := fun a h =>
    iff_of_true (S.ae_trans h h1) (S.ae_trans h h2)
  have cmp : ∀ a, (AE T a x ∨ AE T a y) → AE T a d ∨ AE T d a := by
    intro a h
    rcases h with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rcases Nat.le_total (T.pre a) (T.pre d) with r | r
      · exact Or.inl ⟨r, by omega⟩
      · exact Or.inr ⟨r, by omega⟩
    · rcases Nat.le_total (T.pre a) (T.pre d) with r | r
      · exact Or.inl ⟨r, by omega⟩
      · exact Or.inr ⟨r, by omega⟩
  have same : ∀ a, ¬ (AE T d a ∧ a ≠ d) → (AE T a x ↔ AE T a y) := by
    intro a h
    by_cases q : AE T a x ∨ AE T a y
    · rcases cmp a q with r | r
      · exact up a r
      · by_cases e : a = d
        · rw [e]; exact iff_of_true h1 h2
        · exact absurd ⟨r, e⟩ h
    · push Not at q; exact iff_of_false q.1 q.2
  unfold Wf
  congr 1 <;> apply ind_congr <;> unfold onw
  · constructor
    all_goals
      rintro ⟨q1, q2, q3⟩
      have hh : ¬ (AE T d c ∧ c ≠ d) := by
        rintro ⟨r1, r2⟩
        have r3 : T.pre d ≠ T.pre c := fun e => r2 (S.inj _ _ e).symm
        have := S.par_max q1 (by have := r1.1; omega) r1.2
        rw [q2] at this; exact hv this
      exact ⟨q1, q2, by first | exact (same c hh).1 q3 | exact (same c hh).2 q3⟩
  · have hh : ¬ (AE T d v ∧ v ≠ d) := fun q => hv q.1
    have := same v hh
    constructor
    · rintro ⟨q1, q2, q3⟩; exact ⟨q1, q2, this.1 q3⟩
    · rintro ⟨q1, q2, q3⟩; exact ⟨q1, q2, this.2 q3⟩

/-- (a): an edge into `y` after another entry `f` -/
theorem TE.inner (D : Dig P E root) (S : TE P E root T ent) {d f p y : V} (h1 : E f y) (h2 : E p y)
    (hp : T.par y ≠ f) (h3 : rkk P ent y f < rkk P ent y p) (hd : d ≠ root) (hy : AE T d y)
    (hne : d ≠ y) (hf : Reach E d f) : Reach E d p := by
  by_contra hdp
  have af := S.s.btw D.ac hy hf (Relation.ReflTransGen.single h1)
  obtain ⟨fs, g1, g2, g3⟩ := S.loop D h1
  have o : ∀ v, ¬ Reach E d v → ∀ c, clw T root f y v c = 0 := by
    intro v hv c
    have e1 : v ≠ f := by rintro rfl; exact hv hf
    have e2 : v ≠ y := by rintro rfl; exact hv (S.s.reach _ _ hy.1 hy.2)
    have := Wf_congr S.s af hy (fun q => hv (S.s.reach _ _ q.1 q.2)) c
    unfold Wf at this
    unfold clw
    rw [this, two0, ind0 (fun q => e1 q.1), ind0 (fun q => e2 q.1)]; simp
  have e1 := col_path D g2 (D.src p) (fun v _ r => o v (fun q => hdp (q.trans r)))
  have e2 := col_into g1 g2 (D.adj _ _ h2) (o p hdp)
  rw [S.loop_at D h1 hp h3 g3, ← e1] at e2
  have : fs root + 1 = fs root + 0 := by rw [e2, add_zero]
  exact absurd (add_left_cancel this) (by decide)

/-- (c): `x` comes before `y` -/
theorem TE.outer (D : Dig P E root) (S : TE P E root T ent) {p y o x : V} (h1 : E p y) (h2 : E y o)
    (h3 : Reach E o x) (hx : T.lst x < T.pre y) (hp : T.par y ≠ p)
    (h : rkk P ent y p < rkk P ent y o) : False := by
  obtain ⟨fs, g1, g2, g3⟩ := S.loop D h1
  have yx : Reach E y x := Relation.ReflTransGen.head h2 h3
  have px : Reach E p x := Relation.ReflTransGen.head h1 yx
  have o' : ∀ v, Reach E o v → ∀ c, clw T root p y v c = 0 := by
    intro v hv c
    by_contra q
    exact D.noback h2 (hv.trans (clw_edge S.s h1 q).2)
  have e1 := col_path D g2 h3 (fun v r _ => o' v r)
  have e2 := col_into g1 g2 (P.symm _ _ (D.adj _ _ h2)) (o' o Relation.ReflTransGen.refl)
  rw [S.loop_at D h1 hp h g3, e1, g3 x] at e2
  have lx := S.s.le x
  have d1 := S.s.dfs _ _ yx
  have d2 := S.s.dfs _ _ px
  have : gg T (rkk P ent) p y x = 0 := by
    unfold gg
    rw [ind0 (by omega), ind0 (by omega), ind0, ind0]
    · simp
    · rintro ⟨⟨h, -⟩, -⟩; omega
    · rintro ⟨h4, -, h5⟩
      have := S.s.first p x y h4.1 h4.2 h1 yx; omega
  rw [this] at e2
  exact absurd (add_left_cancel e2) (by decide)

/-- (b): between the two edges by which the trees leave `y` no edge comes in -/
theorem Mp.between (M : Mp P P' E root T T' ent ent' K) {x y p : V} (h : An T y x) (h' : An T' y x)
    (hp : E p y) (h1 : rkk P ent y (T.ch y x) < rkk P ent y p)
    (h2 : rkk P ent y p < rkk P ent y (T'.ch y x)) : False := by
  have S := M.S.s
  have S' := M.S'.s
  have D := M.D
  have hy : y ≠ root := by rintro rfl; exact D.noback hp (D.src _)
  have hP := ((Pc.way D S x).add (Pc.way D S' x).rev).add ((Pc.way D S' y).add (Pc.way D S y).rev)
  obtain ⟨fs, hf⟩ := hP.col D M.S
  set F : V → V → ZMod 2 := fun v d => Wf T root x v d + Wf T' root x v d +
    (Wf T' root y v d + Wf T root y v d) with hF
  replace hf : ∀ v c, P.adj v c → ca P ent F fs v c + F v c = ca P ent F fs c v := hf
  replace hP : Pc P F root root := hP
  have o : ∀ v, ¬ Reach E y v → ∀ c, F v c = 0 := by
    intro v hv c
    have e1 := Wf_congr S (d := y) (x := x) (y := y) ⟨h.1.le, h.2⟩ ⟨le_rfl, S.le y⟩
      (fun q => hv (S.reach _ _ q.1 q.2)) c
    have e2 := Wf_congr S' (d := y) (x := x) (y := y) ⟨h'.1.le, h'.2⟩ ⟨le_rfl, S'.le y⟩
      (fun q => hv (S'.reach _ _ q.1 q.2)) c
    simp only [hF]
    rw [e1, e2]
    linear_combination two0 (Wf T root y v c) + two0 (Wf T' root y v c)
  have up : ∀ v, E v y → fs v = fs root := fun v hv =>
    (col_path D hf (D.src v) (fun w _ r => o w (fun q => D.noback hv (q.trans r)))).symm
  have e1 : fs y = fs root := by
    obtain ⟨q1, -, -⟩ := S.par y hy
    rw [M.S.col_step D hP.supp hf hy, up _ q1, Finset.sum_eq_zero, add_zero]
    intro d _; rw [o _ (D.noback q1)]; simp
  have e2 := col_into hP.symm hf (D.adj _ _ hp) (o p (D.noback hp))
  rw [up p hp, ← e1] at e2
  have r1 := M.S.rk_pos D (S.child _ _ h.1 h.2).1
  have e3 : ca P ent F fs y p = fs y + 1 := by
    unfold ca
    congr 1
    simp only [hF]
    rw [sum_if_add, sum_if_add, sum_if_add, sum_Wf S, sum_Wf S', sum_Wf S', sum_Wf S,
      ind1 (p := An T y x ∧ _) ⟨h, r1, h1.le⟩,
      ind0 (p := An T' y x ∧ _) (fun q => by have := q.2.2; omega),
      ind0 (p := An T' y y ∧ _) (fun q => lt_irrefl _ q.1.1),
      ind0 (p := An T y y ∧ _) (fun q => lt_irrefl _ q.1.1)]
    have k : ∀ q : Prop, ind (y ≠ root ∧ (0 < rkk P ent y (T.par y) ∧
        rkk P ent y (T.par y) ≤ rkk P ent y p) ∧ q) = 0 := by
      intro q; apply ind0; rintro ⟨h1, h2, -⟩; rw [M.S.rk_par h1] at h2; omega
    rw [k, k]
    have : ind (y ≠ root ∧ (0 < rkk P ent y (T'.par y) ∧ rkk P ent y (T'.par y) ≤ rkk P ent y p) ∧
        T'.pre y ≤ T'.pre x ∧ T'.pre x ≤ T'.lst y) = ind (y ≠ root ∧ (0 < rkk P ent y (T'.par y) ∧
        rkk P ent y (T'.par y) ≤ rkk P ent y p) ∧ T'.pre y ≤ T'.pre y ∧ T'.pre y ≤ T'.lst y) := by
      apply ind_congr
      have := S'.le y
      have a := h'.1
      have b := h'.2
      exact ⟨fun q => ⟨q.1, q.2.1, le_rfl, this⟩, fun q => ⟨q.1, q.2.1, a.le, b⟩⟩
    rw [this]
    linear_combination two0 (ind (y ≠ root ∧ (0 < rkk P ent y (T'.par y) ∧
        rkk P ent y (T'.par y) ≤ rkk P ent y p) ∧ T'.pre y ≤ T'.pre y ∧ T'.pre y ≤ T'.lst y))
  rw [e3] at e2
  have : fs y + 1 = fs y + 0 := by rw [e2, add_zero]
  exact absurd (add_left_cancel this) (by decide)

/-- **Cover** -/
theorem Mp.cover (M : Mp P P' E root T T' ent ent' K)
    (inn : ∀ p y o, y ≠ root → E p y → E y o → rkk P ent y o < rkk P ent y p →
      rkk P' ent' y o < rkk P' ent' y p →
      T.par y ≠ T'.par y ∧ rkk P ent y (T'.par y) < rkk P ent y p)
    {d x e : V} (hx : IsD T T' root d x) (he : E root e) :
    Reach E e x ↔ Reach E e d ∨ Bs E root T (rkk P ent) d x e ∨ Bs E root T' (rkk P' ent') d x e := by
  constructor
  swap
  · rintro (h | h | h)
    · exact h.trans (M.S.s.reach _ _ hx.2.1.1 hx.2.1.2)
    · exact h.reach M
    · exact h.reach M.symm
  intro ex
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  have dx := M.S.s.reach _ _ hx.2.1.1 hx.2.1.2
  have ned : ¬ Reach E d e := by
    intro q
    exact hx.1 (M.pt_up he q (by rintro rfl; exact n1 Relation.ReflTransGen.refl))
  obtain ⟨p, y, h1, h2, h3, h4, h5⟩ := first_edge (P := fun v => Reach E d v) ex ned dx
  have hy : y ≠ root := M.port_ne he (h1.tail h2)
  have hdy : d ≠ y := by rintro rfl; exact n1 (h1.tail h2)
  have b1 := M.S.s.btw M.D.ac hx.2.1 h5 h3
  have b2 := M.S'.s.btw M.D.ac hx.2.2.1 h5 h3
  have c1 : An T d y := ⟨lt_of_le_of_ne b1.1 fun k => hdy (M.S.s.inj _ _ k), b1.2⟩
  have c2 : An T' d y := ⟨lt_of_le_of_ne b2.1 fun k => hdy (M.S'.s.inj _ _ k), b2.2⟩
  have g1 := M.S.s.par_max hy c1.1 c1.2
  have g2 := M.S'.s.par_max hy c2.1 c2.2
  have p1 : T.par y ≠ p := by rintro rfl; exact h4 (M.S.s.reach _ _ g1.1 g1.2)
  have p2 : T'.par y ≠ p := by rintro rfl; exact h4 (M.S'.s.reach _ _ g2.1 g2.2)
  -- an inner edge is impossible
  have fin : ∀ o, E y o → rkk P ent y o < rkk P ent y p → rkk P' ent' y o < rkk P' ent' y p → False := by
    intro o h r r'
    obtain ⟨s1, s2⟩ := inn p y o hy h2 h r r'
    exact h4 (M.S.inner M.D (M.S'.s.par y hy).1 h2 s1 s2 hx.1 b1 hdy (M.S'.s.reach _ _ g2.1 g2.2))
  by_cases hyx : y = x
  · subst hyx
    exact n2 ⟨he, n1, p, y, h2, h4, ⟨le_rfl, M.S.s.le y⟩, c1.1, Or.inl rfl, h1⟩
  -- the first edge of the way from `y` to `x`
  obtain ⟨o, o1, o2⟩ : ∃ o, E y o ∧ Reach E o x := by
    rcases Relation.ReflTransGen.cases_head h3 with r | r
    · exact absurd r hyx
    · exact r
  have acy : ∀ {o}, E y o → rkk P ent y o ≠ rkk P ent y p := by
    intro o h e
    have q1 := P.pos_lt _ _ (P.symm _ _ (M.D.adj _ _ h2))
    have q2 := P.pos_lt _ _ (M.D.adj _ _ h)
    have := P.pos_inj _ _ _ (M.D.adj _ _ h) (P.symm _ _ (M.D.adj _ _ h2))
      (cw_inj (M.S.ent_lt M.D (M.D.adj _ _ h)) q2.2 q1.2 e)
    subst this; exact M.D.noback h2 (Relation.ReflTransGen.single h)
  have acy' : ∀ {o}, E y o → rkk P' ent' y o ≠ rkk P' ent' y p := by
    intro o h e
    have q1 := P'.pos_lt _ _ (P'.symm _ _ (M.D'.adj _ _ h2))
    have q2 := P'.pos_lt _ _ (M.D'.adj _ _ h)
    have := P'.pos_inj _ _ _ (M.D'.adj _ _ h) (P'.symm _ _ (M.D'.adj _ _ h2))
      (cw_inj (M.S'.ent_lt M.D' (M.D'.adj _ _ h)) q2.2 q1.2 e)
    subst this; exact M.D.noback h2 (Relation.ReflTransGen.single h)
  have dy := M.S.s.dfs _ _ h3
  have dy' := M.S'.s.dfs _ _ h3
  have off : ¬ AE T y x → ∀ o, E y o → Reach E o x → rkk P ent y o < rkk P ent y p := by
    intro q o o1 o2
    by_contra k
    refine M.S.outer M.D h2 o1 o2 ?_ p1 (lt_of_le_of_ne (by omega) (acy o1).symm)
    by_contra k2
    have k3 : T.pre x < T.pre y := by by_contra k3; exact q ⟨by omega, dy⟩
    exact hyx (M.D.ac _ _ h3 (M.S.s.reach _ _ k3.le (by omega)))
  have off' : ¬ AE T' y x → ∀ o, E y o → Reach E o x → rkk P' ent' y o < rkk P' ent' y p := by
    intro q o o1 o2
    by_contra k
    refine M.S'.outer M.D' h2 o1 o2 ?_ p2 (lt_of_le_of_ne (by omega) (acy' o1).symm)
    by_contra k2
    have k3 : T'.pre x < T'.pre y := by by_contra k3; exact q ⟨by omega, dy'⟩
    exact hyx (M.D.ac _ _ h3 (M.S'.s.reach _ _ k3.le (by omega)))
  have on : AE T y x → An T y x ∧ rkk P ent y (T.ch y x) < rkk P ent y p := by
    intro q
    have a : An T y x := ⟨lt_of_le_of_ne q.1 fun k => hyx (M.S.s.inj _ _ k), q.2⟩
    refine ⟨a, ?_⟩
    by_contra k
    have := acy (M.S.s.child _ _ a.1 a.2).1
    exact n2 ⟨he, n1, p, y, h2, h4, q, c1.1, Or.inr (by omega), h1⟩
  have on' : AE T' y x → An T' y x ∧ rkk P' ent' y (T'.ch y x) < rkk P' ent' y p := by
    intro q
    have a : An T' y x := ⟨lt_of_le_of_ne q.1 fun k => hyx (M.S'.s.inj _ _ k), q.2⟩
    refine ⟨a, ?_⟩
    by_contra k
    have := acy' (M.S'.s.child _ _ a.1 a.2).1
    exact n3 ⟨he, n1, p, y, h2, h4, q, c2.1, Or.inr (by omega), h1⟩
  by_cases q : AE T y x
  · obtain ⟨a, r⟩ := on q
    obtain ⟨t1, t2, t3, t4⟩ := M.S.s.child _ _ a.1 a.2
    by_cases q' : AE T' y x
    · obtain ⟨a', r'⟩ := on' q'
      obtain ⟨u1, u2, u3, u4⟩ := M.S'.s.child _ _ a'.1 a'.2
      refine fin _ u1 ?_ r'
      by_contra k
      exact M.between a a' h2 r (lt_of_le_of_ne (by omega) (acy u1).symm)
    · exact fin _ t1 r (off' q' _ t1 (M.S.s.reach _ _ t3 t4))
  · by_cases q' : AE T' y x
    · obtain ⟨a', r'⟩ := on' q'
      obtain ⟨u1, u2, u3, u4⟩ := M.S'.s.child _ _ a'.1 a'.2
      exact fin _ u1 (off q _ u1 (M.S'.s.reach _ _ u3 u4)) r'
    · exact fin o o1 (off q o o1 o2) (off' q' o o1 o2)

end BDP
