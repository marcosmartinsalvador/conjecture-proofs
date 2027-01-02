import conjectures.boolean_dimension_planar.Entry

/-!
PROOF.md, C5: the three families of sets of ports and their property (AX).
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {P P' : PMap V} {E : V → V → Prop} {root : V} {T T' : SData V}
  {ent ent' : V → ℕ} {K : V → V → Prop}

/-- ancestor or equal -/
abbrev AE (T : SData V) (a b : V) : Prop := T.pre a ≤ T.pre b ∧ T.pre b ≤ T.lst a

/-- the star map with its two search trees -/
structure Mp (P P' : PMap V) (E : V → V → Prop) (root : V) (T T' : SData V) (ent ent' : V → ℕ)
    (K : V → V → Prop) : Prop where
  D : Dig P E root
  S : TE P E root T ent
  D' : Dig P' E root
  S' : TE P' E root T' ent'
  H : Two E (rkk P ent) (rkk P' ent') root T T' K
  pt : ∀ e v, E root e → E v e → v = root

theorem Mp.symm (M : Mp P P' E root T T' ent ent' K) : Mp P' P E root T' T ent' ent K :=
  ⟨M.D', M.S', M.D, M.S, M.H.symm, M.pt⟩

/-- `d` is the first vertex after the root that lies on both tree paths to `x` -/
def IsD (T T' : SData V) (root d x : V) : Prop :=
  d ≠ root ∧ AE T d x ∧ AE T' d x ∧ ∀ c, c ≠ root → AE T c x → AE T' c x → AE T d c ∧ AE T' d c

theorem IsD.symm {d x : V} (h : IsD T T' root d x) : IsD T' T root d x :=
  ⟨h.1, h.2.2.1, h.2.1, fun c a b e => (h.2.2.2 c a e b).symm⟩

theorem STree0.ae_trans {rk : V → V → ℕ} (S : STree0 E rk root T) {a b c : V} (h : AE T a b)
    (k : AE T b c) : AE T a c := by
  have := S.lam a b h.1 h.2
  exact ⟨by omega, by omega⟩

theorem IsD.self (M : Mp P P' E root T T' ent ent' K) {d x : V} (h : IsD T T' root d x) :
    IsD T T' root d d :=
  ⟨h.1, ⟨le_rfl, M.S.s.le d⟩, ⟨le_rfl, M.S'.s.le d⟩, fun c a b e =>
    h.2.2.2 c a (M.S.s.ae_trans b h.2.1) (M.S'.s.ae_trans e h.2.2.1)⟩

theorem Mp.exD (M : Mp P P' E root T T' ent ent' K) {x : V} (hx : x ≠ root) :
    ∃ d, IsD T T' root d x := by
  have hne : (Finset.univ.filter fun c => c ≠ root ∧ AE T c x ∧ AE T' c x).Nonempty :=
    ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, ⟨le_rfl, M.S.s.le x⟩, ⟨le_rfl, M.S'.s.le x⟩⟩⟩
  obtain ⟨d, hd, hm⟩ := Finset.exists_min_image _ T.pre hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd hm
  obtain ⟨d1, d2, d3⟩ := hd
  refine ⟨d, d1, d2, d3, fun c h1 h2 h3 => ?_⟩
  have h4 := hm c ⟨h1, h2, h3⟩
  have h5 : AE T d c := ⟨h4, by have := h2.1; have := d2.2; omega⟩
  refine ⟨h5, ?_⟩
  by_contra q
  have q1 : T'.pre c ≤ T'.pre d := by
    by_contra q2; exact q ⟨by omega, by have := h3.1; have := d3.2; omega⟩
  have := M.D.ac _ _ (M.S.s.reach _ _ h5.1 h5.2)
    (M.S'.s.reach _ _ q1 (by have := d3.1; have := h3.2; omega))
  subst this; exact q ⟨le_rfl, M.S'.s.le d⟩

theorem STree0.btw {rk : V → V → ℕ} (S : STree0 E rk root T)
    (ac : ∀ a b, Reach E a b → Reach E b a → a = b) {d y x : V} (h : AE T d x)
    (h1 : Reach E d y) (h2 : Reach E y x) : AE T d y := by
  refine ⟨?_, S.dfs _ _ h1⟩
  by_contra q
  have := S.dfs _ _ h2
  have := ac _ _ h1 (S.reach _ _ (by omega) (by have := h.1; omega))
  subst this; exact q le_rfl

theorem Mp.port_ne (M : Mp P P' E root T T' ent ent' K) {e v : V} (h : E root e) (r : Reach E e v) :
    v ≠ root := by
  rintro rfl; exact M.D.noback h r

theorem Mp.pt_up (M : Mp P P' E root T T' ent ent' K) {e d : V} (h : E root e) (r : Reach E d e)
    (hd : ¬ d = e := by assumption) : d = root := by
  rcases Relation.ReflTransGen.cases_tail r with q | ⟨b, h1, h2⟩
  · exact absurd q.symm hd
  · have := M.pt _ _ h h2
    subst this
    by_contra k
    exact k (M.D.ac _ _ h1 (M.D.src _))

theorem Mp.rk_mirror (M : Mp P P' E root T T' ent ent' K) {e f : V} (h : E root e) (k : E root f) :
    rkk P ent root e < rkk P ent root f ↔ rkk P' ent' root f < rkk P' ent' root e := by
  apply M.H.r.r3 _ _ _ h k
  rw [M.H.r.kT _ _ h, M.H.r.kT _ _ k]; simp

theorem STree0.an_root {rk : V → V → ℕ} (S : STree0 E rk root T) {x : V} (h : x ≠ root) :
    An T root x := by
  have t := S.top x
  have := S.le x
  refine ⟨?_, by omega⟩
  rcases Nat.lt_or_ge (T.pre root) (T.pre x) with q | q
  · exact q
  · exact absurd (S.inj _ _ (by omega)) h

/-- **First half of (AX)** -/
theorem Mp.arch (M : Mp P P' E root T T' ent ent' K) {x n p q e z : V} (hp : E root p) (hq : E root q)
    (he : E root e) (hz : E root z) (px : Reach E p x) (qx : Reach E q x) (ex : ¬ Reach E e x)
    (en : Reach E e n) (zn : Reach E z n) (h1 : rkk P ent root p < rkk P ent root e)
    (h2 : rkk P ent root e < rkk P ent root q)
    (h3 : rkk P ent root z < rkk P ent root p ∨ rkk P ent root q < rkk P ent root z) :
    Reach E z x := by
  by_contra zx
  obtain ⟨A, a1, a2⟩ := M.D.pth px
  obtain ⟨B, b1, b2⟩ := M.D.pth qx
  have hP := ((Pc.edge (M.D.adj _ _ hp)).add a1).add ((Pc.edge (M.D.adj _ _ hq)).add b1).rev
  obtain ⟨fs, hf⟩ := hP.col M.D M.S
  set F : V → V → ZMod 2 := fun v d => Ed root p v d + A v d + (Ed root q v d + B v d) with hF
  replace hf : ∀ v c, P.adj v c → ca P ent F fs v c + F v c = ca P ent F fs c v := hf
  replace hP : Pc P F root root := hP
  have off : ∀ v, v ≠ root → ¬ Reach E v x → ∀ d, F v d = 0 := by
    intro v hv hx d
    have e1 : A v d = 0 := by by_contra k; exact hx (a2 v d k).2
    have e2 : B v d = 0 := by by_contra k; exact hx (b2 v d k).2
    simp only [hF]; unfold Ed
    rw [e1, e2, ind0 (fun k => hv k.1), ind0 (by rintro ⟨rfl, -⟩; exact hx px),
      ind0 (fun k => hv k.1), ind0 (by rintro ⟨rfl, -⟩; exact hx qx)]
    simp
  have atr : ∀ d, F root d = ind (root = root ∧ d = p) + ind (root = root ∧ d = q) := by
    intro d
    have e1 : A root d = 0 := by by_contra k; exact M.D.noback hp (a2 _ d k).1
    have e2 : B root d = 0 := by by_contra k; exact M.D.noback hq (b2 _ d k).1
    simp only [hF]; unfold Ed
    rw [e1, e2, ind0 (p := root = p ∧ _) (fun k => M.port_ne hp Relation.ReflTransGen.refl k.1.symm),
      ind0 (p := root = q ∧ _) (fun k => M.port_ne hq Relation.ReflTransGen.refl k.1.symm)]
    ring
  have side : ∀ c, E root c → ¬ Reach E c x → Reach E c n →
      fs n = fs root + (ind (rkk P ent root p < rkk P ent root c) + ind (rkk P ent root q < rkk P ent root c)) := by
    intro c hc cx cn
    have o : ∀ v, Reach E c v → Reach E v n → ∀ d, F v d = 0 := fun v r1 _ =>
      off v (M.port_ne hc r1) (fun k => cx (r1.trans k))
    rw [← col_path M.D hf cn o]
    have e1 := hf root c (M.D.adj _ _ hc)
    have oc := o c Relation.ReflTransGen.refl cn
    have e2 : F root c = 0 := by rw [hP.symm]; exact oc root
    rw [e2, add_zero, ca_free oc] at e1
    rw [← e1]; unfold ca
    congr 1
    have ne : ∀ {r : V}, E root r → Reach E r x → rkk P ent root r ≠ rkk P ent root c := by
      intro r hr rx q
      have := M.S.s.rkinj _ _ _ hr hc q; subst this; exact cx rx
    have n1 := ne hp px
    have n2 := ne hq qx
    have l1 := M.S.rk_pos M.D hp
    have l2 := M.S.rk_pos M.D hq
    have : ∑ d, (if 0 < rkk P ent root d ∧ rkk P ent root d ≤ rkk P ent root c then F root d else 0) =
        ind (root = root ∧ (0 < rkk P ent root p ∧ rkk P ent root p ≤ rkk P ent root c)) +
        ind (root = root ∧ (0 < rkk P ent root q ∧ rkk P ent root q ≤ rkk P ent root c)) := by
      rw [← sum_if_one (fun d => 0 < rkk P ent root d ∧ rkk P ent root d ≤ rkk P ent root c),
        ← sum_if_one (fun d => 0 < rkk P ent root d ∧ rkk P ent root d ≤ rkk P ent root c), ← sum_if_add]
      exact Finset.sum_congr rfl fun d _ => by rw [atr]
    rw [this]
    congr 1 <;> apply ind_congr
    · exact ⟨fun k => by omega, fun k => ⟨rfl, l1, k.le⟩⟩
    · exact ⟨fun k => by omega, fun k => ⟨rfl, l2, k.le⟩⟩
  have s1 := side e he ex en
  have s2 := side z hz zx zn
  rw [s1, ind1 h1, ind0 (p := rkk P ent root q < rkk P ent root e) (by omega)] at s2
  rcases h3 with h3 | h3
  · rw [ind0 (p := rkk P ent root p < rkk P ent root z) (by omega),
      ind0 (p := rkk P ent root q < rkk P ent root z) (by omega)] at s2
    exact absurd (add_left_cancel s2) (by decide)
  · rw [ind1 (p := rkk P ent root p < rkk P ent root z) (by omega), ind1 h3] at s2
    exact absurd (add_left_cancel s2) (by decide)

/-- a port after the first port of `x` comes after the subtree of `x` -/
theorem Mp.port_after (M : Mp P P' E root T T' ent ent' K) {e x : V} (he : E root e) (hx : x ≠ root)
    (h : rkk P ent root (T.ch root x) < rkk P ent root e) : T.lst x < T.pre e := by
  have hne := M.port_ne he Relation.ReflTransGen.refl
  have p1 := M.pt e _ he (M.S.s.par e hne).1
  have c1 := M.S.s.chpar e e hne le_rfl (M.S.s.le e)
  rw [p1] at c1
  by_contra q
  have ax := M.S.s.an_root hx
  rcases Nat.lt_or_ge (T.pre e) (T.pre x) with r | r
  · have := M.S.s.mono root e x (M.S.s.an_root hne).1 r.le ax.2
    rw [c1] at this; omega
  · rcases Nat.lt_or_ge (T.pre x) (T.pre e) with r1 | r1
    · have := (M.S.s.par_max hne r1 (by omega)).1
      rw [p1] at this; have := ax.1; omega
    · have := M.S.s.inj _ _ (le_antisymm r r1); subst this; rw [c1] at h; omega

/-- **Order for Z** -/
theorem Mp.order (M : Mp P P' E root T T' ent ent' K) {x e n : V} (hx : IsD T T' root x x)
    (he : E root e) (h1 : rkk P ent root (T.ch root x) < rkk P ent root e)
    (h2 : rkk P' ent' root (T'.ch root x) < rkk P' ent' root e) (ex : ¬ Reach E e x)
    (en : Reach E e n) : T.pre x < T.pre n := by
  by_contra q
  have hne := M.port_ne he Relation.ReflTransGen.refl
  have p1 := M.pt e _ he (M.S.s.par e hne).1
  refine ex (M.H.claim2 (v := n) ⟨M.port_after he hx.1 h1, M.symm.port_after he hx.1 h2⟩ ?_ en
    (by omega) ?_)
  · intro y hy
    exfalso
    have k := (M.S.s.child y e hy.1.1 hy.1.2).1
    have hr := ((M.H.r.kT _ _ k).1 hy.2.2).1
    have := (M.S.s.par_max hne hy.1.1 hy.1.2).1
    rw [p1] at this
    have := (M.S.s.an_root hr).1; omega
  · intro y hy
    exfalso
    have k := (M.S.s.child y x hy.1.1 hy.1.2).1
    have hr := ((M.H.r.kT _ _ k).1 hy.2.2).1
    have := (hx.2.2.2 y hr ⟨hy.1.1.le, hy.1.2⟩ ⟨hy.2.1.1.le, hy.2.1.2⟩).1.1
    have := hy.1.1; omega

theorem Mp.inside (M : Mp P P' E root T T' ent ent' K) {d x e : V} (hd : d ≠ root) (h : AE T d x)
    (he : E root e) (ex : Reach E e x) (ed : ¬ Reach E e d) :
    rkk P ent root (T.ch root d) < rkk P ent root e := by
  have ad := M.S.s.an_root hd
  have ax := M.S.s.an_root (M.port_ne he ex)
  have c := M.S.s.ch_eq ad.1 h.1 h.2 ax.2
  have f := M.S.s.first root x e ax.1 ax.2 he ex
  rw [← c] at f
  refine lt_of_le_of_ne f fun k => ed ?_
  obtain ⟨k1, k2, k3, k4⟩ := M.S.s.child root d ad.1 ad.2
  rw [← M.S.s.rkinj _ _ _ k1 he k]
  exact M.S.s.reach _ _ k3 k4

theorem Mp.first_port (M : Mp P P' E root T T' ent ent' K) {d : V} (hd : d ≠ root) :
    E root (T.ch root d) ∧ Reach E (T.ch root d) d := by
  have ad := M.S.s.an_root hd
  obtain ⟨k1, k2, k3, k4⟩ := M.S.s.child root d ad.1 ad.2
  exact ⟨k1, M.S.s.reach _ _ k3 k4⟩

/-- **Different D** -/
theorem Mp.sameD (M : Mp P P' E root T T' ent ent' K) {x n c d p q e z : V}
    (hc : IsD T T' root c x) (hd : IsD T T' root d n)
    (hp : E root p) (hq : E root q) (he : E root e) (hz : E root z)
    (px : Reach E p x) (qx : Reach E q x) (pc : ¬ Reach E p c) (qc : ¬ Reach E q c)
    (en : Reach E e n) (zn : Reach E z n) (ed : ¬ Reach E e d) (zd : ¬ Reach E z d)
    (h1 : rkk P ent root p < rkk P ent root e) (h2 : rkk P ent root e < rkk P ent root q)
    (h3 : rkk P ent root z < rkk P ent root p ∨ rkk P ent root q < rkk P ent root z) : c = d := by
  have hcc := hc.self M
  have hdd := hd.self M
  have i1 := M.inside hc.1 hc.2.1 hp px pc
  have i2 := M.symm.inside hc.1 hc.2.2.1 hq qx qc
  have h2' := (M.rk_mirror he hq).1 h2
  obtain ⟨f1, f2⟩ := M.first_port hc.1
  have ec : ¬ Reach E e c := fun k =>
    qc (M.arch f1 he hp hq f2 k pc px qx i1 h1 (Or.inr h2))
  have o1 := M.order hcc he (by omega) (by omega) ec en
  have o2 := M.symm.order hcc.symm he (by omega) (by omega) ec en
  have : ∃ w, E root w ∧ Reach E w x ∧ Reach E w n ∧ ¬ Reach E w d := by
    by_cases ex : Reach E e x
    · exact ⟨e, he, ex, en, ed⟩
    · exact ⟨z, hz, M.arch hp hq he hz px qx ex en zn h1 h2 h3, zn, zd⟩
  obtain ⟨w, hw, wx, wn, wd⟩ := this
  have j1 := M.inside hd.1 hd.2.1 hw wn wd
  have j2 := M.symm.inside hd.1 hd.2.2.1 hw wn wd
  have o3 := M.order hdd hw j1 j2 wd wx
  have o4 := M.symm.order hdd.symm hw j2 j1 wd wx
  have a1 := hc.2.1
  have a2 := hc.2.2.1
  have a3 := hd.2.1
  have a4 := hd.2.2.1
  rcases Nat.le_total (T.pre c) (T.pre d) with r | r <;>
  rcases Nat.le_total (T'.pre c) (T'.pre d) with r' | r'
  · have k1 : AE T c d := ⟨r, by omega⟩
    have k2 : AE T' c d := ⟨r', by omega⟩
    have := (hd.2.2.2 c hc.1 (M.S.s.ae_trans k1 a3) (M.S'.s.ae_trans k2 a4)).1.1
    exact M.S.s.inj _ _ (by omega)
  · exact M.D.ac _ _ (M.S.s.reach _ _ r (by omega)) (M.S'.s.reach _ _ r' (by omega))
  · exact M.D.ac _ _ (M.S'.s.reach _ _ r' (by omega)) (M.S.s.reach _ _ r (by omega))
  · have k1 : AE T d c := ⟨r, by omega⟩
    have k2 : AE T' d c := ⟨r', by omega⟩
    have := (hc.2.2.2 d hd.1 (M.S.s.ae_trans k1 a1) (M.S'.s.ae_trans k2 a2)).1.1
    exact M.S.s.inj _ _ (by omega)

/-! ### the sets B1 -/

/-- `T` leaves `n` before `x` -/
def Lv (T : SData V) (n x : V) : Prop := T.lst n < T.pre x ∨ An T x n

/-- the ports that enter `x` from the right -/
def Bs (E : V → V → Prop) (root : V) (T : SData V) (rk : V → V → ℕ) (d x e : V) : Prop :=
  E root e ∧ ¬ Reach E e d ∧ ∃ p y, E p y ∧ ¬ Reach E d p ∧ AE T y x ∧ T.pre d < T.pre y ∧
    (y = x ∨ rk y p < rk y (T.ch y x)) ∧ Reach E e p

theorem Bs.reach (M : Mp P P' E root T T' ent ent' K) {d x e : V}
    (h : Bs E root T (rkk P ent) d x e) : Reach E e x := by
  obtain ⟨-, -, p, y, h1, -, h2, -, -, h3⟩ := h
  exact (h3.tail h1).trans (M.S.s.reach _ _ h2.1 h2.2)

theorem Mp.axB (M : Mp P P' E root T T' ent ent' K) {d x n c : V} (hx : IsD T T' root d x)
    (hn : IsD T T' root d n) (hc : Bs E root T (rkk P ent) d x c) :
    ∃ N : Prop, (N → Lv T n x) ∧ ∀ z, Bs E root T (rkk P ent) d n z → ¬ Bs E root T (rkk P ent) d x z →
      (rkk P ent root c < rkk P ent root z ↔ N) := by
  have cx := hc.reach M
  obtain ⟨c1, c2, p1, y1, c3, c4, c5, c6, c7, c8⟩ := hc
  have S := M.S.s
  have dx := hx.2.1
  have dn := hn.2.1
  have dy1 : AE T d y1 := ⟨c6.le, by have := c5.1; have := dx.2; omega⟩
  have acy : ∀ {a b f : V}, E a b → E b f → rkk P ent b a ≠ rkk P ent b f := by
    intro a b f h1 h2 e
    have q1 := P.pos_lt _ _ (P.symm _ _ (M.D.adj _ _ h1))
    have q2 := P.pos_lt _ _ (M.D.adj _ _ h2)
    have := P.pos_inj _ _ _ (P.symm _ _ (M.D.adj _ _ h1)) (M.D.adj _ _ h2)
      (cw_inj (M.S.ent_lt M.D (M.D.adj _ _ h2)) q1.2 q2.2 e)
    subst this; exact M.D.noback h1 (Relation.ReflTransGen.single h2)
  -- a vertex on a tree path above `d` is reached by `d`, or reaches it
  have cmp : ∀ {v w : V}, AE T v w → AE T d w → Reach E d v ∨ Reach E v d := by
    intro v w h1 h2
    rcases Nat.le_total (T.pre d) (T.pre v) with r | r
    · exact Or.inl (S.reach _ _ r (by have := h1.1; have := h2.2; omega))
    · exact Or.inr (S.reach _ _ r (by have := h2.1; have := h1.2; omega))
  refine ⟨T.lst n < T.pre y1 ∨ (An T y1 n ∧ rkk P ent y1 (T.ch y1 n) < rkk P ent y1 p1), ?_, ?_⟩
  · rintro (q | ⟨q1, q2⟩)
    · left; have := c5.1; omega
    · rcases c7 with rfl | c7
      · exact Or.inr q1
      · by_cases e : y1 = x
        · subst e; exact Or.inr q1
        have a1 : An T y1 x := ⟨lt_of_le_of_ne c5.1 fun k => e (S.inj _ _ k), c5.2⟩
        left
        obtain ⟨f1, f2, f3, f4⟩ := S.child _ _ q1.1 q1.2
        obtain ⟨g1, g2, g3, g4⟩ := S.child _ _ a1.1 a1.2
        have hlt : T.pre n < T.pre x := by
          by_contra k
          have := S.mono y1 x n a1.1 (by omega) q1.2; omega
        by_contra k
        have := S.ch_eq q1.1 hlt.le (by omega) a1.2
        rw [this] at q2; omega
  · rintro z ⟨z1, z2, p, y, z3, z4, z5, z6, z7, z8⟩ zx
    have dy : AE T d y := ⟨z6.le, by have := z5.1; have := dn.2; omega⟩
    have hy1 : y1 ≠ root := by rintro rfl; exact M.D.noback c3 (M.D.src _)
    have hy : y ≠ root := by rintro rfl; exact M.D.noback z3 (M.D.src _)
    have ay := S.an_root hy
    have ay1 := S.an_root hy1
    have ad := S.an_root hx.1
    have e1 : T.ch root y = T.ch root d := (S.ch_eq ad.1 dy.1 dy.2 ay.2).symm
    have e2 : T.ch root y1 = T.ch root d := (S.ch_eq ad.1 dy1.1 dy1.2 ay1.2).symm
    have zn : Reach E z n := (z8.tail z3).trans (S.reach _ _ z5.1 z5.2)
    have i1 := M.inside hx.1 dx c1 cx c2
    have i2 := M.inside hx.1 dn z1 zn z2
    have key := M.S.entry M.D c1 c8 c3 z1 z8 z3
      (fun v r1 r2 r3 r4 => zx ⟨z1, z2, p1, y1, c3, c4, c5, c6, c7, r1.trans r4⟩)
      (fun v r1 r2 r3 r4 => (cmp ⟨r3, r4⟩ dy1).elim (fun k => z4 (k.trans r2)) (fun k => z2 (r1.trans k)))
      (fun v _ r1 r2 r3 r4 => (cmp ⟨r1, r2⟩ dy).elim (fun k => c4 (k.trans r4)) (fun k => c2 (r3.trans k)))
      (by
        intro k
        have := S.par_max hy1 c6 dy1.2
        rw [k] at this; exact c4 (S.reach _ _ this.1 this.2))
      (e1.trans e2.symm) (by rw [e2]; exact i2) (by rw [e2]; exact i1)
    rw [key]
    unfold Cle
    have l1 := S.le y
    have l2 := S.le y1
    have l3 := S.le n
    have l4 := S.lam y n z5.1 z5.2
    -- the corner of `z` lies on the way to `n`
    have my : y = n ∨ (An T y n ∧ rkk P ent y p < rkk P ent y (T.ch y n)) := by
      rcases z7 with z7 | z7
      · exact Or.inl z7
      · by_cases e : y = n
        · exact Or.inl e
        · exact Or.inr ⟨⟨lt_of_le_of_ne z5.1 fun k => e (S.inj _ _ k), z5.2⟩, z7⟩
    have my1 : y1 = x ∨ (An T y1 x ∧ rkk P ent y1 p1 < rkk P ent y1 (T.ch y1 x)) := by
      rcases c7 with z7 | z7
      · exact Or.inl z7
      · by_cases e : y1 = x
        · exact Or.inl e
        · exact Or.inr ⟨⟨lt_of_le_of_ne c5.1 fun k => e (S.inj _ _ k), c5.2⟩, z7⟩
    -- `z` does not enter `x` from the right
    have nz : AE T y x → An T y x ∧ rkk P ent y (T.ch y x) < rkk P ent y p := by
      intro k
      have h1 : ¬ (y = x ∨ rkk P ent y p < rkk P ent y (T.ch y x)) := fun w =>
        zx ⟨z1, z2, p, y, z3, z4, k, z6, w, z8⟩
      push Not at h1
      have h2 : An T y x := ⟨lt_of_le_of_ne k.1 fun e => h1.1 (S.inj _ _ e), k.2⟩
      exact ⟨h2, lt_of_le_of_ne h1.2 (acy z3 (S.child _ _ h2.1 h2.2).1).symm⟩
    have lam1 := S.lam y y1
    have lam2 := S.lam y1 y
    rcases Nat.lt_or_ge (T.lst y1) (T.pre y) with q1 | q1
    · refine ⟨fun h => absurd (Or.inl q1) h, ?_⟩
      have := z5.1
      rintro (h | ⟨⟨h1, h2⟩, -⟩) <;> omega
    rcases Nat.lt_or_ge (T.lst y) (T.pre y1) with q2 | q2
    · refine ⟨fun _ => Or.inl (by omega), fun _ => ?_⟩
      rintro (h | ⟨⟨h1, h2⟩, -⟩ | ⟨⟨h1, h2⟩, -⟩ | ⟨h, -⟩)
      · omega
      · omega
      · omega
      · subst h; omega
    rcases lt_trichotomy (T.pre y1) (T.pre y) with q3 | q3 | q3
    · have b1 : An T y1 y := ⟨q3, q1⟩
      have z51 := z5.1
      have b2 : An T y1 n := ⟨by omega, by have := lam2 q3.le q1; omega⟩
      have b3 := S.ch_eq q3 z5.1 z5.2 b2.2
      have b4 := acy c3 (S.child _ _ b1.1 b1.2).1
      rw [← b3]
      constructor
      · intro h
        refine Or.inr ⟨b2, ?_⟩
        by_contra k
        exact h (Or.inr (Or.inl ⟨b1, by omega⟩))
      · rintro (h | ⟨-, h⟩)
        · omega
        · rintro (k | ⟨-, k⟩ | ⟨⟨k, -⟩, -⟩ | ⟨k, -⟩)
          · omega
          · omega
          · omega
          · subst k; omega
    · have := S.inj _ _ q3
      subst this
      obtain ⟨b1, b2⟩ := nz c5
      have b3 : rkk P ent y1 p1 < rkk P ent y1 (T.ch y1 x) := by
        rcases my1 with rfl | k
        · exact absurd b1.1 (lt_irrefl _)
        · exact k.2
      refine ⟨fun h => absurd (Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))) h, ?_⟩
      have := z5.1
      rintro (h | ⟨h1, h2⟩)
      · omega
      · exfalso
        rcases my with rfl | k
        · exact lt_irrefl _ h1.1
        · have := k.2; omega
    · have b0 : An T y y1 := ⟨q3, q2⟩
      have b4 := S.ae_trans ⟨q3.le, q2⟩ c5
      obtain ⟨b1, b2⟩ := nz b4
      have b3 := S.ch_eq q3 c5.1 c5.2 b1.2
      refine ⟨fun h => absurd (Or.inr (Or.inr (Or.inl ⟨b0, by rw [b3]; exact b2⟩))) h, ?_⟩
      intro h
      exfalso
      rcases my with rfl | ⟨k1, k2⟩
      · rcases h with h | h
        · omega
        · have := h.1.1; omega
      · rw [← b3] at b2
        rcases h with h | h
        · have := S.mono y n y1 k1.1 (by omega) q2; omega
        · have := S.ch_eq q3 h.1.1.le h.1.2 k1.2
          rw [this] at b2; omega

/-- **(AX) for B1** -/
theorem Mp.ax1 (M : Mp P P' E root T T' ent ent' K) {x n c d p q e z : V}
    (hc : IsD T T' root c x) (hd : IsD T T' root d n)
    (hp : Bs E root T (rkk P ent) c x p) (hq : Bs E root T (rkk P ent) c x q)
    (he : Bs E root T (rkk P ent) d n e) (hz : Bs E root T (rkk P ent) d n z)
    (ne : ¬ Bs E root T (rkk P ent) c x e)
    (h1 : rkk P ent root p < rkk P ent root e) (h2 : rkk P ent root e < rkk P ent root q)
    (h3 : rkk P ent root z < rkk P ent root p ∨ rkk P ent root q < rkk P ent root z) :
    Bs E root T (rkk P ent) c x z ∧ Lv T n x := by
  have hcd := M.sameD hc hd hp.1 hq.1 he.1 hz.1 (hp.reach M) (hq.reach M) hp.2.1 hq.2.1
    (he.reach M) (hz.reach M) he.2.1 hz.2.1 h1 h2 h3
  subst hcd
  obtain ⟨N, n1, n2⟩ := M.axB hc hd hp
  obtain ⟨N', n1', n2'⟩ := M.axB hc hd hq
  refine ⟨?_, n1 ((n2 e he ne).1 h1)⟩
  by_contra nz
  rcases h3 with h3 | h3
  · have := (n2 z hz nz).2 ((n2 e he ne).1 h1); omega
  · have := (n2' e he ne).2 ((n2' z hz nz).1 h3); omega

/-- **(AX) for Z** -/
theorem Mp.ax0 (M : Mp P P' E root T T' ent ent' K) {x n p q e z : V}
    (hx : IsD T T' root x x) (hp : E root p) (hq : E root q) (he : E root e) (hz : E root z)
    (px : Reach E p x) (qx : Reach E q x) (ex : ¬ Reach E e x) (en : Reach E e n) (zn : Reach E z n)
    (h1 : rkk P ent root p < rkk P ent root e) (h2 : rkk P ent root e < rkk P ent root q)
    (h3 : rkk P ent root z < rkk P ent root p ∨ rkk P ent root q < rkk P ent root z) :
    Reach E z x ∧ T.pre x < T.pre n := by
  refine ⟨M.arch hp hq he hz px qx ex en zn h1 h2 h3, ?_⟩
  have g1 : rkk P ent root (T.ch root x) ≤ rkk P ent root p := by
    have a := M.S.s.an_root hx.1
    exact M.S.s.first root x p a.1 a.2 hp px
  have g2 : rkk P' ent' root (T'.ch root x) ≤ rkk P' ent' root q := by
    have a := M.S'.s.an_root hx.1
    exact M.S'.s.first root x q a.1 a.2 hq qx
  have := (M.rk_mirror he hq).1 h2
  exact M.order hx he (by omega) (by omega) ex en

end BDP
