import conjectures.boolean_dimension_planar.Arc

/-!
No crossing (N), second part: the colour of the first corner of every vertex.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {P : PMap V} {E : V → V → Prop} {root : V} {T : SData V}
  {ent : V → ℕ}

/-- the tree and its positions of entry -/
structure TE (P : PMap V) (E : V → V → Prop) (root : V) (T : SData V) (ent : V → ℕ) : Prop where
  s : STree0 E (rkk P ent) root T
  e0 : ent root = 0
  e1 : ∀ y, y ≠ root → ent y = P.pos y (T.par y)

theorem TE.rk_pos (D : Dig P E root) (S : TE P E root T ent) {p c : V} (h : E p c) :
    0 < rkk P ent p c := by
  have h1 := P.pos_lt _ _ (D.adj _ _ h)
  unfold rkk cw
  by_cases hp : p = root
  · rw [hp, S.e0]; rw [hp] at h1; split_ifs <;> omega
  · obtain ⟨p1, -, -⟩ := S.s.par p hp
    have h2 := P.pos_lt _ _ (P.symm _ _ (D.adj _ _ p1))
    have h3 : P.pos p c ≠ P.pos p (T.par p) := by
      intro e
      have := P.pos_inj _ _ _ (D.adj _ _ h) (P.symm _ _ (D.adj _ _ p1)) e
      rw [this] at h
      exact D.noback p1 (Relation.ReflTransGen.single h)
    rw [S.e1 p hp]; split_ifs <;> omega

theorem TE.rk_par (S : TE P E root T ent) {p : V} (h : p ≠ root) : rkk P ent p (T.par p) = 0 := by
  unfold rkk cw; rw [S.e1 p h]; simp

/-- the potential -/
noncomputable def gg (T : SData V) (rk : V → V → ℕ) (x y z : V) : ZMod 2 :=
  (ind (T.lst x < T.pre z) + ind (T.lst y < T.pre z)) +
   (ind (An T x z ∧ 0 < rk x y ∧ rk x y < rk x (T.ch x z)) +
    ind (An T y z ∧ 0 < rk y x ∧ rk y x < rk y (T.ch y z)))

theorem gg_a {rk : V → V → ℕ} (S : STree0 E rk root T) (hp : ∀ p c, E p c → 0 < rk p c) {z : V}
    (hz : z ≠ root) (x : V) :
    ind (T.lst x < T.pre z) = ind (T.lst x < T.pre (T.par z)) +
      ind (An T (T.par z) x ∧ 0 < rk (T.par z) (T.ch (T.par z) x) ∧
        rk (T.par z) (T.ch (T.par z) x) < rk (T.par z) z) := by
  obtain ⟨e, p1, p2⟩ := S.par z hz
  have cz := S.chpar z z hz le_rfl (S.le z)
  have l1 := S.lam _ _ p1.le p2
  have l0 := S.le x
  have l2 := S.le (T.par z)
  apply ind_xor
  · intro h
    by_cases q : T.lst x < T.pre (T.par z)
    · left; exact ⟨q, by rintro ⟨⟨h1, h2⟩, -⟩; omega⟩
    · right; refine ⟨q, ?_⟩
      have a1 : T.pre (T.par z) ≠ T.pre x := by
        intro h1
        rw [S.inj _ _ h1] at p2; omega
      have a2 : T.pre (T.par z) < T.pre x := by
        by_contra h1
        have := S.lam x (T.par z) (by omega) (by omega); omega
      have a3 : An T (T.par z) x := ⟨a2, by omega⟩
      obtain ⟨e1, c1, c2, c3⟩ := S.child _ _ a3.1 a3.2
      refine ⟨a3, hp _ _ e1, ?_⟩
      have m := S.mono (T.par z) x z a2 (by omega) p2
      rw [cz] at m
      refine lt_of_le_of_ne m fun h3 => ?_
      rw [S.rkinj _ _ _ e1 e h3] at c2 c3
      omega
  · intro h
    refine ⟨by omega, ?_⟩
    rintro ⟨⟨a1, a2⟩, -, h3⟩
    obtain ⟨e1, c1, c2, c3⟩ := S.child _ _ a1 a2
    by_cases q : T.pre z ≤ T.pre x
    · have m := S.mono (T.par z) z x p1 q a2
      rw [cz] at m; omega
    · have := S.par_max hz (d := x) (by omega) (by omega)
      omega

theorem gg_b {rk : V → V → ℕ} (S : STree0 E rk root T) {z : V} (hz : z ≠ root) (v w : V) :
    ind (An T v z ∧ 0 < rk v w ∧ rk v w < rk v (T.ch v z)) =
      ind (An T v (T.par z) ∧ 0 < rk v w ∧ rk v w < rk v (T.ch v (T.par z))) +
      ind (T.par z = v ∧ 0 < rk (T.par z) w ∧ rk (T.par z) w < rk (T.par z) z) := by
  obtain ⟨e, p1, p2⟩ := S.par z hz
  have cz := S.chpar z z hz le_rfl (S.le z)
  have l1 := S.lam _ _ p1.le p2
  by_cases h : T.par z = v
  · subst h
    have h1 : ¬ An T (T.par z) (T.par z) := fun q => lt_irrefl _ q.1
    rw [cz]
    apply ind_xor
    · rintro ⟨-, h2⟩; right; exact ⟨fun q => h1 q.1, rfl, h2⟩
    · intro h2; exact ⟨fun q => h1 q.1, fun q => h2 ⟨⟨p1, p2⟩, q.2⟩⟩
  · have h0 : T.pre (T.par z) ≠ T.pre v := fun q => h (S.inj _ _ q)
    have h1 : An T v z ↔ An T v (T.par z) := by
      constructor
      · intro q
        have := S.par_max hz q.1 q.2
        exact ⟨by omega, this.2⟩
      · intro q
        have := S.lam v _ q.1.le q.2
        exact ⟨by have := q.1; omega, by omega⟩
    apply ind_xor
    · rintro ⟨h2, h3⟩; left
      refine ⟨⟨h1.1 h2, ?_⟩, fun q => h q.1⟩
      rw [S.ch_eq (x := v) (d := T.par z) (w := z) (h1.1 h2).1 p1.le p2 h2.2]; exact h3
    · intro h2
      refine ⟨fun q => h2 ⟨h1.2 q.1, ?_⟩, fun q => h q.1⟩
      have h3 := h1.2 q.1
      rw [← S.ch_eq (x := v) (d := T.par z) (w := z) q.1.1 p1.le p2 h3.2]; exact q.2

theorem TE.gg_step (D : Dig P E root) (S : TE P E root T ent) {z : V} (hz : z ≠ root) (x y : V) :
    gg T (rkk P ent) x y z = gg T (rkk P ent) x y (T.par z) +
      ∑ c, (if 0 < rkk P ent (T.par z) c ∧ rkk P ent (T.par z) c < rkk P ent (T.par z) z then
        clw T root x y (T.par z) c else 0) := by
  have h0 : ∀ q : Prop, ind (T.par z ≠ root ∧ (0 < rkk P ent (T.par z) (T.par (T.par z)) ∧
      rkk P ent (T.par z) (T.par (T.par z)) < rkk P ent (T.par z) z) ∧ q) = 0 := by
    intro q; unfold ind; rw [ite_eq_right]
    rintro ⟨h1, h2, -⟩; rw [S.rk_par h1] at h2; omega
  rw [sum_clw S.s x y (T.par z) (fun c => 0 < rkk P ent (T.par z) c ∧
    rkk P ent (T.par z) c < rkk P ent (T.par z) z)]
  rw [h0, h0]
  unfold gg
  rw [gg_a S.s (fun p c => S.rk_pos D) hz x, gg_a S.s (fun p c => S.rk_pos D) hz y, gg_b S.s hz x y,
    gg_b S.s hz y x]
  ring

/-- the colour of the first corner -/
noncomputable def fst' (P : PMap V) (ent : V → ℕ) (F : V → V → ZMod 2) (base : V → ZMod 2) (z : V) :
    ZMod 2 := base z + ∑ c, (if P.pos z c ≤ ent z then F z c else 0)

theorem TE.fst_step (D : Dig P E root) (S : TE P E root T ent) {F : V → V → ZMod 2} {base : V → ZMod 2}
    (h2 : ∀ v c, ¬ P.adj v c → F v c = 0) (h3 : ∀ v, ∑ c, F v c = 0)
    (hb : ∀ v c, P.adj v c → base v + ∑ d, (if P.pos v d < P.pos v c then F v d else 0) =
        base c + ∑ d, (if P.pos c d ≤ P.pos c v then F c d else 0)) {z : V} (hz : z ≠ root) :
    fst' P ent F base z = fst' P ent F base (T.par z) +
      ∑ c, (if 0 < rkk P ent (T.par z) c ∧ rkk P ent (T.par z) c < rkk P ent (T.par z) z then
        F (T.par z) c else 0) := by
  obtain ⟨e, p1, p2⟩ := S.s.par z hz
  have hr := S.rk_pos D e
  unfold fst'
  rw [S.e1 z hz, ← hb _ _ (D.adj _ _ e), add_assoc]
  congr 1
  set p := T.par z with hp
  have le : ent p < P.M := by
    by_cases q : p = root
    · rw [q, S.e0]; have := P.pos_lt _ _ (D.adj _ _ e); omega
    · rw [S.e1 p q]
      exact (P.pos_lt _ _ (P.symm _ _ (D.adj _ _ (S.s.par p q).1))).2
  have lz := P.pos_lt _ _ (D.adj _ _ e)
  rw [← sub_eq_zero, CharTwo.sub_eq_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hne : P.pos p z ≠ ent p := by
    intro q; unfold rkk cw at hr; rw [q] at hr; simp at hr
  have l1 : ∀ c, P.adj p c → P.pos p c < P.M := fun c h => (P.pos_lt _ _ h).2
  rcases Nat.lt_or_ge (ent p) (P.pos p z) with q | q
  · apply Finset.sum_eq_zero
    intro c _
    by_cases hc : P.adj p c
    · have := l1 c hc
      unfold rkk cw
      by_cases a1 : P.pos p c ≤ ent p
      · rw [ite_eq_left (by omega), ite_eq_left a1, ite_eq_right, add_zero, CharTwo.add_self_eq_zero]
        split_ifs <;> omega
      · by_cases a2 : P.pos p c < P.pos p z
        · rw [ite_eq_left a2, ite_eq_right a1, ite_eq_left, zero_add, CharTwo.add_self_eq_zero]
          split_ifs <;> omega
        · rw [ite_eq_right a2, ite_eq_right a1, ite_eq_right, zero_add, zero_add]
          split_ifs <;> omega
    · rw [h2 p c hc]; simp
  · refine Eq.trans ?_ (h3 p)
    apply Finset.sum_congr rfl
    intro c _
    by_cases hc : P.adj p c
    · have := l1 c hc
      unfold rkk cw
      by_cases a1 : P.pos p c ≤ ent p
      · by_cases a2 : P.pos p c < P.pos p z
        · rw [ite_eq_left a2, ite_eq_left a1, ite_eq_left, CharTwo.add_self_eq_zero, add_zero]
          split_ifs <;> omega
        · rw [ite_eq_right a2, ite_eq_left a1, ite_eq_right, zero_add, add_zero]
          split_ifs <;> omega
      · rw [ite_eq_right (by omega), ite_eq_right a1, ite_eq_left, zero_add, zero_add]
        split_ifs <;> omega
    · rw [h2 p c hc]; simp

end BDP
