import conjectures.boolean_dimension_planar.Curve

/-!
PROOF.md, C5, the topological part: two paths that enter the tree from outside arrive in
the opposite order.
-/

namespace BDP

open Classical

variable {V : Type*} [Fintype V] {P : PMap V} {E : V → V → Prop} {root : V} {T : SData V}
  {ent : V → ℕ}

/-- in the walk round the tree the corner `(y1, r1)` is not after the corner `(y, r)` -/
def Cle (T : SData V) (rk : V → V → ℕ) (y1 p1 y p : V) : Prop :=
  T.lst y1 < T.pre y ∨ (An T y1 y ∧ rk y1 p1 < rk y1 (T.ch y1 y)) ∨
    (An T y y1 ∧ rk y (T.ch y y1) < rk y p) ∨ (y = y1 ∧ rk y1 p1 ≤ rk y p)

theorem zmod2_aux {a b : Prop} (h : ind a + 1 = ind b) : a ↔ ¬ b := by
  by_cases ha : a <;> by_cases hb : b
  · rw [ind1 ha, ind1 hb] at h; exact absurd h (by decide)
  · simp [ha, hb]
  · simp [ha, hb]
  · rw [ind0 ha, ind0 hb] at h; exact absurd h (by decide)

theorem TE.entry (D : Dig P E root) (S : TE P E root T ent) {c1 p1 y1 c p y : V}
    (h1 : E root c1) (h2 : Reach E c1 p1) (h3 : E p1 y1) (k1 : E root c) (k2 : Reach E c p) (k3 : E p y)
    (a1 : ∀ v, Reach E c v → Reach E v p → Reach E c1 v → Reach E v p1 → False)
    (a2 : ∀ v, Reach E c v → Reach E v p → T.pre v ≤ T.pre y1 → T.pre y1 ≤ T.lst v → False)
    (a3 : ∀ v, v ≠ root → T.pre v ≤ T.pre y → T.pre y ≤ T.lst v → Reach E c1 v → Reach E v p1 → False)
    (a4 : T.par y1 ≠ p1) (a5 : T.ch root y = T.ch root y1)
    (a6 : rkk P ent root (T.ch root y1) < rkk P ent root c)
    (a7 : rkk P ent root (T.ch root y1) < rkk P ent root c1) :
    rkk P ent root c1 < rkk P ent root c ↔ ¬ Cle T (rkk P ent) y1 p1 y p := by
  have nr : ∀ {a b : V}, E a b → b ≠ root := by rintro a b hE rfl; exact D.noback hE (D.src a)
  have nr2 : ∀ {a b : V}, a ≠ root → Reach E a b → b ≠ root := by
    rintro a b ha h rfl; exact ha (D.ac _ _ h (D.src a))
  obtain ⟨Q, q1, q2⟩ := D.pth h2
  have hP := (((Pc.edge (D.adj _ _ h1)).add q1).add (Pc.edge (D.adj _ _ h3))).add (Pc.way D S.s y1).rev
  obtain ⟨fs, hf⟩ := hP.col D S
  set F : V → V → ZMod 2 := fun v d => Ed root c1 v d + Q v d + Ed p1 y1 v d + Wf T root y1 v d with hF
  replace hf : ∀ v c, P.adj v c → ca P ent F fs v c + F v c = ca P ent F fs c v := hf
  replace hP : Pc P F root root := hP
  have hc1 := nr h1
  have hc := nr k1
  have hy := nr k3
  have hy1 := nr h3
  have hp1 : p1 ≠ root := nr2 hc1 h2
  have nE : ∀ {a b : V}, E a b → a ≠ b := by rintro a b hE rfl; exact D.irr _ hE
  -- the curve at a vertex off the path
  have loc : ∀ v, (v = root ∨ ¬ (Reach E c1 v ∧ Reach E v p1)) → ∀ d, F v d =
      ind (v = root ∧ d = c1) + ind (v = y1 ∧ d = p1) + Wf T root y1 v d := by
    intro v hv d
    have e1 : ¬ (Reach E c1 v ∧ Reach E v p1) := by
      rcases hv with rfl | hv
      · rintro ⟨r, -⟩; exact nr2 hc1 r rfl
      · exact hv
    have e2 : Q v d = 0 := by by_contra q; exact e1 (q2 v d q)
    have e3 : v ≠ c1 := by rintro rfl; exact e1 ⟨Relation.ReflTransGen.refl, h2⟩
    have e4 : v ≠ p1 := by rintro rfl; exact e1 ⟨h2, Relation.ReflTransGen.refl⟩
    simp only [hF]
    unfold Ed
    rw [e2, ind0 (p := v = c1 ∧ _) (fun q => e3 q.1), ind0 (p := v = p1 ∧ _) (fun q => e4 q.1)]
    ring
  have locs : ∀ v, (v = root ∨ ¬ (Reach E c1 v ∧ Reach E v p1)) → ∀ (C : V → Prop) [DecidablePred C],
      ∑ d, (if C d then F v d else 0) = ind (v = root ∧ C c1) + ind (v = y1 ∧ C p1) +
        ∑ d, (if C d then Wf T root y1 v d else 0) := by
    intro v hv C _
    rw [← sum_if_one C, ← sum_if_one C, ← sum_if_add, ← sum_if_add]
    apply Finset.sum_congr rfl
    intro d _; rw [loc v hv d]
  -- off the curve: the path to `p`
  have off : ∀ v, Reach E c v → Reach E v p → ∀ d, F v d = 0 := by
    intro v r1 r2 d
    have hv := nr2 hc r1
    rw [loc v (Or.inr fun q => a1 v r1 r2 q.1 q.2) d, ind0 (fun q => hv q.1), ind0, zero_add, zero_add]
    · exact Wf_off S.s (fun q => a2 v r1 r2 q.1 q.2) d
    · rintro ⟨rfl, -⟩; exact a2 v r1 r2 le_rfl (S.s.le v)
  -- colour of `c` at the root
  have an1 : An T root y1 := by
    have t := S.s.top y1
    have := S.s.le y1
    refine ⟨?_, by omega⟩
    rcases Nat.lt_or_ge (T.pre root) (T.pre y1) with q | q
    · exact q
    · exact absurd (S.s.inj _ _ (by omega)) hy1
  have pa := S.rk_pos D (S.s.child _ _ an1.1 an1.2).1
  have f1 : fs c = fs root + ind (rkk P ent root c1 < rkk P ent root c) + 1 := by
    have e1 := hf root c (D.adj _ _ k1)
    have e2 : F root c = 0 := by
      rw [hP.symm]; exact off c Relation.ReflTransGen.refl k2 root
    have ne : rkk P ent root c1 ≠ rkk P ent root c := by
      intro q
      have := S.s.rkinj _ _ _ h1 k1 q
      subst this
      exact a1 c1 Relation.ReflTransGen.refl k2 Relation.ReflTransGen.refl h2
    rw [e2, add_zero, ca_free (off c Relation.ReflTransGen.refl k2)] at e1
    rw [← e1]
    unfold ca
    rw [locs root (Or.inl rfl), sum_Wf S.s, ind0 (p := root = y1 ∧ _) (fun q => hy1 q.1.symm),
      ind0 (p := root ≠ root ∧ _) (fun q => q.1 rfl), ind1 (p := An T root y1 ∧ _) ⟨an1, pa, a6.le⟩,
      add_zero, add_zero, add_assoc]
    congr 2
    exact ind_congr ⟨fun q => by have := q.2.2; omega, fun q => ⟨rfl, by omega, q.le⟩⟩
  -- the way down to `y`
  have any : An T root y := by
    have t := S.s.top y
    have := S.s.le y
    refine ⟨?_, by omega⟩
    rcases Nat.lt_or_ge (T.pre root) (T.pre y) with q | q
    · exact q
    · exact absurd (S.s.inj _ _ (by omega)) hy
  have f2 := S.col_walk D hP.supp hf (fun z => ind (T.lst y1 < T.pre z) +
      (ind (An T y1 z ∧ 0 < rkk P ent y1 p1 ∧ rkk P ent y1 p1 < rkk P ent y1 (T.ch y1 z)) +
       ind (An T root z ∧ 0 < rkk P ent root c1 ∧ rkk P ent root c1 < rkk P ent root (T.ch root z)))) y (by
    intro v hv b1 b2
    obtain ⟨-, b3, b4⟩ := S.s.par v hv
    have l := S.s.lam _ _ b3.le b4
    have hl : T.par v = root ∨ ¬ (Reach E c1 (T.par v) ∧ Reach E (T.par v) p1) := by
      by_cases q : T.par v = root
      · exact Or.inl q
      · exact Or.inr fun w => a3 _ q (by omega) (by omega) w.1 w.2
    beta_reduce
    rw [la_step S D hv y1, hb_step S hv y1 p1, hb_step S hv root c1, locs _ hl,
      sum_if_one, sum_if_one]
    ring)
  have f3 : ca P ent F fs y p = fs c := by
    rw [col_into hP.symm hf (D.adj _ _ k3) (off p k2 Relation.ReflTransGen.refl)]
    exact (col_path D hf k2 (fun v b1 b2 => off v b1 b2)).symm
  have rp1 : 0 < rkk P ent y1 p1 := by
    obtain ⟨g1, -, -⟩ := S.s.par y1 hy1
    have g2 := S.ent_lt D (P.symm _ _ (D.adj _ _ h3))
    have g3 := P.pos_lt _ _ (P.symm _ _ (D.adj _ _ h3))
    have g4 : P.pos y1 p1 ≠ P.pos y1 (T.par y1) := fun e =>
      a4 (P.pos_inj _ _ _ (P.symm _ _ (D.adj _ _ h3)) (P.symm _ _ (D.adj _ _ g1)) e).symm
    have g5 := S.e1 y1 hy1
    unfold rkk cw; split_ifs <;> omega
  unfold ca at f3
  rw [locs y (Or.inr fun q => a3 y hy le_rfl (S.s.le y) q.1 q.2), sum_Wf S.s,
    ind0 (p := y = root ∧ _) (fun q => hy q.1), ind0 (p := y ≠ root ∧ _) (by
      rintro ⟨g1, ⟨g2, -⟩, -⟩; rw [S.rk_par g1] at g2; omega), f1, f2] at f3
  have r0 : ∀ x, ¬ An T x root := fun x q => by have := (S.s.top x).1; have := q.1; omega
  beta_reduce at f3
  rw [ind0 (p := T.lst y1 < T.pre root) (by have := (S.s.top y1).1; have := S.s.le y1; omega),
    ind0 (p := An T y1 root ∧ _) (fun q => r0 _ q.1), ind0 (p := An T root root ∧ _) (fun q => r0 _ q.1),
    ind0 (p := An T root y ∧ _) (by rintro ⟨-, -, q⟩; rw [a5] at q; omega)] at f3
  have f4 : ind (rkk P ent root c1 < rkk P ent root c) + 1 = ind (T.lst y1 < T.pre y) +
      ind (An T y1 y ∧ 0 < rkk P ent y1 p1 ∧ rkk P ent y1 p1 < rkk P ent y1 (T.ch y1 y)) +
      (ind (y = y1 ∧ 0 < rkk P ent y p1 ∧ rkk P ent y p1 ≤ rkk P ent y p) +
      ind (An T y y1 ∧ 0 < rkk P ent y (T.ch y y1) ∧ rkk P ent y (T.ch y y1) ≤ rkk P ent y p)) := by
    linear_combination -f3
  apply zmod2_aux
  rw [f4]
  have l1 := S.s.le y
  have l2 := S.s.le y1
  have l3 := S.s.lam y y1
  have l4 := S.s.lam y1 y
  unfold Cle
  by_cases c1' : T.lst y1 < T.pre y
  · rw [ind1 c1', ind0 (by rintro ⟨⟨-, q⟩, -⟩; omega), ind0 (by rintro ⟨rfl, -⟩; omega),
      ind0 (by rintro ⟨⟨q, -⟩, -⟩; omega), ind1 (Or.inl c1')]
    decide
  rw [ind0 c1']
  by_cases c2' : An T y1 y
  · obtain ⟨q1, q2⟩ := c2'
    rw [ind0 (p := y = y1 ∧ _) (by rintro ⟨rfl, -⟩; omega), ind0 (p := An T y y1 ∧ _) (by rintro ⟨⟨q, -⟩, -⟩; omega),
      zero_add, add_zero, add_zero]
    refine ind_congr ⟨fun q => Or.inr (Or.inl ⟨q.1, q.2.2⟩), ?_⟩
    rintro (q | q | ⟨⟨q, -⟩, -⟩ | ⟨rfl, -⟩)
    · omega
    · exact ⟨q.1, rp1, q.2⟩
    · omega
    · omega
  rw [ind0 (p := An T y1 y ∧ _) (fun q => c2' q.1)]
  by_cases c3 : y = y1
  · subst c3
    rw [ind0 (p := An T y y ∧ _) (by rintro ⟨⟨q, -⟩, -⟩; omega)]
    simp only [zero_add, add_zero]
    refine ind_congr ⟨fun q => Or.inr (Or.inr (Or.inr ⟨by trivial, q.2.2⟩)), ?_⟩
    rintro (q | q | ⟨⟨q, -⟩, -⟩ | ⟨-, q⟩)
    · omega
    · exact absurd q.1 c2'
    · omega
    · exact ⟨by trivial, rp1, q⟩
  rw [ind0 (p := y = y1 ∧ _) (fun q => c3 q.1)]
  simp only [zero_add]
  refine ind_congr ⟨fun q => Or.inr (Or.inr (Or.inl ⟨q.1, ?_⟩)), ?_⟩
  · obtain ⟨⟨g1, g2⟩, g3, g4⟩ := q
    refine lt_of_le_of_ne g4 fun g5 => ?_
    have g6 := (S.s.child y y1 g1 g2).1
    have g7 := P.pos_lt _ _ (D.adj _ _ g6)
    have g8 := P.pos_lt _ _ (P.symm _ _ (D.adj _ _ k3))
    have g9 := P.pos_inj _ _ _ (D.adj _ _ g6) (P.symm _ _ (D.adj _ _ k3))
      (cw_inj (S.ent_lt D (D.adj _ _ g6)) g7.2 g8.2 g5)
    rw [g9] at g6; exact D.noback g6 (Relation.ReflTransGen.single k3)
  · rintro (q | q | q | q)
    · exact absurd q c1'
    · exact absurd q.1 c2'
    · exact ⟨q.1, S.rk_pos D (S.s.child y y1 q.1.1 q.1.2).1, q.2.le⟩
    · exact absurd q.1 c3

end BDP
