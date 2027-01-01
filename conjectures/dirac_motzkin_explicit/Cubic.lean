import conjectures.dirac_motzkin_explicit.Bezout

/-! The fifteen points around a good vertex, and the cubic through them. -/

namespace DME

/-- the nine point lemma for a grid; rows `x1 x2 x3`, ... -/
lemma grid {F : V → ℝ} (hF : F ∈ M 3) {x1 x2 x3 y1 y2 y3 z1 z2 z3 : V}
    (r1 : D x1 x2 x3 = 0) (r2 : D y1 y2 y3 = 0) (r3 : D z1 z2 z3 = 0)
    (c1 : D x1 y1 z1 = 0) (c2 : D x2 y2 z2 = 0) (c3 : D x3 y3 z3 = 0)
    (h12 : cr x1 x2 ≠ 0) (h13 : cr x1 x3 ≠ 0) (h23 : cr x2 x3 ≠ 0)
    (k12 : cr y1 y2 ≠ 0) (k13 : cr y1 y3 ≠ 0) (k23 : cr y2 y3 ≠ 0) (m12 : cr z1 z2 ≠ 0)
    (o1 : D x1 y1 x2 ≠ 0) (o2 : D x2 y2 x1 ≠ 0) (o3 : D x3 y3 x1 ≠ 0)
    (p1 : D x1 x2 y1 ≠ 0) (p2 : D x1 x2 y2 ≠ 0) (p3 : D x1 x2 y3 ≠ 0)
    (p4 : D x1 x2 z1 ≠ 0) (p5 : D x1 x2 z2 ≠ 0) (p6 : D y1 y2 z1 ≠ 0) (p7 : D y1 y2 z2 ≠ 0)
    (f1 : F x1 = 0) (f2 : F x2 = 0) (f3 : F x3 = 0) (f4 : F y1 = 0) (f5 : F y2 = 0) (f6 : F y3 = 0)
    (f7 : F z1 = 0) (f8 : F z2 = 0) : F z3 = 0 := by
  obtain ⟨k, hk⟩ := nine_first hF (a := cr x1 y1) (b := cr x2 y2) (c := cr x3 y3) h12 h13 h23 r1 f1 f2 f3
    (D_left _ _) (D_left _ _) (D_left _ _) o1 o2 o3
  have hG : (F - k • fun v => lin (cr x1 y1) v * lin (cr x2 y2) v * lin (cr x3 y3) v) ∈ M 3 :=
    sub_mem hF (Submodule.smul_mem _ _ (lin3_mem _ _ _))
  have e1 : ∀ x y : V, lin (cr x y) y = 0 := fun x y => D_right x y
  have := nine_core hG h12 (fun v hv => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [hk v hv]; ring) k12 k13 k23 r2
    (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f4, e1]; ring)
    (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f5, e1]; ring)
    (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f6, e1]; ring)
    p1 p2 p3 m12
    (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f7, lin_cr, c1]; ring)
    (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, f8, lin_cr, c2]; ring)
    p4 p5 p6 p7 z3 r3
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lin_cr, c3] at this
  linarith

/-- the range of the indices -/
def R (i : ℤ) : Prop := -2 ≤ i ∧ i ≤ 2

/-- fifteen points `a i`, `b j`, `c k` with nineteen lines -/
structure Hex (a b c : ℤ → V) : Prop where
  aa : ∀ i j, R i → R j → i ≠ j → cr (a i) (a j) ≠ 0
  bb : ∀ i j, R i → R j → i ≠ j → cr (b i) (b j) ≠ 0
  cc : ∀ i j, R i → R j → i ≠ j → cr (c i) (c j) ≠ 0
  ab : ∀ i j, R i → R j → cr (a i) (b j) ≠ 0
  bc : ∀ i j, R i → R j → cr (b i) (c j) ≠ 0
  ca : ∀ i j, R i → R j → cr (c i) (a j) ≠ 0
  col : ∀ i j k, R i → R j → R k → i + j + k = 0 → D (a i) (b j) (c k) = 0
  oa : ∀ i j k l, R i → R j → R k → R l → i + j + k = 0 → l ≠ i → D (a i) (b j) (a l) ≠ 0
  ob : ∀ i j k l, R i → R j → R k → R l → i + j + k = 0 → l ≠ j → D (a i) (b j) (b l) ≠ 0
  oc : ∀ i j k l, R i → R j → R k → R l → i + j + k = 0 → l ≠ k → D (a i) (b j) (c l) ≠ 0

/-- the same line by two other points -/
lemma next_line {x y z v : V} (hxy : cr x y ≠ 0) (h : D x y z = 0) (hv : D x y v = 0) : D y z v = 0 :=
  lin_line (l := cr y z) hxy (by rw [lin_cr, D_rot]; exact h) (D_left y z) v hv

lemma off_next {x y z v : V} (hyz : cr y z ≠ 0) (hzx : cr z x ≠ 0) (h : D x y z = 0) (hv : D x y v ≠ 0) :
    D y z v ≠ 0 := by
  intro h1
  apply hv
  have e1 : D y z x = 0 := by rw [D_rot]; exact h
  have h2 := next_line hyz e1 h1
  exact next_line hzx (by rw [D_rot]; exact e1) h2

lemma Hex.rot {a b c : ℤ → V} (h : Hex a b c) : Hex b c a where
  aa := h.bb
  bb := h.cc
  cc := h.aa
  ab := h.bc
  bc := h.ca
  ca := h.ab
  col := fun i j k hi hj hk e => by rw [D_rot]; exact h.col k i j hk hi hj (by omega)
  oa := fun i j k l hi hj hk hl e hne => off_next (h.bc i j hi hj) (h.ca j k hj hk)
    (h.col k i j hk hi hj (by omega)) (h.ob k i j l hk hi hj hl (by omega) hne)
  ob := fun i j k l hi hj hk hl e hne => off_next (h.bc i j hi hj) (h.ca j k hj hk)
    (h.col k i j hk hi hj (by omega)) (h.oc k i j l hk hi hj hl (by omega) hne)
  oc := fun i j k l hi hj hk hl e hne => off_next (h.bc i j hi hj) (h.ca j k hj hk)
    (h.col k i j hk hi hj (by omega)) (h.oa k i j l hk hi hj hl (by omega) hne)

lemma Hex.swap {a b c : ℤ → V} (h : Hex a b c) : Hex b a c where
  aa := h.bb
  bb := h.aa
  cc := h.cc
  ab := fun i j hi hj => cr_ne_swap (h.ab j i hj hi)
  bc := fun i j hi hj => cr_ne_swap (h.ca j i hj hi)
  ca := fun i j hi hj => cr_ne_swap (h.bc j i hj hi)
  col := fun i j k hi hj hk e => by rw [D_swap, h.col j i k hj hi hk (by omega), neg_zero]
  oa := fun i j k l hi hj hk hl e hne => by
    rw [D_swap]; exact neg_ne_zero.mpr (h.ob j i k l hj hi hk hl (by omega) hne)
  ob := fun i j k l hi hj hk hl e hne => by
    rw [D_swap]; exact neg_ne_zero.mpr (h.oa j i k l hj hi hk hl (by omega) hne)
  oc := fun i j k l hi hj hk hl e hne => by
    rw [D_swap]; exact neg_ne_zero.mpr (h.oc j i k l hj hi hk hl (by omega) hne)

lemma R_neg {i : ℤ} (h : R i) : R (-i) := by unfold R at *; omega

lemma Hex.neg {a b c : ℤ → V} (h : Hex a b c) :
    Hex (fun i => a (-i)) (fun i => b (-i)) (fun i => c (-i)) where
  aa := fun i j hi hj hne => h.aa _ _ (R_neg hi) (R_neg hj) (by omega)
  bb := fun i j hi hj hne => h.bb _ _ (R_neg hi) (R_neg hj) (by omega)
  cc := fun i j hi hj hne => h.cc _ _ (R_neg hi) (R_neg hj) (by omega)
  ab := fun i j hi hj => h.ab _ _ (R_neg hi) (R_neg hj)
  bc := fun i j hi hj => h.bc _ _ (R_neg hi) (R_neg hj)
  ca := fun i j hi hj => h.ca _ _ (R_neg hi) (R_neg hj)
  col := fun i j k hi hj hk e => h.col _ _ _ (R_neg hi) (R_neg hj) (R_neg hk) (by omega)
  oa := fun i j k l hi hj hk hl e hne =>
    h.oa _ _ _ _ (R_neg hi) (R_neg hj) (R_neg hk) (R_neg hl) (by omega) (by omega)
  ob := fun i j k l hi hj hk hl e hne =>
    h.ob _ _ _ _ (R_neg hi) (R_neg hj) (R_neg hk) (R_neg hl) (by omega) (by omega)
  oc := fun i j k l hi hj hk hl e hne =>
    h.oc _ _ _ _ (R_neg hi) (R_neg hj) (R_neg hk) (R_neg hl) (by omega) (by omega)

/-- the nine point lemma around the vertex `(i, j, k)`, last point `a (i - 1)` -/
lemma Hex.last {a b c : ℤ → V} (h : Hex a b c) {F : V → ℝ} (hF : F ∈ M 3) (i j k : ℤ)
    (hi : -1 ≤ i ∧ i ≤ 1) (hj : -1 ≤ j ∧ j ≤ 1) (hk : -1 ≤ k ∧ k ≤ 1) (e : i + j + k = 0)
    (a0 : F (a i) = 0) (a1 : F (a (i+1)) = 0) (b0 : F (b j) = 0) (b1 : F (b (j+1)) = 0)
    (b2 : F (b (j-1)) = 0) (c0 : F (c k) = 0) (c1 : F (c (k+1)) = 0) (c2 : F (c (k-1)) = 0) :
    ∀ x, x = i - 1 → F (a x) = 0 := by
  rintro _ rfl
  have bca := h.rot
  have cab := h.rot.rot
  have bac := h.swap
  have acb := h.swap.rot
  have cba := h.swap.rot.rot
  have Ri : R i ∧ R (i+1) ∧ R (i-1) := by unfold R; omega
  have Rj : R j ∧ R (j+1) ∧ R (j-1) := by unfold R; omega
  have Rk : R k ∧ R (k+1) ∧ R (k-1) := by unfold R; omega
  obtain ⟨i0, i1, i2⟩ := Ri
  obtain ⟨j0, j1, j2⟩ := Rj
  obtain ⟨k0, k1, k2⟩ := Rk
  exact grid hF (x1 := a i) (x2 := c (k-1)) (x3 := b (j+1)) (y1 := b (j-1)) (y2 := a (i+1)) (y3 := c k)
    (z1 := c (k+1)) (z2 := b j) (z3 := a (i-1))
    (acb.col _ _ _ i0 k2 j1 (by omega)) (bac.col _ _ _ j2 i1 k0 (by omega))
    (cba.col _ _ _ k1 j0 i2 (by omega)) (h.col _ _ _ i0 j2 k1 (by omega))
    (cab.col _ _ _ k2 i1 j0 (by omega)) (bca.col _ _ _ j1 k0 i2 (by omega))
    (acb.ab _ _ i0 k2) (h.ab _ _ i0 j1) (cba.ab _ _ k2 j1) (bac.ab _ _ j2 i1) (bca.ab _ _ j2 k0)
    (acb.ab _ _ i1 k0) (cba.ab _ _ k1 j0)
    (h.oc _ _ (k+1) _ i0 j2 k1 k2 (by omega) (by omega))
    (cab.ob _ _ j _ k2 i1 j0 i0 (by omega) (by omega))
    (bca.oc _ _ (i-1) _ j1 k0 i2 i0 (by omega) (by omega))
    (acb.oc _ _ (j+1) _ i0 k2 j1 j2 (by omega) (by omega))
    (acb.oa _ _ (j+1) _ i0 k2 j1 i1 (by omega) (by omega))
    (acb.ob _ _ (j+1) _ i0 k2 j1 k0 (by omega) (by omega))
    (acb.ob _ _ (j+1) _ i0 k2 j1 k1 (by omega) (by omega))
    (acb.oc _ _ (j+1) _ i0 k2 j1 j0 (by omega) (by omega))
    (bac.oc _ _ k _ j2 i1 k0 k1 (by omega) (by omega))
    (bac.oa _ _ k _ j2 i1 k0 j0 (by omega) (by omega))
    a0 c2 b1 b2 a1 c0 c1 b0

/-- `F` vanishes at the fifteen points -/
def Van (F : V → ℝ) (a b c : ℤ → V) : Prop := ∀ i, R i → F (a i) = 0 ∧ F (b i) = 0 ∧ F (c i) = 0

/-- the nine points around the middle give all fifteen, once one more point is there -/
lemma Hex.spread {a b c : ℤ → V} (h : Hex a b c) {F : V → ℝ} (hF : F ∈ M 3)
    (ha : ∀ i, -1 ≤ i → i ≤ 2 → F (a i) = 0) (hb : ∀ i, -1 ≤ i → i ≤ 1 → F (b i) = 0)
    (hc : ∀ i, -1 ≤ i → i ≤ 1 → F (c i) = 0) : Van F a b c := by
  have b2' : F (b (-2)) = 0 := h.rot.last hF (-1) 0 1 (by omega) (by omega) (by omega) (by omega)
    (hb _ (by omega) (by omega)) (hb _ (by omega) (by omega)) (hc _ (by omega) (by omega))
    (hc _ (by omega) (by omega)) (hc _ (by omega) (by omega)) (ha _ (by omega) (by omega))
    (ha _ (by omega) (by omega)) (ha _ (by omega) (by omega)) (-2) (by norm_num)
  have c2' : F (c (-2)) = 0 := h.rot.rot.last hF (-1) 1 0 (by omega) (by omega) (by omega) (by omega)
    (hc _ (by omega) (by omega)) (hc _ (by omega) (by omega)) (ha _ (by omega) (by omega))
    (ha _ (by omega) (by omega)) (ha _ (by omega) (by omega)) (hb _ (by omega) (by omega))
    (hb _ (by omega) (by omega)) (hb _ (by omega) (by omega)) (-2) (by norm_num)
  have c2 : F (c 2) = 0 := by
    simpa using h.neg.rot.rot.last hF (-1) 0 1 (by omega) (by omega) (by omega) (by omega)
      (hc _ (by omega) (by omega)) (hc _ (by omega) (by omega)) (ha _ (by omega) (by omega))
      (ha _ (by omega) (by omega)) (ha _ (by omega) (by omega)) (hb _ (by omega) (by omega)) b2'
      (hb _ (by omega) (by omega)) (-2) (by norm_num)
  have b2 : F (b 2) = 0 := by
    simpa using h.neg.rot.last hF (-1) 1 0 (by omega) (by omega) (by omega) (by omega)
      (hb _ (by omega) (by omega)) (hb _ (by omega) (by omega)) (hc _ (by omega) (by omega)) c2'
      (hc _ (by omega) (by omega)) (ha _ (by omega) (by omega)) (ha _ (by omega) (by omega))
      (ha _ (by omega) (by omega)) (-2) (by norm_num)
  have a2 : F (a (-2)) = 0 := h.last hF (-1) 1 0 (by omega) (by omega) (by omega) (by omega)
    (ha _ (by omega) (by omega)) (ha _ (by omega) (by omega)) (hb _ (by omega) (by omega)) b2
    (hb _ (by omega) (by omega)) (hc _ (by omega) (by omega)) (hc _ (by omega) (by omega))
    (hc _ (by omega) (by omega)) (-2) (by norm_num)
  intro i hi
  unfold R at hi
  have : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · exact ⟨a2, b2', c2'⟩
  · exact ⟨ha _ (by omega) (by omega), hb _ (by omega) (by omega), hc _ (by omega) (by omega)⟩
  · exact ⟨ha _ (by omega) (by omega), hb _ (by omega) (by omega), hc _ (by omega) (by omega)⟩
  · exact ⟨ha _ (by omega) (by omega), hb _ (by omega) (by omega), hc _ (by omega) (by omega)⟩
  · exact ⟨ha _ (by omega) (by omega), b2, c2⟩

/-- **A cubic through the fifteen points.** -/
lemma Hex.exists_cubic {a b c : ℤ → V} (h : Hex a b c) : ∃ F ∈ M 3, F ≠ 0 ∧ Van F a b c := by
  classical
  obtain ⟨F, hF, h0, h1⟩ := exists_form (d := 3)
    ![a 0, a 1, a 2, b (-1), b 0, b 1, c (-1), c 0, c 1] (by rw [fr3]; norm_num)
  refine ⟨F, hF, h0, ?_⟩
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  have b0 := h1 3
  have b1 := h1 4
  have b2 := h1 5
  have c0 := h1 6
  have c1 := h1 7
  have c2 := h1 8
  simp at a0 a1 a2 b0 b1 b2 c0 c1 c2
  have am : F (a (-1)) = 0 := h.last hF 0 0 0 (by omega) (by omega) (by omega) (by omega) a0 a1 b1 b2 b0
    c1 c2 c0 _ (by norm_num)
  refine h.spread hF ?_ ?_ ?_
  · intro i h1 h2
    have : i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> assumption
  · intro i h1 h2
    have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  · intro i h1 h2
    have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl | rfl <;> assumption

/-- three triples disjoint from a given one -/
lemma three_disj {i j k : ℤ} (hi : R i) (hj : R j) (hk : R k) (h : i + j + k = 0) :
    ∃ i1 j1 k1 i2 j2 k2 i3 j3 k3 : ℤ, (R i1 ∧ R j1 ∧ R k1 ∧ R i2 ∧ R j2 ∧ R k2 ∧ R i3 ∧ R j3 ∧ R k3) ∧
      (i1 + j1 + k1 = 0 ∧ i2 + j2 + k2 = 0 ∧ i3 + j3 + k3 = 0) ∧
      (i1 ≠ i ∧ j1 ≠ j ∧ k1 ≠ k ∧ i2 ≠ i ∧ j2 ≠ j ∧ k2 ≠ k ∧ i3 ≠ i ∧ j3 ≠ j ∧ k3 ≠ k) ∧
      ((i1 ≠ i2 ∨ j1 ≠ j2) ∧ (i1 ≠ i3 ∨ j1 ≠ j3) ∧ (i2 ≠ i3 ∨ j2 ≠ j3)) := by
  unfold R at *
  obtain rfl : k = -i - j := by omega
  have hi' : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl
  · exfalso; omega
  · exfalso; omega
  · exact ⟨(-1), 1, 0, (-1), 2, (-1), 0, (-1), 1, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-1), (-1), 2, (-1), 2, (-1), 0, (-2), 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-1), (-1), 2, (-1), 0, 1, 0, (-2), 2, by decide, by decide, by decide, by decide⟩
  · exfalso; omega
  · exact ⟨(-2), 1, 1, (-2), 2, 0, 0, 0, 0, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 2, 0, 0, (-2), 2, 0, 1, (-1), by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 0, 2, 0, (-2), 2, 0, (-1), 1, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 0, 2, (-2), 1, 1, 0, (-2), 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 1, 1, (-2), 2, 0, (-1), 0, 1, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 0, 2, (-2), 2, 0, (-1), 1, 0, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 1, 1, (-1), (-1), 2, (-1), 2, (-1), by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 0, 2, (-2), 2, 0, (-1), (-1), 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 0, 2, (-2), 1, 1, (-1), (-1), 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 0, 2, (-2), 2, 0, (-1), (-1), 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 0, 2, (-2), 1, 1, (-1), 0, 1, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 1, 1, (-2), 2, 0, (-1), (-1), 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 0, 2, (-2), 2, 0, (-1), (-1), 2, by decide, by decide, by decide, by decide⟩
  · exfalso; omega
  · exact ⟨(-2), 0, 2, (-2), 1, 1, (-1), (-1), 2, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 0, 2, (-2), 1, 1, (-2), 2, 0, by decide, by decide, by decide, by decide⟩
  · exact ⟨(-2), 1, 1, (-2), 2, 0, (-1), (-1), 2, by decide, by decide, by decide, by decide⟩
  · exfalso; omega
  · exfalso; omega

/-- three collinear points on a form of degree two with a conic: impossible -/
lemma no_line_on_conic {Q : V → ℝ} (hQ : Q ∈ M 2) (hn : NoLine Q) {x y z : V} (hxy : cr x y ≠ 0)
    (hxz : cr x z ≠ 0) (hyz : cr y z ≠ 0) (hc : D x y z = 0) (h1 : Q x = 0) (h2 : Q y = 0)
    (h3 : Q z = 0) : False :=
  hn.not_line hxy (fun v hv => quad_line hQ hxy hxz hyz hc h1 h2 h3 v hv)

/-- two linear forms with two common zeros -/
lemma two_zeros {l m : V} (hl : l ≠ 0) {x y : V} (hxy : cr x y ≠ 0) (lx : lin l x = 0) (ly : lin l y = 0)
    (mx : lin m x = 0) (my : lin m y = 0) (v : V) (hv : lin l v = 0) : lin m v = 0 :=
  lin_line hxy mx my v (D_of_lin hl lx ly hv)

section
variable {a b c : ℤ → V} (h : Hex a b c) {F Q : V → ℝ} {l : V} (hl : l ≠ 0) (hQ : Q ∈ M 2) (F0 : F ≠ 0)
  (e : ∀ v, F v = lin l v * Q v) (hv : Van F a b c)
include h hl hQ F0 e hv

/-- no line of the fifteen points lies on the cubic -/
lemma Hex.no_factor {i j k : ℤ} (hi : R i) (hj : R j) (hk : R k) (s : i + j + k = 0)
    (h1 : lin l (a i) = 0) (h2 : lin l (b j) = 0) : False := by
  have Q0 : Q ≠ 0 := by rintro rfl; apply F0; funext v; rw [e]; simp
  -- the points off this line are on Q
  have off : ∀ v, D (a i) (b j) v ≠ 0 → F v = 0 → Q v = 0 := by
    intro v hv hF
    rw [e] at hF
    refine (mul_eq_zero.mp hF).resolve_left (fun h0 => hv ?_)
    exact D_of_lin hl h1 h2 h0
  have qa : ∀ x, R x → x ≠ i → Q (a x) = 0 := fun x hx hne =>
    off _ (h.oa i j k x hi hj hk hx s hne) (hv x hx).1
  have qb : ∀ x, R x → x ≠ j → Q (b x) = 0 := fun x hx hne =>
    off _ (h.ob i j k x hi hj hk hx s hne) (hv x hx).2.1
  have qc : ∀ x, R x → x ≠ k → Q (c x) = 0 := fun x hx hne =>
    off _ (h.oc i j k x hi hj hk hx s hne) (hv x hx).2.2
  obtain ⟨i1, j1, k1, i2, j2, k2, i3, j3, k3, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩, ⟨s1, s2, s3⟩,
    ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩, ⟨d12, d13, d23⟩⟩ := three_disj hi hj hk s
  by_cases hn : NoLine Q
  · exact no_line_on_conic hQ hn (h.ab i1 j1 r1 r2) (cr_ne_swap (h.ca k1 i1 r3 r1)) (h.bc j1 k1 r2 r3)
      (h.col i1 j1 k1 r1 r2 r3 s1) (qa _ r1 n1) (qb _ r2 n2) (qc _ r3 n3)
  · obtain ⟨m, n, hm, hn, e'⟩ := not_noLine hQ Q0 hn
    -- a line of three points on Q is m or n
    have key : ∀ x y z, R x → R y → R z → x + y + z = 0 → Q (a x) = 0 → Q (b y) = 0 → Q (c z) = 0 →
        (lin m (a x) = 0 ∧ lin m (b y) = 0 ∧ lin m (c z) = 0) ∨
        (lin n (a x) = 0 ∧ lin n (b y) = 0 ∧ lin n (c z) = 0) := by
      intro x y z hx hy hz hs q1 q2 q3
      rw [e'] at q1 q2 q3
      have L1 : ∀ p : V, lin p (a x) = 0 → lin p (b y) = 0 → lin p (c z) = 0 := fun p p1 p2 =>
        lin_line (h.ab x y hx hy) p1 p2 _ (h.col x y z hx hy hz hs)
      have L2 : ∀ p : V, lin p (b y) = 0 → lin p (c z) = 0 → lin p (a x) = 0 := fun p p1 p2 =>
        lin_line (h.bc y z hy hz) p1 p2 _ (by rw [D_rot]; exact h.col x y z hx hy hz hs)
      have L3 : ∀ p : V, lin p (c z) = 0 → lin p (a x) = 0 → lin p (b y) = 0 := fun p p1 p2 =>
        lin_line (h.ca z x hz hx) p1 p2 _ (by rw [D_rot, D_rot]; exact h.col x y z hx hy hz hs)
      rcases mul_eq_zero.mp q1 with q1 | q1 <;> rcases mul_eq_zero.mp q2 with q2 | q2 <;>
        rcases mul_eq_zero.mp q3 with q3 | q3
      · exact Or.inl ⟨q1, q2, q3⟩
      · exact Or.inl ⟨q1, q2, L1 m q1 q2⟩
      · exact Or.inl ⟨q1, L3 m q3 q1, q3⟩
      · exact Or.inr ⟨L2 n q2 q3, q2, q3⟩
      · exact Or.inl ⟨L2 m q2 q3, q2, q3⟩
      · exact Or.inr ⟨q1, L3 n q3 q1, q3⟩
      · exact Or.inr ⟨q1, q2, L1 n q1 q2⟩
      · exact Or.inr ⟨q1, q2, q3⟩
    -- two of the triples cannot be on the same line
    have two : ∀ p : V, p ≠ 0 → ∀ x y z x' y' z', R x → R y → R z → R x' → R y' → R z' → x + y + z = 0 →
        x' + y' + z' = 0 → (x ≠ x' ∨ y ≠ y') → lin p (a x) = 0 → lin p (b y) = 0 → lin p (a x') = 0 →
        lin p (b y') = 0 → False := by
      intro p hp x y z x' y' z' hx hy hz hx' hy' hz' s s' hne p1 p2 p3 p4
      rcases hne with hne | hne
      · exact h.oa x y z x' hx hy hz hx' s (Ne.symm hne) (D_of_lin hp p1 p2 p3)
      · exact h.ob x y z y' hx hy hz hy' s (Ne.symm hne) (D_of_lin hp p1 p2 p4)
    have K1 := key i1 j1 k1 r1 r2 r3 s1 (qa _ r1 n1) (qb _ r2 n2) (qc _ r3 n3)
    have K2 := key i2 j2 k2 r4 r5 r6 s2 (qa _ r4 n4) (qb _ r5 n5) (qc _ r6 n6)
    have K3 := key i3 j3 k3 r7 r8 r9 s3 (qa _ r7 n7) (qb _ r8 n8) (qc _ r9 n9)
    rcases K1 with ⟨x1, x2, -⟩ | ⟨x1, x2, -⟩ <;> rcases K2 with ⟨y1, y2, -⟩ | ⟨y1, y2, -⟩ <;>
      rcases K3 with ⟨z1, z2, -⟩ | ⟨z1, z2, -⟩
    · exact two m hm _ _ _ _ _ _ r1 r2 r3 r4 r5 r6 s1 s2 d12 x1 x2 y1 y2
    · exact two m hm _ _ _ _ _ _ r1 r2 r3 r4 r5 r6 s1 s2 d12 x1 x2 y1 y2
    · exact two m hm _ _ _ _ _ _ r1 r2 r3 r7 r8 r9 s1 s3 d13 x1 x2 z1 z2
    · exact two n hn _ _ _ _ _ _ r4 r5 r6 r7 r8 r9 s2 s3 d23 y1 y2 z1 z2
    · exact two m hm _ _ _ _ _ _ r4 r5 r6 r7 r8 r9 s2 s3 d23 y1 y2 z1 z2
    · exact two n hn _ _ _ _ _ _ r1 r2 r3 r7 r8 r9 s1 s3 d13 x1 x2 z1 z2
    · exact two n hn _ _ _ _ _ _ r1 r2 r3 r4 r5 r6 s1 s2 d12 x1 x2 y1 y2
    · exact two n hn _ _ _ _ _ _ r1 r2 r3 r4 r5 r6 s1 s2 d12 x1 x2 y1 y2

end

end DME
