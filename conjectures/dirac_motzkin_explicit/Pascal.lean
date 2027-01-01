import conjectures.dirac_motzkin_explicit.Cover

/-! Pascal's theorem gives the line of a patch from five points of the conic. -/

namespace DME

open Classical

lemma prop_of_cr {x y : V} (hx : x ≠ 0) (h : cr x y = 0) : ∃ c : ℝ, y = c • x := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [cr] at h0 h1 h2
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra hc; push Not at hc; exact hx (funext hc)
  refine ⟨y i / x i, funext fun j => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

lemma D_cr1 (x y w : V) : D x y (cr (cr x y) w) = 0 := by
  rw [← lin_cr, show lin (cr x y) (cr (cr x y) w) = D (cr x y) w (cr x y) by rw [← lin_cr]; simp [lin]; ring, D_left]
lemma D_cr2 (x y w : V) : D x y (cr w (cr x y)) = 0 := by
  rw [← lin_cr, show lin (cr x y) (cr w (cr x y)) = D w (cr x y) (cr x y) by rw [← lin_cr]; simp [lin]; ring, D_right]

section
variable {Q : V → ℝ} (hQ : Q ∈ M 2) (hn : NoLine Q)
include hQ hn

lemma conic_D {x y z : V} (hxy : cr x y ≠ 0) (hxz : cr x z ≠ 0) (hyz : cr y z ≠ 0) (h1 : Q x = 0) (h2 : Q y = 0)
    (h3 : Q z = 0) : D x y z ≠ 0 := fun h0 => no_line_on_conic hQ hn hxy hxz hyz h0 h1 h2 h3

/-- a chord meets the conic in its two ends only -/
lemma chord_only {x y v : V} (hxy : cr x y ≠ 0) (h1 : Q x = 0) (h2 : Q y = 0) (hv : D x y v = 0) (h3 : Q v = 0) :
    (∃ c : ℝ, v = c • x) ∨ ∃ c : ℝ, v = c • y := by
  obtain ⟨hx, hy⟩ := ne_zero_of_cr hxy
  by_cases a : cr x v = 0
  · exact Or.inl (prop_of_cr hx a)
  by_cases b : cr y v = 0
  · exact Or.inr (prop_of_cr hy b)
  exact absurd hv (conic_D hQ hn hxy a b h1 h2 h3)

/-- the crossing of two chords with four different ends -/
lemma cross {x y z w : V} (hxy : cr x y ≠ 0) (hzw : cr z w ≠ 0) (hxz : cr x z ≠ 0) (hxw : cr x w ≠ 0)
    (hyz : cr y z ≠ 0) (hyw : cr y w ≠ 0) (h1 : Q x = 0) (h2 : Q y = 0) (h3 : Q z = 0) (h4 : Q w = 0) :
    cr (cr x y) (cr z w) ≠ 0 ∧ Q (cr (cr x y) (cr z w)) ≠ 0 := by
  have hp : cr (cr x y) (cr z w) ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := prop_of_cr hxy h0
    have e : D z w z = c * D x y z := by rw [← lin_cr, hc, lin_smul_left, lin_cr]
    rw [D_left] at e
    have c0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hzw hc
    exact conic_D hQ hn hxy hxz hyz h1 h2 h3 ((mul_eq_zero.mp e.symm).resolve_left c0)
  refine ⟨hp, fun h0 => ?_⟩
  have e2 := D_cr2 z w (cr x y)
  rcases chord_only hQ hn hxy h1 h2 (D_cr1 x y (cr z w)) h0 with ⟨c, hc⟩ | ⟨c, hc⟩
  · have c0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hp hc
    rw [hc, ← lin_cr, lin_smul, lin_cr] at e2
    exact conic_D hQ hn hzw (cr_ne_swap hxz) (cr_ne_swap hxw) h3 h4 h1 ((mul_eq_zero.mp e2).resolve_left c0)
  · have c0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hp hc
    rw [hc, ← lin_cr, lin_smul, lin_cr] at e2
    exact conic_D hQ hn hzw (cr_ne_swap hyz) (cr_ne_swap hyw) h3 h4 h2 ((mul_eq_zero.mp e2).resolve_left c0)

/-- **Pascal.** The line of the patch goes through this crossing of two chords. -/
lemma pascal {l : V} {a b c : ℤ → V} (h : Hex a b c) (f : Fam l Q a b c) :
    lin l (cr (cr (b 1) (b (-2))) (cr (b 0) (b (-1)))) = 0 := by
  have r0 : R 0 := by unfold R; omega
  have r1 : R 1 := by unfold R; omega
  have m1 : R (-1) := by unfold R; omega
  have m2 : R (-2) := by unfold R; omega
  have Fm : (fun v => lin l v * Q v) ∈ M 3 := M_cast (a := 1 + 2) (by norm_num) (mul_mem (lin_mem l) hQ)
  have qb : ∀ i, R i → Q (b i) = 0 := fun i hi => (f i hi).2.1.2
  have qc : ∀ i, R i → Q (c i) = 0 := fun i hi => (f i hi).2.2.2
  have za : ∀ i, R i → lin l (a i) * Q (a i) = 0 := fun i hi => by rw [(f i hi).1.1, zero_mul]
  have zb : ∀ i, R i → lin l (b i) * Q (b i) = 0 := fun i hi => by rw [qb i hi, mul_zero]
  have zc : ∀ i, R i → lin l (c i) * Q (c i) = 0 := fun i hi => by rw [qc i hi, mul_zero]
  have key := grid (F := fun v => lin l v * Q v) Fm (x1 := c (-1)) (x2 := a 1) (x3 := b 0) (y1 := a 0) (y2 := c 1)
    (y3 := b (-1)) (z1 := b 1) (z2 := b (-2)) (z3 := cr (cr (b 1) (b (-2))) (cr (b 0) (b (-1))))
    (by have := h.rot.rot.col (-1) 1 0 m1 r1 r0 (by omega); exact this)
    (by have := h.rot.rot.col 1 0 (-1) r1 r0 m1 (by omega); rw [D_swap, this, neg_zero])
    (D_cr1 _ _ _)
    (by have := h.rot.rot.col (-1) 0 1 m1 r0 r1 (by omega); exact this)
    (by have := h.rot.rot.col 1 1 (-2) r1 r1 m2 (by omega); rw [D_swap, this, neg_zero])
    (D_cr2 _ _ _)
    (h.ca _ _ m1 r1) (cr_ne_swap (h.bc _ _ r0 m1)) (h.ab _ _ r1 r0)
    (cr_ne_swap (h.ca _ _ r1 r0)) (h.ab _ _ r0 m1) (cr_ne_swap (h.bc _ _ m1 r1)) (h.bb _ _ r1 m2 (by omega))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (zc _ m1) (za _ r1) (zb _ r0) (za _ r0) (zc _ r1) (zb _ m1) (zb _ r1) (zb _ m2)
  · rcases mul_eq_zero.mp key with k | k
    · exact k
    · exact absurd k (cross hQ hn (h.bb _ _ r1 m2 (by omega)) (h.bb _ _ r0 m1 (by omega)) (h.bb _ _ r1 r0 (by omega))
        (h.bb _ _ r1 m1 (by omega)) (h.bb _ _ m2 r0 (by omega)) (h.bb _ _ m2 m1 (by omega)) (qb _ r1) (qb _ m2) (qb _ r0)
        (qb _ m1)).2
  · -- c(-1) a0 a1
    exact h.rot.rot.ob (-1) 0 1 1 m1 r0 r1 r1 (by omega) (by omega)
  · -- a1 c1 c(-1)
    have := h.rot.rot.oa 1 1 (-2) (-1) r1 r1 m2 m1 (by omega) (by omega)
    rw [D_swap]; exact neg_ne_zero.mpr this
  · -- b0 b(-1) c(-1)
    exact conic_D hQ hn (h.bb _ _ r0 m1 (by omega)) (h.bc _ _ r0 m1) (h.bc _ _ m1 m1) (qb _ r0) (qb _ m1) (qc _ m1)
  · exact h.rot.rot.ob (-1) 1 0 0 m1 r1 r0 r0 (by omega) (by omega)
  · exact h.rot.rot.oa (-1) 1 0 1 m1 r1 r0 r1 (by omega) (by omega)
  · exact h.rot.rot.oc (-1) 1 0 (-1) m1 r1 r0 m1 (by omega) (by omega)
  · exact h.rot.rot.oc (-1) 1 0 1 m1 r1 r0 r1 (by omega) (by omega)
  · exact h.rot.rot.oc (-1) 1 0 (-2) m1 r1 r0 m2 (by omega) (by omega)
  · have := h.rot.rot.oc 1 0 (-1) 1 r1 r0 m1 r1 (by omega) (by omega)
    rw [D_swap]; exact neg_ne_zero.mpr this
  · have := h.rot.rot.oc 1 0 (-1) (-2) r1 r0 m1 m2 (by omega) (by omega)
    rw [D_swap]; exact neg_ne_zero.mpr this

/-- **Five points of the conic know the line.** -/
lemma same_line {l l' : V} (hl : l ≠ 0) {a b c a' b' c' : ℤ → V} (h : Hex a b c) (f : Fam l Q a b c)
    (h' : Hex a' b' c') (f' : Fam l' Q a' b' c') (e : ∀ i, R i → b' i = b i) : ∃ r : ℝ, l' = r • l := by
  have r0 : R 0 := by unfold R; omega
  have r1 : R 1 := by unfold R; omega
  have r2 : R 2 := by unfold R; omega
  have m1 : R (-1) := by unfold R; omega
  have m2 : R (-2) := by unfold R; omega
  have qb : ∀ i, R i → Q (b i) = 0 := fun i hi => (f i hi).2.1.2
  have p1 := pascal hQ hn h f
  have p1' := pascal hQ hn h' f'
  have p2 := pascal hQ hn h.neg (fun i hi => f (-i) (R_neg hi))
  have p2' := pascal hQ hn h'.neg (fun i hi => f' (-i) (R_neg hi))
  rw [e _ r1, e _ m2, e _ r0, e _ m1] at p1'
  simp only [neg_neg, neg_zero] at p2 p2'
  rw [e _ m1, e _ r2, e _ r0, e _ r1] at p2'
  refine prop_of_zeros hl ?_ p1 p2 p1' p2'
  have B := fun i j (hi : R i) (hj : R j) (hne : i ≠ j) => h.bb i j hi hj hne
  have X1 := cross hQ hn (B 1 (-2) r1 m2 (by omega)) (B 0 (-1) r0 m1 (by omega)) (B 1 0 r1 r0 (by omega))
    (B 1 (-1) r1 m1 (by omega)) (B (-2) 0 m2 r0 (by omega)) (B (-2) (-1) m2 m1 (by omega)) (qb _ r1) (qb _ m2) (qb _ r0)
    (qb _ m1)
  have X2 := cross hQ hn (B (-1) 2 m1 r2 (by omega)) (B 0 1 r0 r1 (by omega)) (B (-1) 0 m1 r0 (by omega))
    (B (-1) 1 m1 r1 (by omega)) (B 2 0 r2 r0 (by omega)) (B 2 1 r2 r1 (by omega)) (qb _ m1) (qb _ r2) (qb _ r0)
    (qb _ r1)
  intro h0
  obtain ⟨t, ht⟩ := prop_of_cr X1.1 h0
  -- the second crossing is on both chords through `b 0`
  have d1 : D (b 0) (b (-1)) (cr (cr (b (-1)) (b 2)) (cr (b 0) (b 1))) = 0 := by
    rw [ht, ← lin_cr, lin_smul, lin_cr, D_cr2, mul_zero]
  have d2 : D (b 0) (b 1) (cr (cr (b (-1)) (b 2)) (cr (b 0) (b 1))) = 0 := D_cr2 _ _ _
  have d3 : D (b (-1)) (b 2) (cr (cr (b (-1)) (b 2)) (cr (b 0) (b 1))) = 0 := D_cr1 _ _ _
  obtain ⟨α, β, hab⟩ := col_span (B 0 1 r0 r1 (by omega)) d2
  have hp := X2.1
  rw [hab] at d1 d3 hp
  rw [D_comb, D_left] at d1
  have b0 : β = 0 := by
    have := conic_D hQ hn (B 0 (-1) r0 m1 (by omega)) (B 0 1 r0 r1 (by omega)) (B (-1) 1 m1 r1 (by omega)) (qb _ r0)
      (qb _ m1) (qb _ r1)
    exact (mul_eq_zero.mp (by linarith : β * D (b 0) (b (-1)) (b 1) = 0)).resolve_right this
  rw [b0, D_comb] at d3
  have a0 : α = 0 := by
    have := conic_D hQ hn (B (-1) 2 m1 r2 (by omega)) (B (-1) 0 m1 r0 (by omega)) (B 2 0 r2 r0 (by omega)) (qb _ m1)
      (qb _ r2) (qb _ r0)
    exact (mul_eq_zero.mp (by linarith : α * D (b (-1)) (b 2) (b 0) = 0)).resolve_right this
  apply hp; rw [a0, b0]; simp

end

end DME
