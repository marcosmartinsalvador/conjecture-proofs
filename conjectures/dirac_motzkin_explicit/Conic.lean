import conjectures.dirac_motzkin_explicit.Curves

/-! Conics by a parametrisation; how many points a conic or a line has on a cubic. -/

namespace DME

/-- the form is not zero on any line -/
def NoLine (f : V → ℝ) : Prop := ∀ l : V, l ≠ 0 → ∃ v, lin l v = 0 ∧ f v ≠ 0

/-- pairwise different as points of the projective plane -/
def Indep (T : Finset V) : Prop := ∀ a ∈ T, ∀ b ∈ T, a ≠ b → cr a b ≠ 0

lemma Indep.mono {T U : Finset V} (h : Indep T) (hU : U ⊆ T) : Indep U :=
  fun a ha b hb => h a (hU ha) b (hU hb)

lemma lin_cr (a b v : V) : lin (cr a b) v = D a b v := rfl

lemma NoLine.not_line {f : V → ℝ} (h : NoLine f) {x y : V} (hxy : cr x y ≠ 0)
    (h' : ∀ v, D x y v = 0 → f v = 0) : False := by
  obtain ⟨v, hv, hv'⟩ := h _ hxy
  exact hv' (h' v hv)

lemma cr_self (a : V) : cr a a = 0 := by
  funext i; fin_cases i <;> simp [cr] <;> ring

lemma cr_smul_right (a b : V) (c : ℝ) : cr a (c • b) = c • cr a b := by
  funext i; fin_cases i <;> simp [cr] <;> ring
lemma cr_smul_left (a b : V) (c : ℝ) : cr (c • a) b = c • cr a b := by
  funext i; fin_cases i <;> simp [cr] <;> ring

lemma ne_zero_of_cr {a b : V} (h : cr a b ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by
  constructor <;> rintro rfl <;> apply h <;> funext i <;> fin_cases i <;> simp [cr]

/-- four zeros of a cubic on a line -/
lemma cub_line {f : V → ℝ} (hf : f ∈ M 3) {x y z w : V} (hxy : cr x y ≠ 0) (hxz : cr x z ≠ 0)
    (hyz : cr y z ≠ 0) (hxw : cr x w ≠ 0) (hyw : cr y w ≠ 0) (hzw : cr z w ≠ 0) (hc : D x y z = 0)
    (hc' : D x y w = 0) (h1 : f x = 0) (h2 : f y = 0) (h3 : f z = 0) (h4 : f w = 0) (v : V)
    (hv : D x y v = 0) : f v = 0 := by
  obtain ⟨a, b, rfl⟩ := col_span hxy hc
  obtain ⟨a', b', rfl⟩ := col_span hxy hc'
  obtain ⟨c, d, rfl⟩ := col_span hxy hv
  obtain ⟨B, C, hB⟩ := cub_expand hf x y
  rw [hB, h1, h2] at h3 h4 ⊢
  have ha : a ≠ 0 := by
    rintro rfl; apply hyz; have := cr_comb x y 0 1 0 b; simpa using this
  have hb : b ≠ 0 := by
    rintro rfl; apply hxz; have := cr_comb x y 1 0 a 0; simpa using this
  have ha' : a' ≠ 0 := by
    rintro rfl; apply hyw; have := cr_comb x y 0 1 0 b'; simpa using this
  have hb' : b' ≠ 0 := by
    rintro rfl; apply hxw; have := cr_comb x y 1 0 a' 0; simpa using this
  have hd : a * b' - b * a' ≠ 0 := by
    intro h; apply hzw; rw [cr_comb, h, zero_smul]
  have e1 : a * B + b * C = 0 := by
    have : a * b * (a * B + b * C) = 0 := by linear_combination h3
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha hb)
  have e2 : a' * B + b' * C = 0 := by
    have : a' * b' * (a' * B + b' * C) = 0 := by linear_combination h4
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha' hb')
  have hC : C = 0 := by
    have : (a * b' - b * a') * C = 0 := by linear_combination a * e2 - a' * e1
    exact (mul_eq_zero.mp this).resolve_left hd
  have hB : B = 0 := by
    rw [hC] at e1; simp at e1; exact e1.resolve_left ha
  rw [hB, hC]; ring

lemma four_of_card {T : Finset V} (h : 3 < T.card) : ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, ∃ w ∈ T,
    x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have : 2 < (T.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy, z, hz, w, hw, h1, h2, h3⟩ := Finset.two_lt_card.mp this
  rw [Finset.mem_erase] at hy hz hw
  exact ⟨x, hx, y, hy.2, z, hz.2, w, hw.2, hy.1.symm, hz.1.symm, hw.1.symm, h1, h2, h3⟩

lemma D_of_lin {l : V} (hl : l ≠ 0) {x y z : V} (hx : lin l x = 0) (hy : lin l y = 0)
    (hz : lin l z = 0) : D x y z = 0 := by
  -- the determinant times l vanishes
  have e : ∀ i, l i * D x y z = 0 := by
    intro i
    simp only [lin] at hx hy hz
    simp only [D_eq]
    fin_cases i
    · simp only [Fin.zero_eta]
      linear_combination (y 1 * z 2 - y 2 * z 1) * hx - (x 1 * z 2 - x 2 * z 1) * hy
        + (x 1 * y 2 - x 2 * y 1) * hz
    · simp only [Fin.mk_one]
      linear_combination -(y 0 * z 2 - y 2 * z 0) * hx + (x 0 * z 2 - x 2 * z 0) * hy
        - (x 0 * y 2 - x 2 * y 0) * hz
    · simp only [Fin.reduceFinMk]
      linear_combination (y 0 * z 1 - y 1 * z 0) * hx - (x 0 * z 1 - x 1 * z 0) * hy
        + (x 0 * y 1 - x 1 * y 0) * hz
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hl
  exact (mul_eq_zero.mp (e i)).resolve_left hi

/-- a line has at most three points on a cubic -/
lemma line_cub_le {f : V → ℝ} (hf : f ∈ M 3) (hn : NoLine f) {l : V} (hl : l ≠ 0) {T : Finset V}
    (hT : Indep T) (h0 : ∀ t ∈ T, f t = 0) (hl0 : ∀ t ∈ T, lin l t = 0) : T.card ≤ 3 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y, hy, z, hz, w, hw, h1, h2, h3, h4, h5, h6⟩ := four_of_card hc
  exact hn.not_line (hT x hx y hy h1) (cub_line hf (hT x hx y hy h1) (hT x hx z hz h2)
    (hT y hy z hz h4) (hT x hx w hw h3) (hT y hy w hw h5) (hT z hz w hw h6)
    (D_of_lin hl (hl0 x hx) (hl0 y hy) (hl0 z hz)) (D_of_lin hl (hl0 x hx) (hl0 y hy) (hl0 w hw))
    (h0 x hx) (h0 y hy) (h0 z hz) (h0 w hw))

/-- the curve -/
def gam (g1 g2 g3 : V) (s : ℝ) : V := s ^ 2 • g1 + s • g2 + g3

/-- a parametrisation of a conic -/
structure Par (Q : V → ℝ) (g1 g2 g3 : V) : Prop where
  ind : D g1 g2 g3 ≠ 0
  z1 : Q g1 = 0
  zs : ∀ s, Q (gam g1 g2 g3 s) = 0
  all : ∀ v, Q v = 0 → (∃ c : ℝ, v = c • g1) ∨ ∃ c s : ℝ, v = c • gam g1 g2 g3 s

lemma basis_span {a b c : V} (h : D a b c ≠ 0) (v : V) : ∃ x y z : ℝ, v = x • a + y • b + z • c := by
  refine ⟨D v b c / D a b c, D a v c / D a b c, D a b v / D a b c, ?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  simp only [D_eq]
  fin_cases i <;> simp <;> ring

lemma basis_ind {a b c : V} (h : D a b c ≠ 0) {x y z : ℝ} (h0 : x • a + y • b + z • c = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have e : ∀ u v w : V, D u v (x • a + y • b + z • c) = x * D u v a + y * D u v b + z * D u v c := by
    intro u v w; rw [← one_smul ℝ (x • a + y • b), D_comb, D_comb]; ring
  refine ⟨?_, ?_, ?_⟩
  · have := e b c 0
    have h2 : D b c 0 = 0 := by simp [D_eq]
    rw [h0, h2, D_left, D_right, D_rot a b c] at this
    have h3 : x * D a b c = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_right h
  · have := e c a 0
    have h2 : D c a 0 = 0 := by simp [D_eq]
    rw [h0, h2, D_left, D_right, D_rot b c a, D_rot a b c] at this
    have h3 : y * D a b c = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_right h
  · have := e a b 0
    have h2 : D a b 0 = 0 := by simp [D_eq]
    rw [h0, h2, D_left, D_right] at this
    have h3 : z * D a b c = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_right h

lemma exists_off {a b : V} (h : cr a b ≠ 0) : ∃ w, D a b w ≠ 0 := by
  obtain ⟨w, hw⟩ := lin_ne h
  exact ⟨w, by show lin (cr a b) w ≠ 0; rw [hw]; exact one_ne_zero⟩

lemma quad_expand3 {f : V → ℝ} (hf : f ∈ M 2) (p q w : V) :
    ∃ A B C : ℝ, ∀ x y z : ℝ, f (x • p + y • w + z • q) =
      x ^ 2 * f p + y ^ 2 * f w + z ^ 2 * f q + x * z * A + x * y * B + y * z * C := by
  refine M_ind (p := fun f => ∃ A B C : ℝ, ∀ x y z : ℝ, f (x • p + y • w + z • q) =
      x ^ 2 * f p + y ^ 2 * f w + z ^ 2 * f q + x * z * A + x * y * B + y * z * C) ?_ ?_ ?_ ?_ hf
  · rintro ⟨i, j, k⟩ he
    simp only at he
    have : (i = 2 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 2 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 2) ∨
      (i = 1 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 1) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨2 * p 0 * q 0, 2 * p 0 * w 0, 2 * w 0 * q 0, fun x y z => by simp [mono]; ring⟩
    · exact ⟨2 * p 1 * q 1, 2 * p 1 * w 1, 2 * w 1 * q 1, fun x y z => by simp [mono]; ring⟩
    · exact ⟨2 * p 2 * q 2, 2 * p 2 * w 2, 2 * w 2 * q 2, fun x y z => by simp [mono]; ring⟩
    · exact ⟨p 0 * q 1 + p 1 * q 0, p 0 * w 1 + p 1 * w 0, w 0 * q 1 + w 1 * q 0,
        fun x y z => by simp [mono]; ring⟩
    · exact ⟨p 0 * q 2 + p 2 * q 0, p 0 * w 2 + p 2 * w 0, w 0 * q 2 + w 2 * q 0,
        fun x y z => by simp [mono]; ring⟩
    · exact ⟨p 1 * q 2 + p 2 * q 1, p 1 * w 2 + p 2 * w 1, w 1 * q 2 + w 2 * q 1,
        fun x y z => by simp [mono]; ring⟩
  · exact ⟨0, 0, 0, fun x y z => by simp⟩
  · rintro f g ⟨A, B, C, h⟩ ⟨A', B', C', h'⟩
    exact ⟨A + A', B + B', C + C', fun x y z => by simp only [Pi.add_apply, h, h']; ring⟩
  · rintro c f ⟨A, B, C, h⟩
    exact ⟨c * A, c * B, c * C, fun x y z => by simp only [Pi.smul_apply, smul_eq_mul, h]; ring⟩

lemma par_of {Q : V → ℝ} (hQ : Q ∈ M 2) (hn : NoLine Q) {p q : V} (hpq : cr p q ≠ 0)
    (hp : Q p = 0) (hq : Q q = 0) : ∃ g2 g3, Par Q p g2 g3 ∧ ∃ c : ℝ, g3 = c • q := by
  obtain ⟨w0, hw0⟩ := exists_off hpq
  obtain ⟨A, B, C, h⟩ := quad_expand3 hQ p q w0
  simp only [hp, hq, mul_zero, zero_add, add_zero] at h
  have hA : A ≠ 0 := by
    rintro rfl
    refine hn.not_line hpq (fun v hv => ?_)
    obtain ⟨a, b, rfl⟩ := col_span hpq hv
    have := h a 0 b
    simpa using this
  set w := w0 - (C / A) • p - (B / A) • q with hw
  have h' : ∀ x y z : ℝ, Q (x • p + y • w + z • q) = y ^ 2 * Q w + x * z * A := by
    intro x y z
    have e1 : x • p + y • w + z • q = (x - y * (C / A)) • p + y • w0 + (z - y * (B / A)) • q := by
      rw [hw]; module
    have e2 : w = (-(C / A)) • p + (1 : ℝ) • w0 + (-(B / A)) • q := by rw [hw]; module
    rw [e1, h, e2, h]; field_simp; ring
  have hDw : D p w q ≠ 0 := by
    have : D p w q = - D p q w0 := by
      rw [hw]; simp only [D_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; exact neg_ne_zero.mpr hw0
  have hqw : cr q w ≠ 0 := by
    intro h0
    apply hDw
    have : D p w q = - D q w p := by simp only [D_eq]; ring
    rw [this, D, h0]; simp [lin]
  have hW : Q w ≠ 0 := by
    intro h0
    refine hn.not_line hqw (fun v hv => ?_)
    obtain ⟨a, b, rfl⟩ := col_span hqw hv
    have := h' 0 b a
    rw [h0] at this
    have e : a • q + b • w = (0:ℝ) • p + b • w + a • q := by module
    rw [e, this]; ring
  set k := - Q w / A with hk
  have hk0 : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr hW) hA
  have hkA : k * A = - Q w := by rw [hk]; field_simp
  refine ⟨w, k • q, ⟨?_, hp, ?_, ?_⟩, k, rfl⟩
  · have := D_comb p w q 0 k 0
    have e : D p w (k • q) = k * D p w q := by
      simp only [D_eq, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact mul_ne_zero hk0 hDw
  · intro s
    have := h' (s ^ 2) s k
    unfold gam
    rw [this]; linear_combination s ^ 2 * hkA
  · intro v hv
    obtain ⟨x, y, z, rfl⟩ := basis_span hDw v
    rw [h'] at hv
    by_cases hz : z = 0
    · left
      subst hz
      have : y = 0 := by
        have : y ^ 2 * Q w = 0 := by linarith
        exact pow_eq_zero_iff (two_ne_zero) |>.mp ((mul_eq_zero.mp this).resolve_right hW)
      exact ⟨x, by rw [this]; module⟩
    · right
      refine ⟨z / k, y / (z / k), ?_⟩
      have hx : x = (z / k) * (y / (z / k)) ^ 2 := by
        field_simp
        apply mul_left_cancel₀ hA
        linear_combination hv - y ^ 2 * hkA
      unfold gam
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← hx]
      congr 2
      · congr 1; field_simp
      · field_simp

lemma cr_gam {g1 g2 g3 : V} (h : D g1 g2 g3 ≠ 0) {s t : ℝ} (hst : s ≠ t) :
    cr (gam g1 g2 g3 s) (gam g1 g2 g3 t) ≠ 0 := by
  intro h0
  have e : ∀ w, D (gam g1 g2 g3 s) (gam g1 g2 g3 t) w = 0 := by
    intro w; rw [D, h0]; simp [lin]
  have h1 := e g1
  have h2 : D (gam g1 g2 g3 s) (gam g1 g2 g3 t) g1 = (s - t) * D g1 g2 g3 := by
    unfold gam; simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h2] at h1
  rcases mul_eq_zero.mp h1 with h3 | h3
  · exact hst (sub_eq_zero.mp h3)
  · exact h h3

/-- three points of the curve -/
lemma D_gam (g1 g2 g3 : V) (s t u : ℝ) : D (gam g1 g2 g3 s) (gam g1 g2 g3 t) (gam g1 g2 g3 u)
    = (s - t) * (t - u) * (s - u) * D g1 g2 g3 := by
  unfold gam; simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- a parametrisation whose point at infinity is not one of finitely many given points -/
lemma par_avoid {Q : V → ℝ} (hQ : Q ∈ M 2) (hn : NoLine Q) {p q : V} (hpq : cr p q ≠ 0)
    (hp : Q p = 0) (hq : Q q = 0) (T : Finset V) : ∃ g1 g2 g3, Par Q g1 g2 g3 ∧
      ∀ v ∈ T, v ≠ 0 → Q v = 0 → ∃ c s : ℝ, c ≠ 0 ∧ v = c • gam g1 g2 g3 s := by
  classical
  obtain ⟨a, b, hab, -⟩ := par_of hQ hn hpq hp hq
  -- a value that is not used
  choose! f hf using fun v (h : ∃ s c : ℝ, v = c • gam p a b s) => h
  obtain ⟨s0, hs0⟩ := (T.image f).exists_notMem
  have hne : cr (gam p a b s0) (gam p a b (s0 + 1)) ≠ 0 := cr_gam hab.ind (by linarith)
  obtain ⟨g2, g3, hg, -⟩ := par_of hQ hn hne (hab.zs _) (hab.zs _)
  refine ⟨_, g2, g3, hg, fun v hv hv0 hQv => ?_⟩
  rcases hg.all v hQv with ⟨c, hc⟩ | ⟨c, s, hc⟩
  · exfalso
    obtain ⟨c', hc'⟩ := hf v ⟨s0, c, hc⟩
    have hc0 : c ≠ 0 := by rintro rfl; apply hv0; rw [hc]; simp
    have hc0' : c' ≠ 0 := by rintro rfl; apply hv0; rw [hc']; simp
    have hfs : f v ≠ s0 := by
      intro h; apply hs0; rw [← h]; exact Finset.mem_image_of_mem f hv
    apply cr_gam hab.ind hfs
    have h1 : cr v v = (c' * c) • cr (gam p a b (f v)) (gam p a b s0) := by
      nth_rewrite 1 [hc']; nth_rewrite 2 [hc]; rw [cr_smul_left, cr_smul_right, smul_smul]
    rw [cr_self] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero hc0' hc0)
  · refine ⟨c, s, ?_, hc⟩
    rintro rfl; apply hv0; rw [hc]; simp

open Polynomial in
/-- too many zeros on a conic -/
lemma conic_zeros {d : ℕ} {f : V → ℝ} (hf : f ∈ M d) (g1 g2 g3 : V) (S : Finset ℝ)
    (hS : d * 2 < S.card) (h : ∀ s ∈ S, f (gam g1 g2 g3 s) = 0) (s : ℝ) :
    f (gam g1 g2 g3 s) = 0 := by
  obtain ⟨r, hr, hr'⟩ := curve_poly hf 2 (fun i => X ^ 2 * C (g1 i) + X * C (g2 i) + C (g3 i))
    (fun i => by compute_degree)
  have e : ∀ t, f (gam g1 g2 g3 t) = r.eval t := by
    intro t; rw [← hr' t]; congr 1; funext i; simp [gam]; ring
  have r0 : r = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' r S
    (fun t ht => by rw [← e t]; exact h t ht) (lt_of_le_of_lt hr hS)
  rw [e, r0]; simp

section
variable {Q : V → ℝ} (hQ : Q ∈ M 2) (hn : NoLine Q) {g1 g2 g3 : V} (hP : Par Q g1 g2 g3)
include hQ hn hP

/-- a point of the chord that is not on the conic -/
lemma chord_ne : ∃ k : ℝ, k ≠ 0 ∧ ∀ a b : ℝ,
    Q (a • gam g1 g2 g3 0 + b • gam g1 g2 g3 1) = a * b * k := by
  obtain ⟨B, hB⟩ := quad_expand hQ (gam g1 g2 g3 0) (gam g1 g2 g3 1)
  refine ⟨B, ?_, fun a b => by rw [hB, hP.zs, hP.zs]; ring⟩
  rintro rfl
  have h01 := cr_gam hP.ind (zero_ne_one (α := ℝ))
  refine hn.not_line h01 (fun v hv => ?_)
  obtain ⟨a, b, rfl⟩ := col_span h01 hv
  rw [hB, hP.zs, hP.zs]; ring

/-- a quadratic form that vanishes on a conic -/
lemma conic_dvd2 {f : V → ℝ} (hf : f ∈ M 2) (h : ∀ s, f (gam g1 g2 g3 s) = 0) :
    ∃ c : ℝ, ∀ v, f v = c * Q v := by
  obtain ⟨k, hk, hk'⟩ := chord_ne hQ hn hP
  have h01 := cr_gam hP.ind (zero_ne_one (α := ℝ))
  obtain ⟨B, hB⟩ := quad_expand hf (gam g1 g2 g3 0) (gam g1 g2 g3 1)
  have hG : (f - (B / k) • Q) ∈ M 2 := sub_mem hf (Submodule.smul_mem _ _ hQ)
  obtain ⟨N, hN, hN'⟩ := lin_dvd (d := 1) h01 hG (fun v hv => by
    obtain ⟨a, b, rfl⟩ := col_span h01 hv
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hB, hk', h, h]; field_simp; ring)
  obtain ⟨n, rfl⟩ := lin_of_mem hN
  have z : ∀ s, s ≠ 0 → s ≠ 1 → lin n (gam g1 g2 g3 s) = 0 := by
    intro s h0 h1
    have := hN' (gam g1 g2 g3 s)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [h, hP.zs, lin_cr, D_gam] at this
    have h2 : (0 - 1) * (1 - s) * (0 - s) * D g1 g2 g3 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) hP.ind
      · exact sub_ne_zero.mpr (Ne.symm h1)
      · exact sub_ne_zero.mpr (Ne.symm h0)
    have h3 : (0 - 1) * (1 - s) * (0 - s) * D g1 g2 g3 * lin n (gam g1 g2 g3 s) = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left h2
  have n0 : n = 0 := by
    by_contra hn0
    have := D_of_lin hn0 (z 2 (by norm_num) (by norm_num)) (z 3 (by norm_num) (by norm_num))
      (z 4 (by norm_num) (by norm_num))
    rw [D_gam] at this
    apply hP.ind
    linarith
  refine ⟨B / k, fun v => ?_⟩
  have := hN' v
  rw [n0] at this
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lin, Pi.zero_apply] at this
  linarith

/-- a cubic form that vanishes on a conic -/
lemma conic_dvd3 {f : V → ℝ} (hf : f ∈ M 3) (h : ∀ s, f (gam g1 g2 g3 s) = 0) :
    ∃ m : V, ∀ v, f v = Q v * lin m v := by
  obtain ⟨k, hk, hk'⟩ := chord_ne hQ hn hP
  have h01 := cr_gam hP.ind (zero_ne_one (α := ℝ))
  obtain ⟨B, C, hB⟩ := cub_expand hf (gam g1 g2 g3 0) (gam g1 g2 g3 1)
  obtain ⟨m, hm0, hm1⟩ : ∃ m : V, lin m (gam g1 g2 g3 0) = B / k ∧ lin m (gam g1 g2 g3 1) = C / k := by
    obtain ⟨w, hw⟩ := exists_off h01
    set x := gam g1 g2 g3 0
    set y := gam g1 g2 g3 1
    refine ⟨((B / k) / D x y w) • cr y w + ((C / k) / D x y w) • cr w x, ?_, ?_⟩
    · have : lin (((B / k) / D x y w) • cr y w + ((C / k) / D x y w) • cr w x) x =
          ((B / k) / D x y w) * D y w x + ((C / k) / D x y w) * D w x x := by
        simp [lin, D]; ring
      rw [this, D_right, D_rot x y w]; field_simp; ring
    · have : lin (((B / k) / D x y w) • cr y w + ((C / k) / D x y w) • cr w x) y =
          ((B / k) / D x y w) * D y w y + ((C / k) / D x y w) * D w x y := by
        simp [lin, D]; ring
      rw [this, D_left, ← D_rot w x y]; field_simp; ring
  have hG : (f - Q * lin m) ∈ M 3 := sub_mem hf (M_cast (a := 2 + 1) (by norm_num) (mul_mem hQ (lin_mem m)))
  obtain ⟨N, hN, hN'⟩ := lin_dvd (d := 2) h01 hG (fun v hv => by
    obtain ⟨a, b, rfl⟩ := col_span h01 hv
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [hB, hk', h, h, lin_add, lin_smul, lin_smul, hm0, hm1]; field_simp; ring)
  have z : ∀ s, s ≠ 0 → s ≠ 1 → N (gam g1 g2 g3 s) = 0 := by
    intro s h0 h1
    have := hN' (gam g1 g2 g3 s)
    simp only [Pi.sub_apply, Pi.mul_apply] at this
    rw [h, hP.zs, lin_cr, D_gam] at this
    have h2 : (0 - 1) * (1 - s) * (0 - s) * D g1 g2 g3 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_) hP.ind
      · exact sub_ne_zero.mpr (Ne.symm h1)
      · exact sub_ne_zero.mpr (Ne.symm h0)
    have h3 : (0 - 1) * (1 - s) * (0 - s) * D g1 g2 g3 * N (gam g1 g2 g3 s) = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left h2
  have zall := conic_zeros hN g1 g2 g3 {2, 3, 4, 5, 6} (by norm_num) (by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    apply z <;> rcases hs with rfl | rfl | rfl | rfl | rfl <;> norm_num)
  obtain ⟨c, hc⟩ := conic_dvd2 hQ hn hP hN zall
  refine ⟨m + c • cr (gam g1 g2 g3 0) (gam g1 g2 g3 1), fun v => ?_⟩
  have := hN' v
  simp only [Pi.sub_apply, Pi.mul_apply] at this
  rw [hc] at this
  have e : lin (m + c • cr (gam g1 g2 g3 0) (gam g1 g2 g3 1)) v
      = lin m v + c * lin (cr (gam g1 g2 g3 0) (gam g1 g2 g3 1)) v := by
    simp [lin]; ring
  rw [e]; linear_combination this

end

end DME
