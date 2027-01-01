import conjectures.dirac_motzkin_explicit.Forms

/-! Lines, and the nine point lemma. -/

namespace DME

/-- the line through two points -/
def cr (a b : V) : V := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- determinant -/
def D (a b c : V) : ℝ := lin (cr a b) c

lemma D_eq (a b c : V) : D a b c = (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1
    + (a 0 * b 1 - a 1 * b 0) * c 2 := by simp [D, lin, cr]

lemma D_swap (a b c : V) : D b a c = - D a b c := by simp only [D_eq]; ring
lemma D_rot (a b c : V) : D b c a = D a b c := by simp only [D_eq]; ring
lemma D_left (a b : V) : D a b a = 0 := by simp only [D_eq]; ring
lemma D_right (a b : V) : D a b b = 0 := by simp only [D_eq]; ring
lemma D_flip (a b c : V) : D a c b = - D a b c := by simp only [D_eq]; ring

lemma D_comb (a b x y : V) (s t : ℝ) : D a b (s • x + t • y) = s * D a b x + t * D a b y := by
  simp only [D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma cr_swap (a b : V) : cr b a = - cr a b := by
  funext i; fin_cases i <;> simp [cr] <;> ring

lemma cr_ne_swap {a b : V} (h : cr a b ≠ 0) : cr b a ≠ 0 := by rw [cr_swap]; exact neg_ne_zero.mpr h

lemma norm_pos {n : V} (h : n ≠ 0) : 0 < n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by
  by_contra hc
  apply h
  have h0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
  have h1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
  have h2 : n 2 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
  funext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- a point on the line through `x` and `y` -/
lemma col_span {x y v : V} (h : cr x y ≠ 0) (hv : D x y v = 0) : ∃ a b : ℝ, v = a • x + b • y := by
  have hn := (norm_pos h).ne'
  set N := (cr x y) 0 ^ 2 + (cr x y) 1 ^ 2 + (cr x y) 2 ^ 2 with hN
  refine ⟨lin (cr v y) (cr x y) / N, lin (cr x v) (cr x y) / N, ?_⟩
  rw [D_eq] at hv
  have e : ∀ i, N * v i = lin (cr v y) (cr x y) * x i + lin (cr x v) (cr x y) * y i := by
    intro i
    fin_cases i
    · simp only [hN, lin, cr]; simp
      linear_combination (x 1 * y 2 - x 2 * y 1) * hv
    · simp only [hN, lin, cr]; simp
      linear_combination (x 2 * y 0 - x 0 * y 2) * hv
    · simp only [hN, lin, cr]; simp
      linear_combination (x 0 * y 1 - x 1 * y 0) * hv
  funext i
  have := e i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination this

lemma cr_comb (x y : V) (a b c d : ℝ) :
    cr (a • x + b • y) (c • x + d • y) = (a * d - b * c) • cr x y := by
  funext i; fin_cases i <;> simp [cr] <;> ring

lemma lin_of_mem {f : V → ℝ} (hf : f ∈ M 1) : ∃ l, f = lin l := by
  refine M_ind (p := fun f => ∃ l, f = lin l) ?_ ?_ ?_ ?_ hf
  · rintro ⟨a, b, c⟩ he
    simp only at he
    have : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨![1,0,0], by funext v; simp [mono, lin]⟩
    · exact ⟨![0,1,0], by funext v; simp [mono, lin]⟩
    · exact ⟨![0,0,1], by funext v; simp [mono, lin]⟩
  · exact ⟨0, by funext v; simp [lin]⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, by funext v; simp [lin]; ring⟩
  · rintro c _ ⟨a, rfl⟩; exact ⟨c • a, by funext v; simp [lin]; ring⟩

lemma quad_expand {f : V → ℝ} (hf : f ∈ M 2) (x y : V) :
    ∃ B : ℝ, ∀ a b : ℝ, f (a • x + b • y) = a ^ 2 * f x + a * b * B + b ^ 2 * f y := by
  refine M_ind (p := fun f => ∃ B : ℝ, ∀ a b : ℝ,
    f (a • x + b • y) = a ^ 2 * f x + a * b * B + b ^ 2 * f y) ?_ ?_ ?_ ?_ hf
  · rintro ⟨i, j, k⟩ he
    simp only at he
    have : (i = 2 ∧ j = 0 ∧ k = 0) ∨ (i = 0 ∧ j = 2 ∧ k = 0) ∨ (i = 0 ∧ j = 0 ∧ k = 2) ∨
      (i = 1 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 1) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨2 * x 0 * y 0, fun a b => by simp [mono]; ring⟩
    · exact ⟨2 * x 1 * y 1, fun a b => by simp [mono]; ring⟩
    · exact ⟨2 * x 2 * y 2, fun a b => by simp [mono]; ring⟩
    · exact ⟨x 0 * y 1 + x 1 * y 0, fun a b => by simp [mono]; ring⟩
    · exact ⟨x 0 * y 2 + x 2 * y 0, fun a b => by simp [mono]; ring⟩
    · exact ⟨x 1 * y 2 + x 2 * y 1, fun a b => by simp [mono]; ring⟩
  · exact ⟨0, fun a b => by simp⟩
  · rintro f g ⟨B, hB⟩ ⟨C, hC⟩
    exact ⟨B + C, fun a b => by simp only [Pi.add_apply, hB, hC]; ring⟩
  · rintro c f ⟨B, hB⟩
    exact ⟨c * B, fun a b => by simp only [Pi.smul_apply, smul_eq_mul, hB]; ring⟩

lemma cub_expand {f : V → ℝ} (hf : f ∈ M 3) (x y : V) :
    ∃ B C : ℝ, ∀ a b : ℝ,
      f (a • x + b • y) = a ^ 3 * f x + a ^ 2 * b * B + a * b ^ 2 * C + b ^ 3 * f y := by
  refine M_ind (p := fun f => ∃ B C : ℝ, ∀ a b : ℝ,
    f (a • x + b • y) = a ^ 3 * f x + a ^ 2 * b * B + a * b ^ 2 * C + b ^ 3 * f y) ?_ ?_ ?_ ?_ hf
  · rintro ⟨i, j, k⟩ he
    simp only at he
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 := by omega
    obtain rfl : k = 3 - i - j := by omega
    refine ⟨(i : ℝ) * x 0 ^ (i - 1) * y 0 * x 1 ^ j * x 2 ^ (3 - i - j)
        + (j : ℝ) * x 1 ^ (j - 1) * y 1 * x 0 ^ i * x 2 ^ (3 - i - j)
        + ((3 - i - j : ℕ) : ℝ) * x 2 ^ (3 - i - j - 1) * y 2 * x 0 ^ i * x 1 ^ j,
      (i : ℝ) * y 0 ^ (i - 1) * x 0 * y 1 ^ j * y 2 ^ (3 - i - j)
        + (j : ℝ) * y 1 ^ (j - 1) * x 1 * y 0 ^ i * y 2 ^ (3 - i - j)
        + ((3 - i - j : ℕ) : ℝ) * y 2 ^ (3 - i - j - 1) * x 2 * y 0 ^ i * y 1 ^ j, ?_⟩
    intro a b
    interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | (simp [mono]; ring)
  · exact ⟨0, 0, fun a b => by simp⟩
  · rintro f g ⟨B, B', hB⟩ ⟨C, C', hC⟩
    exact ⟨B + C, B' + C', fun a b => by simp only [Pi.add_apply, hB, hC]; ring⟩
  · rintro c f ⟨B, B', hB⟩
    exact ⟨c * B, c * B', fun a b => by simp only [Pi.smul_apply, smul_eq_mul, hB]; ring⟩

/-- three zeros of a quadratic form on a line -/
lemma quad_line {f : V → ℝ} (hf : f ∈ M 2) {x y z : V} (hxy : cr x y ≠ 0) (hxz : cr x z ≠ 0)
    (hyz : cr y z ≠ 0) (hc : D x y z = 0) (h1 : f x = 0) (h2 : f y = 0) (h3 : f z = 0) (v : V)
    (hv : D x y v = 0) : f v = 0 := by
  obtain ⟨a, b, rfl⟩ := col_span hxy hc
  obtain ⟨c, d, rfl⟩ := col_span hxy hv
  obtain ⟨B, hB⟩ := quad_expand hf x y
  rw [hB, h1, h2] at h3 ⊢
  have ha : a ≠ 0 := by
    rintro rfl; apply hyz
    have := cr_comb x y 0 1 0 b
    simpa using this
  have hb : b ≠ 0 := by
    rintro rfl; apply hxz
    have := cr_comb x y 1 0 a 0
    simpa using this
  have : B = 0 := by
    have h4 : a * b * B = 0 := by linarith
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 (mul_ne_zero ha hb)
    · exact h5
  rw [this]; ring

/-- two zeros of a linear form on a line -/
lemma lin_line {l : V} {x y : V} (hxy : cr x y ≠ 0) (h1 : lin l x = 0) (h2 : lin l y = 0) (v : V)
    (hv : D x y v = 0) : lin l v = 0 := by
  obtain ⟨c, d, rfl⟩ := col_span hxy hv
  rw [lin_add, lin_smul, lin_smul, h1, h2]; ring

/-- The nine point lemma, last part: `G` vanishes on a line, at three points of a second line and at two
points of a third line. Then it vanishes on the third line. -/
lemma nine_core {G : V → ℝ} (hG : G ∈ M 3) {l : V} (hl : l ≠ 0) (h1 : ∀ v, lin l v = 0 → G v = 0)
    {x y z : V} (hxy : cr x y ≠ 0) (hxz : cr x z ≠ 0) (hyz : cr y z ≠ 0) (hc : D x y z = 0)
    (gx : G x = 0) (gy : G y = 0) (gz : G z = 0) (lx : lin l x ≠ 0) (ly : lin l y ≠ 0)
    (lz : lin l z ≠ 0) {s t : V} (hst : cr s t ≠ 0) (gs : G s = 0) (gt : G t = 0)
    (ls : lin l s ≠ 0) (lt : lin l t ≠ 0) (cs : D x y s ≠ 0) (ct : D x y t ≠ 0) (v : V)
    (hv : D s t v = 0) : G v = 0 := by
  obtain ⟨Q, hQ, hQ'⟩ := lin_dvd hl hG h1
  have zer : ∀ w, G w = 0 → lin l w ≠ 0 → Q w = 0 := by
    intro w h h'; rw [hQ' w] at h; exact (mul_eq_zero.mp h).resolve_left h'
  obtain ⟨N, hN, hN'⟩ := lin_dvd hxy hQ (fun w hw => quad_line hQ hxy hxz hyz hc (zer x gx lx)
    (zer y gy ly) (zer z gz lz) w hw)
  obtain ⟨n, rfl⟩ := lin_of_mem hN
  have zer' : ∀ w, Q w = 0 → D x y w ≠ 0 → lin n w = 0 := by
    intro w h h'; rw [hN' w] at h; exact (mul_eq_zero.mp h).resolve_left h'
  rw [hQ' v, hN' v, lin_line hst (zer' s (zer s gs ls) cs) (zer' t (zer t gt lt) ct) v hv]; ring

/-- product of three linear forms -/
lemma lin3_mem (a b c : V) : (fun v => lin a v * lin b v * lin c v) ∈ M 3 :=
  M_cast (a := 1 + 1 + 1) (by norm_num) (mul_mem (mul_mem (lin_mem a) (lin_mem b)) (lin_mem c))

/-- **The nine point lemma.** `F` vanishes at three points `p q r` of a line; `a b c` are linear forms,
`a` vanishes at `p`, `b` at `q`, `c` at `r`, and nowhere else among them. Then `F` is a multiple of
`a b c` on the line. -/
lemma nine_first {F : V → ℝ} (hF : F ∈ M 3) {p q r a b c : V} (hpq : cr p q ≠ 0) (hpr : cr p r ≠ 0)
    (hqr : cr q r ≠ 0) (hc : D p q r = 0) (fp : F p = 0) (fq : F q = 0) (fr : F r = 0)
    (ap : lin a p = 0) (bq : lin b q = 0) (cr' : lin c r = 0) (aq : lin a q ≠ 0)
    (bp : lin b p ≠ 0) (cp : lin c p ≠ 0) :
    ∃ k : ℝ, ∀ v, D p q v = 0 → F v = k * (lin a v * lin b v * lin c v) := by
  obtain ⟨s, t, rfl⟩ := col_span hpq hc
  obtain ⟨B, C, hBC⟩ := cub_expand hF p q
  have hs : s ≠ 0 := by
    rintro rfl; apply hqr; have := cr_comb p q 0 1 0 t; simpa using this
  have ht : t ≠ 0 := by
    rintro rfl; apply hpr; have := cr_comb p q 1 0 s 0; simpa using this
  rw [hBC, fp, fq] at fr
  have e1 : s * B + t * C = 0 := by
    have : s * t * (s * B + t * C) = 0 := by linear_combination fr
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hs ht)
  rw [lin_add, lin_smul, lin_smul] at cr'
  refine ⟨B / (lin a q * lin b p * lin c p), fun v hv => ?_⟩
  obtain ⟨x, y, rfl⟩ := col_span hpq hv
  rw [hBC, fp, fq]
  simp only [lin_add, lin_smul, ap, bq]
  have e2 : C * lin c p = B * lin c q := by
    apply mul_left_cancel₀ ht
    linear_combination lin c p * e1 - B * cr'
  field_simp
  linear_combination x * y ^ 2 * lin a q * lin b p * e2

/-- the same with a double point: `F` vanishes twice at `p` on the line `p d`, and at `r` -/
lemma nine_first' {F : V → ℝ} (hF : F ∈ M 3) {p d r a b c : V} (hpd : cr p d ≠ 0) (hpr : cr p r ≠ 0)
    (hc : D p d r = 0) (htan : ∃ C E : ℝ, ∀ x y : ℝ, F (x • p + y • d) = y ^ 2 * (x * C + y * E))
    (fr : F r = 0) (ap : lin a p = 0) (bp : lin b p = 0) (cr' : lin c r = 0) (ad : lin a d ≠ 0)
    (bd : lin b d ≠ 0) (cp : lin c p ≠ 0) :
    ∃ k : ℝ, ∀ v, D p d v = 0 → F v = k * (lin a v * lin b v * lin c v) := by
  obtain ⟨s, t, rfl⟩ := col_span hpd hc
  obtain ⟨C, E, h⟩ := htan
  have ht : t ≠ 0 := by
    rintro rfl; apply hpr; have := cr_comb p d 1 0 s 0; simpa using this
  rw [h] at fr
  have e1 : s * C + t * E = 0 := (mul_eq_zero.mp fr).resolve_left (pow_ne_zero 2 ht)
  rw [lin_add, lin_smul, lin_smul] at cr'
  refine ⟨C / (lin a d * lin b d * lin c p), fun v hv => ?_⟩
  obtain ⟨x, y, rfl⟩ := col_span hpd hv
  rw [h]
  simp only [lin_add, lin_smul, ap, bp]
  have e2 : E * lin c p = C * lin c d := by
    apply mul_left_cancel₀ ht
    linear_combination lin c p * e1 - C * cr'
  field_simp
  linear_combination y ^ 3 * lin a d * lin b d * e2

end DME
