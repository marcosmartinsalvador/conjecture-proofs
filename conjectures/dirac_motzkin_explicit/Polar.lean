import conjectures.dirac_motzkin_explicit.ConicB

/-! Tangents of a cubic. -/

namespace DME

open Classical

/-- the derivative of a cubic at `x` in the direction `v` -/
noncomputable def po (F : V → ℝ) (x v : V) : ℝ := (F (x + v) - F (x - v)) / 2 - F v

lemma po_expand {F : V → ℝ} (hF : F ∈ M 3) (x v : V) (a b : ℝ) :
    F (a • x + b • v) = a ^ 3 * F x + a ^ 2 * b * po F x v + a * b ^ 2 * po F v x + b ^ 3 * F v := by
  obtain ⟨B, C, h⟩ := cub_expand hF x v
  have h1 := h 1 1
  have h2 := h 1 (-1)
  have h3 := h (-1) 1
  rw [one_smul, one_smul] at h1
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at h2
  rw [one_smul, neg_one_smul, add_comm, ← sub_eq_add_neg] at h3
  have e1 : po F x v = B := by unfold po; rw [h1, h2]; ring
  have e2 : po F v x = C := by unfold po; rw [add_comm v x, h1, h3]; ring
  rw [h, e1, e2]

lemma po_self {F : V → ℝ} (hF : F ∈ M 3) (x : V) : po F x x = 3 * F x := by
  unfold po
  have := homog hF 2 x
  rw [two_smul] at this
  have h0 := homog hF 0 0
  rw [zero_smul] at h0
  rw [this, sub_self, h0]; ring

lemma po_comb {F : V → ℝ} (hF : F ∈ M 3) (x u v : V) (a b : ℝ) :
    po F x (a • u + b • v) = a * po F x u + b * po F x v := by
  refine M_ind (p := fun F => po F x (a • u + b • v) = a * po F x u + b * po F x v) ?_ ?_ ?_ ?_ hF
  · rintro ⟨i, j, k⟩ he
    simp only at he
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 := by omega
    obtain rfl : k = 3 - i - j := by omega
    interval_cases i <;> interval_cases j <;> first | (exfalso; omega) |
      (simp only [po, mono, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  · simp [po]
  · intro f g hf hg
    simp only [po, Pi.add_apply] at *; linarith
  · intro c f hf
    simp only [po, Pi.smul_apply, smul_eq_mul] at *; linear_combination c * hf

lemma po_smul {F : V → ℝ} (hF : F ∈ M 3) (x v : V) (a : ℝ) : po F x (a • v) = a * po F x v := by
  have := po_comb hF x v v a 0
  simpa using this

lemma po_lin {F : V → ℝ} (hF : F ∈ M 3) (x : V) : ∃ m : V, ∀ v, po F x v = lin m v := by
  obtain ⟨m, hm⟩ := exists_lin
    { toFun := fun v => po F x v
      map_add' := fun u v => by have := po_comb hF x u v 1 1; simpa using this
      map_smul' := fun c u => by simp [po_smul hF] }
  exact ⟨m, hm⟩

lemma po_mem {F : V → ℝ} (hF : F ∈ M 3) (v : V) : (fun x => po F x v) ∈ M 2 := by
  refine M_ind (p := fun F => (fun x => po F x v) ∈ M 2) ?_ ?_ ?_ ?_ hF
  · rintro ⟨i, j, k⟩ he
    simp only at he
    have e : (fun x => po (mono (i, j, k)) x v) =
        ((i : ℝ) * v 0) • mono (i - 1, j, k) + ((j : ℝ) * v 1) • mono (i, j - 1, k) + ((k : ℝ) * v 2) • mono (i, j, k - 1) := by
      funext x
      have hi : i ≤ 3 := by omega
      have hj : j ≤ 3 := by omega
      obtain rfl : k = 3 - i - j := by omega
      interval_cases i <;> interval_cases j <;> first | (exfalso; omega) |
        (simp [po, mono, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · rcases Nat.eq_zero_or_pos i with rfl | hp
      · simp
      · exact Submodule.smul_mem _ _ (mono_mem (by simp only; omega))
    · rcases Nat.eq_zero_or_pos j with rfl | hp
      · simp
      · exact Submodule.smul_mem _ _ (mono_mem (by simp only; omega))
    · rcases Nat.eq_zero_or_pos k with rfl | hp
      · simp
      · exact Submodule.smul_mem _ _ (mono_mem (by simp only; omega))
  · have : (fun x => po (0 : V → ℝ) x v) = 0 := by funext x; simp [po]
    rw [this]; exact Submodule.zero_mem _
  · intro f g hf hg
    have : (fun x => po (f + g) x v) = (fun x => po f x v) + (fun x => po g x v) := by
      funext x; simp [po]; ring
    rw [this]; exact Submodule.add_mem _ hf hg
  · intro c f hf
    have : (fun x => po (c • f) x v) = c • (fun x => po f x v) := by
      funext x; simp [po]; ring
    rw [this]; exact Submodule.smul_mem _ _ hf

/-- no point is singular in every direction for all points -/
lemma po_ne {F : V → ℝ} (hF : F ∈ M 3) (hn : NoLine F) {r : V} {z : V} (hz : F z = 0) (hzr : cr z r ≠ 0) :
    (fun x => po F x r) ≠ 0 := by
  intro h0
  have h1 : ∀ x, po F x r = 0 := fun x => congrFun h0 x
  have r0 : F r = 0 := by have := po_self hF r; rw [h1] at this; linarith
  have e1 := po_expand hF z r
  have e2 := po_expand hF (z + r) r
  have h2 : po F r z = 0 := by
    have a1 := e2 1 1
    have a2 := e1 1 2
    have a3 := e1 1 1
    have b1 : (1 : ℝ) • (z + r) + (1 : ℝ) • r = (1 : ℝ) • z + (2 : ℝ) • r := by module
    have b2 : po F r (z + r) = po F r z := by
      have := po_comb hF r z r 1 1
      rw [one_smul, one_smul, h1 r] at this; rw [this]; ring
    rw [b1, a2, h1, h1, b2] at a1
    rw [one_smul, one_smul] at a3
    rw [a3, h1, r0, hz] at a1
    linarith
  refine hn.not_line hzr (fun v hv => ?_)
  obtain ⟨a, b, rfl⟩ := col_span hzr hv
  rw [e1, hz, h1, h2, r0]; ring

/-- the seventh coefficient -/
noncomputable def tp (F : V → ℝ) (p q s : V) : ℝ := F (p + q + s) - (F p + F q + F s + po F p q + po F p s
  + po F q p + po F q s + po F s p + po F s q)

lemma cub_expand3 {F : V → ℝ} (hF : F ∈ M 3) (p q s : V) (x y z : ℝ) :
    F (x • p + y • q + z • s) = x ^ 3 * F p + y ^ 3 * F q + z ^ 3 * F s + x ^ 2 * y * po F p q + x ^ 2 * z * po F p s
      + y ^ 2 * x * po F q p + y ^ 2 * z * po F q s + z ^ 2 * x * po F s p + z ^ 2 * y * po F s q + x * y * z * tp F p q s := by
  refine M_ind (p := fun F => F (x • p + y • q + z • s) = x ^ 3 * F p + y ^ 3 * F q + z ^ 3 * F s + x ^ 2 * y * po F p q + x ^ 2 * z * po F p s
      + y ^ 2 * x * po F q p + y ^ 2 * z * po F q s + z ^ 2 * x * po F s p + z ^ 2 * y * po F s q + x * y * z * tp F p q s) ?_ ?_ ?_ ?_ hF
  · rintro ⟨i, j, k⟩ he
    simp only at he
    have hi : i ≤ 3 := by omega
    have hj : j ≤ 3 := by omega
    obtain rfl : k = 3 - i - j := by omega
    interval_cases i <;> interval_cases j <;> first | (exfalso; omega) |
      (simp only [po, tp, mono, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  · simp [po, tp]
  · intro f g hf hg
    simp only [po, tp, Pi.add_apply] at *; linear_combination hf + hg
  · intro c f hf
    simp only [po, tp, Pi.smul_apply, smul_eq_mul] at *; linear_combination c * hf

/-- the algebra of three inflection points -/
lemma flex_alg {a b c d e f g : ℝ} (h1 : a ≠ 0 ∨ b ≠ 0) (h2 : c ≠ 0 ∨ d ≠ 0) (h3 : e ≠ 0 ∨ f ≠ 0)
    (e1 : c * b ^ 2 + e * a ^ 2 = g * a * b) (e2 : a * d ^ 2 + f * c ^ 2 = g * c * d)
    (e3 : b * f ^ 2 + d * e ^ 2 = g * e * f) : ∃ l1 l2 l3 : ℝ, (l1 ≠ 0 ∨ l2 ≠ 0 ∨ l3 ≠ 0) ∧ ∀ x y z : ℝ,
      l1 * x + l2 * y + l3 * z = 0 → x ^ 2 * y * a + x ^ 2 * z * b + y ^ 2 * x * c + y ^ 2 * z * d + z ^ 2 * x * e
        + z ^ 2 * y * f + x * y * z * g = 0 := by
  by_cases a0 : a = 0
  · have b0 : b ≠ 0 := h1.resolve_left (not_not.mpr a0)
    have c0 : c = 0 := by
      rw [a0] at e1
      exact (mul_eq_zero.mp (by linarith : c * b ^ 2 = 0)).resolve_right (pow_ne_zero 2 b0)
    refine ⟨0, 0, 1, by simp, fun x y z hz => ?_⟩
    have : z = 0 := by linarith
    rw [a0, c0, this]; ring
  by_cases b0 : b = 0
  · have e0 : e = 0 := by
      rw [b0] at e1
      exact (mul_eq_zero.mp (by linarith : e * a ^ 2 = 0)).resolve_right (pow_ne_zero 2 a0)
    refine ⟨0, 1, 0, by simp, fun x y z hz => ?_⟩
    have : y = 0 := by linarith
    rw [b0, e0, this]; ring
  by_cases d0 : d = 0
  · have c0 : c ≠ 0 := h2.resolve_right (not_not.mpr d0)
    have f0 : f = 0 := by
      rw [d0] at e2
      exact (mul_eq_zero.mp (by linarith : f * c ^ 2 = 0)).resolve_right (pow_ne_zero 2 c0)
    refine ⟨1, 0, 0, by simp, fun x y z hz => ?_⟩
    have : x = 0 := by linarith
    rw [d0, f0, this]; ring
  have c0 : c ≠ 0 := by
    intro c0; rw [c0] at e2
    rcases mul_eq_zero.mp (by linarith : a * d ^ 2 = 0) with h | h
    · exact a0 h
    · exact d0 (pow_eq_zero_iff two_ne_zero |>.mp h)
  have e0 : e ≠ 0 := by
    intro e0; have f0 := h3.resolve_left (not_not.mpr e0); rw [e0] at e3
    rcases mul_eq_zero.mp (by linarith : b * f ^ 2 = 0) with h | h
    · exact b0 h
    · exact f0 (pow_eq_zero_iff two_ne_zero |>.mp h)
  have f0 : f ≠ 0 := by
    intro f0; rw [f0] at e3
    rcases mul_eq_zero.mp (by linarith : d * e ^ 2 = 0) with h | h
    · exact d0 h
    · exact e0 (pow_eq_zero_iff two_ne_zero |>.mp h)
  have i1 : b * c ^ 2 * (b * d - a * f) = a ^ 2 * d * (b * d - c * e) := by
    linear_combination (c * d) * e1 - (a * b) * e2
  have i2 : c * f ^ 2 * (c * e - b * d) = d ^ 2 * e * (c * e - a * f) := by
    linear_combination (e * f) * e2 - (c * d) * e3
  have i3 : f * b ^ 2 * (a * f - c * e) = e ^ 2 * a * (a * f - b * d) := by
    linear_combination (a * b) * e3 - (e * f) * e1
  have key : b * d = c * e := by
    by_contra hVW
    have hUV : b * d - a * f ≠ 0 := by
      intro h0; rw [h0, mul_zero] at i1
      exact hVW (sub_eq_zero.mp ((mul_eq_zero.mp i1.symm).resolve_left (mul_ne_zero (pow_ne_zero 2 a0) d0)))
    have hUW : c * e - a * f ≠ 0 := by
      intro h0; rw [h0, mul_zero] at i2
      exact hVW (sub_eq_zero.mp ((mul_eq_zero.mp i2).resolve_left (mul_ne_zero c0 (pow_ne_zero 2 f0)))).symm
    have hVW' : b * d - c * e ≠ 0 := sub_ne_zero.mpr hVW
    have i4 : (b * c * f) ^ 3 = - (a * d * e) ^ 3 := by
      have h0 : (b * d - a * f) * (c * e - a * f) * (b * d - c * e) ≠ 0 := mul_ne_zero (mul_ne_zero hUV hUW) hVW'
      apply mul_right_cancel₀ h0
      have : (b * c ^ 2 * (b * d - a * f)) * (c * f ^ 2 * (c * e - b * d)) * (f * b ^ 2 * (a * f - c * e)) =
          (a ^ 2 * d * (b * d - c * e)) * (d ^ 2 * e * (c * e - a * f)) * (e ^ 2 * a * (a * f - b * d)) := by
        rw [i1, i2, i3]
      linear_combination this
    have i5 : b * c * f = - (a * d * e) := by
      have h1 : (b * c * f + a * d * e) * ((b * c * f) ^ 2 - (b * c * f) * (a * d * e) + (a * d * e) ^ 2) = 0 := by
        linear_combination i4
      have h2 : a * d * e ≠ 0 := mul_ne_zero (mul_ne_zero a0 d0) e0
      have h3 : 0 < (b * c * f) ^ 2 - (b * c * f) * (a * d * e) + (a * d * e) ^ 2 := by
        have := pow_pos (abs_pos.mpr h2) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg (2 * (b * c * f) - a * d * e)]
      linarith [(mul_eq_zero.mp h1).resolve_right h3.ne']
    have i6 : 2 * (a * f) * (c * e) = (b * d) * (a * f + c * e) := by
      apply mul_left_cancel₀ (mul_ne_zero a0 d0)
      linear_combination f * i1 - c * (b * d - a * f) * i5
    have i7 : 2 * (a * f) * (b * d) = (c * e) * (a * f + b * d) := by
      apply mul_left_cancel₀ (mul_ne_zero d0 e0)
      linear_combination b * i2 - f * (c * e - b * d) * i5
    have : 3 * (a * f) * (b * d - c * e) = 0 := by linear_combination i7 - i6
    exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero a0 f0)) hVW' this
  have key2 : a * f = c * e := by
    rw [key, sub_self, mul_zero] at i1
    linarith [(mul_eq_zero.mp i1).resolve_left (mul_ne_zero b0 (pow_ne_zero 2 c0))]
  have k3 : b * c ^ 2 + d * a ^ 2 = g * a * c := by
    apply mul_left_cancel₀ b0
    linear_combination c * e1 + a ^ 2 * key
  refine ⟨a, c, 0, Or.inl a0, fun x y z hz => ?_⟩
  have hx : a * x = - (c * y) := by linarith
  apply mul_left_cancel₀ (pow_ne_zero 2 a0)
  have hx2 : a ^ 2 * x ^ 2 = c ^ 2 * y ^ 2 := by rw [← mul_pow, hx]; ring
  linear_combination (y * a + z * b) * hx2 + (y ^ 2 * a * c + z ^ 2 * a * e + y * z * a * g) * hx
    + y ^ 2 * z * k3 + a * z ^ 2 * y * key2

/-- **Three inflection points are on a line.** -/
lemma three_flex {F : V → ℝ} (hF : F ∈ M 3) (hn : NoLine F) {p q s : V} (hD : D p q s ≠ 0)
    (hp : F p = 0) (hq : F q = 0) (hs : F s = 0) (np : ∃ v, po F p v ≠ 0) (nq : ∃ v, po F q v ≠ 0)
    (ns : ∃ v, po F s v ≠ 0) (fp : ∃ d, cr p d ≠ 0 ∧ po F p d = 0 ∧ po F d p = 0)
    (fq : ∃ d, cr q d ≠ 0 ∧ po F q d = 0 ∧ po F d q = 0) (fs : ∃ d, cr s d ≠ 0 ∧ po F s d = 0 ∧ po F d s = 0) :
    False := by
  -- one inflection point
  have one : ∀ p q s : V, D p q s ≠ 0 → F p = 0 → F q = 0 → F s = 0 → (∃ v, po F p v ≠ 0) →
      (∃ d, cr p d ≠ 0 ∧ po F p d = 0 ∧ po F d p = 0) → (po F p q ≠ 0 ∨ po F p s ≠ 0) ∧
      po F q p * po F p s ^ 2 + po F s p * po F p q ^ 2 = tp F p q s * po F p q * po F p s := by
    intro p q s hD hp hq hs ⟨v, hv⟩ ⟨d, d1, d2, d3⟩
    have nz : po F p q ≠ 0 ∨ po F p s ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨x, y, z, e⟩ := basis_span hD v
      apply hv
      have e1 : v = (1 : ℝ) • (x • p + y • q) + z • s := by rw [e, one_smul]
      rw [e1, po_comb hF, po_comb hF, po_self hF, hp, hc.1, hc.2]; ring
    refine ⟨nz, ?_⟩
    obtain ⟨x, y, z, e⟩ := basis_span hD d
    have k1 : y * po F p q + z * po F p s = 0 := by
      have e1 : d = (1 : ℝ) • (x • p + y • q) + z • s := by rw [e, one_smul]
      rw [e1, po_comb hF, po_comb hF, po_self hF, hp] at d2; linarith
    have k2 : y ^ 2 * po F q p + z ^ 2 * po F s p + y * z * tp F p q s = 0 := by
      have h1 : ∀ u : ℝ, F ((u + x) • p + y • q + z • s) = F d := by
        intro u
        have : (u + x) • p + y • q + z • s = u • p + (1 : ℝ) • d := by rw [e]; module
        rw [this, po_expand hF, hp, d2, d3]; ring
      have a1 := h1 0
      have a2 := h1 1
      rw [← a1, cub_expand3 hF, cub_expand3 hF, hp, hq, hs] at a2
      have k1' : (1 + x) ^ 2 * (y * po F p q + z * po F p s) - (0 + x) ^ 2 * (y * po F p q + z * po F p s) = 0 := by
        rw [k1]; ring
      linear_combination a2 - k1'
    have yz : y ≠ 0 ∨ z ≠ 0 := by
      by_contra hc
      push Not at hc
      apply d1
      rw [e, hc.1, hc.2, zero_smul, zero_smul, add_zero, add_zero, cr_smul_right, cr_self, smul_zero]
    rcases yz with y0 | z0
    · apply mul_left_cancel₀ (pow_ne_zero 2 y0)
      have : y * po F p q = - (z * po F p s) := by linarith
      linear_combination (po F p s ^ 2) * k2 + (po F s p * (y * po F p q - z * po F p s) - tp F p q s * y * po F p s) * k1
    · apply mul_left_cancel₀ (pow_ne_zero 2 z0)
      linear_combination (po F p q ^ 2) * k2 + (po F q p * (z * po F p s - y * po F p q) - tp F p q s * z * po F p q) * k1
  have D1 : D q s p ≠ 0 := by rw [D_rot]; exact hD
  have D2 : D s p q ≠ 0 := by rw [← D_rot]; exact hD
  obtain ⟨n1, e1⟩ := one p q s hD hp hq hs np fp
  obtain ⟨n2, e2⟩ := one q s p D1 hq hs hp nq fq
  obtain ⟨n3, e3⟩ := one s p q D2 hs hp hq ns fs
  have t1 : tp F q s p = tp F p q s := by
    unfold tp; rw [show q + s + p = p + q + s by abel]; ring
  have t2 : tp F s p q = tp F p q s := by
    unfold tp; rw [show s + p + q = p + q + s by abel]; ring
  rw [t1] at e2
  rw [t2] at e3
  obtain ⟨l1, l2, l3, l0, H⟩ := flex_alg (a := po F p q) (b := po F p s) (c := po F q p) (d := po F q s) (e := po F s p) (f := po F s q)
    (g := tp F p q s) n1 n2.symm n3 (by linear_combination e1) (by linear_combination e2) (by linear_combination e3)
  -- a line
  set L : V := l1 • cr q s + l2 • cr s p + l3 • cr p q with hL
  have eL : ∀ x y z : ℝ, lin L (x • p + y • q + z • s) = (l1 * x + l2 * y + l3 * z) * D p q s := by
    intro x y z
    simp only [hL, lin, cr, D_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have L0 : L ≠ 0 := by
    intro h0
    have z0 : ∀ v, lin L v = 0 := by intro v; rw [h0]; simp [lin]
    have a1 := (eL 1 0 0).symm.trans (z0 _)
    have a2 := (eL 0 1 0).symm.trans (z0 _)
    have a3 := (eL 0 0 1).symm.trans (z0 _)
    have b1 := (mul_eq_zero.mp a1).resolve_right hD
    have b2 := (mul_eq_zero.mp a2).resolve_right hD
    have b3 := (mul_eq_zero.mp a3).resolve_right hD
    rcases l0 with h | h | h <;> apply h <;> linarith
  obtain ⟨v, hv1, hv2⟩ := hn L L0
  obtain ⟨x, y, z, rfl⟩ := basis_span hD v
  apply hv2
  rw [eL] at hv1
  rw [cub_expand3 hF, hp, hq, hs]
  have := H x y z ((mul_eq_zero.mp hv1).resolve_right hD)
  linear_combination this

end DME
