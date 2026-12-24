import conjectures.planar_layout_area.Frame3

/-! One step of the subdivision: every quarter gets the area it needs, distortion included. -/

noncomputable section

namespace PlanarLayout

namespace Fr

theorem lip_aux {A l s s' D : ℝ} (hA : |A| ≤ l) (hs : |s| ≤ l) (hs' : |s'| ≤ l) (hD : |s - s'| ≤ D) (hl : 0 ≤ l) : |(s * A + (1 / 4 + 160) * s ^ 2) - (s' * A + (1 / 4 + 160) * s' ^ 2)| ≤ 330 * l * D := by
  have h1 : |A + (1 / 4 + 160) * (s + s')| ≤ 330 * l := by
    rw [abs_le] at *; constructor <;> linarith [hA.1, hA.2, hs.1, hs.2, hs'.1, hs'.2]
  rw [show (s * A + (1 / 4 + 160) * s ^ 2) - (s' * A + (1 / 4 + 160) * s' ^ 2) = (A + (1 / 4 + 160) * (s + s')) * (s - s') by ring, abs_mul]
  exact mul_le_mul h1 hD (abs_nonneg _) (by positivity)

variable {z : Fr} {l e M : ℝ} (B : Bd z l e M)

include B

theorem Bd.lip {s t t' σ τ τ' D : ℝ} (hl : 0 ≤ l) (h1 : |s| ≤ l) (h2 : |t| ≤ l) (h3 : |t'| ≤ l) (k1 : |σ| ≤ l) (k2 : |τ| ≤ l) (k3 : |τ'| ≤ l) (d1 : |s - σ| ≤ D) (d2 : |t - τ| ≤ D) (d3 : |t' - τ'| ≤ D) (r u : Bool) :
    |(z.kid s t t' r u).Psi (l / 2) - (z.kid σ τ τ' r u).Psi (l / 2)| ≤ 660 * l * D := by
  have a1 := abs_le.1 B.tx
  have a2 := abs_le.1 B.ty
  have a3 := abs_le.1 B.sxx
  have a4 := abs_le.1 B.syy
  have := B.Me
  have := B.el
  have M0 := B.M0
  match r, u with
  | false, false =>
    have q1 := lip_aux (A := z.sxx l / 2 - z.tx / 8) (abs_le.2 ⟨by linarith, by linarith⟩) h1 k1 d1 hl
    have q2 := lip_aux (A := z.syy l / 2 - z.ty / 8) (abs_le.2 ⟨by linarith, by linarith⟩) h2 k2 d2 hl
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add q1 q2).trans (by linarith)))
    congr 1; simp only [Fr.kid, Fr.Psi, Fr.Q, Fr.sxx, Fr.sxy, Fr.syx, Fr.syy, Fr.x1, Fr.y1, Fr.x3, Fr.y3, Fr.x5, Fr.y5, Fr.x7, Fr.y7, Fr.cx, Fr.cy, Fr.tx, Fr.ty]; ring
  | true, false =>
    have q1 := lip_aux (A := -(z.sxx l / 2 - z.tx / 8)) (abs_le.2 ⟨by linarith, by linarith⟩) h1 k1 d1 hl
    have q2 := lip_aux (A := z.syy l / 2 + z.ty / 8) (abs_le.2 ⟨by linarith, by linarith⟩) h3 k3 d3 hl
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add q1 q2).trans (by linarith)))
    congr 1; simp only [Fr.kid, Fr.Psi, Fr.Q, Fr.sxx, Fr.sxy, Fr.syx, Fr.syy, Fr.x1, Fr.y1, Fr.x3, Fr.y3, Fr.x5, Fr.y5, Fr.x7, Fr.y7, Fr.cx, Fr.cy, Fr.tx, Fr.ty]; ring
  | true, true =>
    have q1 := lip_aux (A := -(z.sxx l / 2 + z.tx / 8)) (abs_le.2 ⟨by linarith, by linarith⟩) h1 k1 d1 hl
    have q2 := lip_aux (A := -(z.syy l / 2 + z.ty / 8)) (abs_le.2 ⟨by linarith, by linarith⟩) h3 k3 d3 hl
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add q1 q2).trans (by linarith)))
    congr 1; simp only [Fr.kid, Fr.Psi, Fr.Q, Fr.sxx, Fr.sxy, Fr.syx, Fr.syy, Fr.x1, Fr.y1, Fr.x3, Fr.y3, Fr.x5, Fr.y5, Fr.x7, Fr.y7, Fr.cx, Fr.cy, Fr.tx, Fr.ty]; ring
  | false, true =>
    have q1 := lip_aux (A := z.sxx l / 2 + z.tx / 8) (abs_le.2 ⟨by linarith, by linarith⟩) h1 k1 d1 hl
    have q2 := lip_aux (A := -(z.syy l / 2 - z.ty / 8)) (abs_le.2 ⟨by linarith, by linarith⟩) h2 k2 d2 hl
    refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add q1 q2).trans (by linarith)))
    congr 1; simp only [Fr.kid, Fr.Psi, Fr.Q, Fr.sxx, Fr.sxy, Fr.syx, Fr.syy, Fr.x1, Fr.y1, Fr.x3, Fr.y3, Fr.x5, Fr.y5, Fr.x7, Fr.y7, Fr.cx, Fr.cy, Fr.tx, Fr.ty]; ring

omit B in
theorem clamp_lip (l x y : ℝ) : |max (-l) (min l x) - max (-l) (min l y)| ≤ |x - y| := by
  calc |max (-l) (min l x) - max (-l) (min l y)| = |max (min l x) (-l) - max (min l y) (-l)| := by rw [max_comm, max_comm (-l)]
    _ ≤ |min l x - min l y| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |l - l| |x - y| := abs_min_sub_min_le_max _ _ _ _
    _ = |x - y| := by simp

omit B in
theorem clamp_abs {l : ℝ} (hl : 0 ≤ l) (x : ℝ) : |max (-l) (min l x)| ≤ l :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit B in
theorem div_bd {a H l c : ℝ} (hl : 0 < l) (hH : l / 2 ≤ H) (ha : |a| ≤ c * (l / 2)) : |a / H| ≤ c := by
  have hH0 : 0 < H := by linarith
  have hc : 0 ≤ c := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) (show 0 < l / 2 by linarith)
    linarith [abs_nonneg a]
  rw [abs_div, abs_of_pos hH0, div_le_iff₀ hH0]
  exact ha.trans (mul_le_mul_of_nonneg_left hH hc)

/-- The kinks that give every quarter the same surplus. -/
theorem Bd.fixed (hl : 0 < l) (he : e = l / 10000) {K : ℝ} (hK : 0 ≤ K) (hK' : K ≤ 1 / 10 ^ 11) (a : Bool → Bool → ℝ) {d : ℝ} (hd : d ≤ 1 / 10 ^ 6)
    (ha : ∀ r u r' u', |a r u - a r' u'| ≤ d * l ^ 2) : ∃ r1 r4 r2 : ℝ, |r1| ≤ e ∧ |r4| ≤ e ∧ |r2| ≤ e ∧
      ∃ g : Bool → Bool → ℝ, (∀ r u, g r u = a r u + K * (z.kid (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2) r u).Psi (l / 2)) ∧
        z.H * r1 = (g false false + g false true - g true false - g true true) + c1 z l ∧ z.H' * r4 = 2 * (g false false - g false true) + c4 z l ∧ z.H' * r2 = 2 * (g true false - g true true) + c2 z l := by
  have hH := B.H_ge
  have hH' := B.H'_ge
  have hH0 : z.H ≠ 0 := by linarith
  have hH0' : z.H' ≠ 0 := by linarith
  let cl : ℝ → ℝ := fun x => max (-l) (min l x)
  let g : ℝ × ℝ × ℝ → Bool → Bool → ℝ := fun k r u => a r u + K * (z.kid (cl k.1) (cl k.2.1) (cl k.2.2) r u).Psi (l / 2)
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun k => (z.ty / 4 + ((g k false false + g k false true - g k true false - g k true true) + c1 z l) / z.H,
    z.tx / 4 + (2 * (g k false false - g k false true) + c4 z l) / z.H', z.tx / 4 + (2 * (g k true false - g k true true) + c2 z l) / z.H')
  have hg : ∀ k k' r u, |g k r u - g k' r u| ≤ (1 / 10 ^ 3) * (l * dist k k') := by
    intro k k' r u
    have d1 : |cl k.1 - cl k'.1| ≤ dist k k' := (clamp_lip _ _ _).trans (by rw [← Real.dist_eq]; exact le_max_left _ _)
    have d2 : |cl k.2.1 - cl k'.2.1| ≤ dist k k' := (clamp_lip _ _ _).trans (by rw [← Real.dist_eq]; exact (le_max_left _ _).trans (le_max_right _ _))
    have d3 : |cl k.2.2 - cl k'.2.2| ≤ dist k k' := (clamp_lip _ _ _).trans (by rw [← Real.dist_eq]; exact (le_max_right _ _).trans (le_max_right _ _))
    have := B.lip hl.le (clamp_abs hl.le _) (clamp_abs hl.le _) (clamp_abs hl.le _) (clamp_abs hl.le _) (clamp_abs hl.le _) (clamp_abs hl.le _) d1 d2 d3 r u
    have e1 : g k r u - g k' r u = K * ((z.kid (cl k.1) (cl k.2.1) (cl k.2.2) r u).Psi (l / 2) - (z.kid (cl k'.1) (cl k'.2.1) (cl k'.2.2) r u).Psi (l / 2)) := by simp only [g]; ring
    rw [e1, abs_mul, abs_of_nonneg hK]
    have hD : 0 ≤ l * dist k k' := mul_nonneg hl.le dist_nonneg
    calc _ ≤ 1 / 10 ^ 11 * (660 * l * dist k k') := mul_le_mul hK' this (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  have hF : ContractingWith (1 / 2) F := by
    refine ⟨NNReal.half_lt_self one_ne_zero, LipschitzWith.of_dist_le_mul fun k k' => ?_⟩
    rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have hD : 0 ≤ l * dist k k' := mul_nonneg hl.le dist_nonneg
    have g1 := abs_le.1 (hg k k' false false)
    have g2 := abs_le.1 (hg k k' true false)
    have g3 := abs_le.1 (hg k k' true true)
    have g4 := abs_le.1 (hg k k' false true)
    refine max_le ?_ (max_le ?_ ?_)
    · rw [Real.dist_eq]
      simp only [F]
      rw [add_sub_add_left_eq_sub, ← sub_div]
      exact div_bd hl hH (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [Real.dist_eq]
      simp only [F]
      rw [add_sub_add_left_eq_sub, ← sub_div]
      exact div_bd hl hH' (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [Real.dist_eq]
      simp only [F]
      rw [add_sub_add_left_eq_sub, ← sub_div]
      exact div_bd hl hH' (abs_le.2 ⟨by linarith, by linarith⟩)
  obtain ⟨k, hk⟩ : ∃ k, F k = k := ⟨_, hF.fixedPoint_isFixedPt⟩
  have k1 : k.1 = z.ty / 4 + ((g k false false + g k false true - g k true false - g k true true) + c1 z l) / z.H := (congrArg Prod.fst hk).symm
  have k2 : k.2.1 = z.tx / 4 + (2 * (g k false false - g k false true) + c4 z l) / z.H' := (congrArg (fun p => p.2.1) hk).symm
  have k3 : k.2.2 = z.tx / 4 + (2 * (g k true false - g k true true) + c2 z l) / z.H' := (congrArg (fun p => p.2.2) hk).symm
  -- the fixed point is small
  obtain ⟨b1, b4, b2⟩ := B.c_le
  have a1 := abs_le.1 B.tx
  have a2 := abs_le.1 B.ty
  have hMe := B.Me
  have M0 := B.M0
  have eM : e * M ≤ l / 10000 * (l / 10000) := by rw [← he]; exact mul_le_mul_of_nonneg_left hMe (M0.trans hMe)
  have l2 : 0 < l ^ 2 := by positivity
  have psi0 : z.Psi l ≤ 1000 * l ^ 2 := by
    unfold Fr.Psi Fr.Q
    have t0 : e ≤ l := by linarith
    have t1 := sq_bd B.sxx t0
    have t2 := sq_bd B.sxy t0
    have t3 := sq_bd B.syx t0
    have t4 := sq_bd B.syy t0
    have tM : M ≤ l := by linarith
    have t5 := sq_bd B.tx tM
    have t6 := sq_bd B.ty tM
    have t7 := sq_bd B.al tM
    have t8 := sq_bd B.be tM
    have t9 := sq_bd B.ga tM
    have t10 := sq_bd B.ze tM
    have s1 : l * e ≤ l ^ 2 / 10000 := by rw [he]; linarith [show l * (l / 10000) = l ^ 2 / 10000 by ring]
    have s2 : l * M ≤ l * e := mul_le_mul_of_nonneg_left hMe hl.le
    linarith
  have psi : ∀ r u, 0 ≤ (z.kid (cl k.1) (cl k.2.1) (cl k.2.2) r u).Psi (l / 2) ∧ (z.kid (cl k.1) (cl k.2.1) (cl k.2.2) r u).Psi (l / 2) ≤ 10 ^ 6 * l ^ 2 := by
    intro r u
    refine ⟨Fr.Psi_nonneg _ _, ?_⟩
    have h := z.Psi_kid l (cl k.1 - z.ty / 4) (cl k.2.1 - z.tx / 4) (cl k.2.2 - z.tx / 4) r u
    rw [add_sub_cancel, add_sub_cancel, add_sub_cancel] at h
    have q : ∀ x t : ℝ, -M ≤ t → t ≤ M → (cl x - t / 4) ^ 2 ≤ 4 * l ^ 2 := by
      intro x t h1 h2
      have h3 := abs_le.1 (clamp_abs hl.le x)
      have h4 : |cl x - t / 4| ≤ 2 * l := abs_le.2 ⟨by linarith [h3.1], by linarith [h3.2]⟩
      calc _ ≤ (2 * l) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
        _ = _ := by ring
    have q1 := q k.1 _ a2.1 a2.2
    have q2 := q k.2.1 _ a1.1 a1.2
    have q3 := q k.2.2 _ a1.1 a1.2
    linarith
  have gd : ∀ r u r' u', |g k r u - g k r' u'| ≤ 2 / 10 ^ 5 * l ^ 2 := by
    intro r u r' u'
    have p1 := psi r u
    have p2 := psi r' u'
    have p3 := abs_le.1 (ha r u r' u')
    have p4 : d * l ^ 2 ≤ 1 / 10 ^ 6 * l ^ 2 := mul_le_mul_of_nonneg_right hd l2.le
    have p5 : K * (z.kid (cl k.1) (cl k.2.1) (cl k.2.2) r u).Psi (l / 2) ≤ 1 / 10 ^ 11 * (10 ^ 6 * l ^ 2) := mul_le_mul hK' p1.2 p1.1 (by norm_num)
    have p6 : K * (z.kid (cl k.1) (cl k.2.1) (cl k.2.2) r' u').Psi (l / 2) ≤ 1 / 10 ^ 11 * (10 ^ 6 * l ^ 2) := mul_le_mul hK' p2.2 p2.1 (by norm_num)
    have p7 := mul_nonneg hK p1.1
    have p8 := mul_nonneg hK p2.1
    simp only [g]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have sm : l / 10000 * (l / 10000) = l ^ 2 / 10 ^ 8 := by ring
  have el : e * (l / 2) = l ^ 2 / 20000 := by rw [he]; ring
  have g1 := abs_le.1 (gd false false true false)
  have g2 := abs_le.1 (gd false true true true)
  have g3 := abs_le.1 (gd false false false true)
  have g4 := abs_le.1 (gd true false true true)
  have b1' := abs_le.1 b1
  have b4' := abs_le.1 b4
  have b2' := abs_le.1 b2
  have R1 : |((g k false false + g k false true - g k true false - g k true true) + c1 z l) / z.H| ≤ e := div_bd hl hH (by rw [el]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have R4 : |(2 * (g k false false - g k false true) + c4 z l) / z.H'| ≤ e := div_bd hl hH' (by rw [el]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have R2 : |(2 * (g k true false - g k true true) + c2 z l) / z.H'| ≤ e := div_bd hl hH' (by rw [el]; exact abs_le.2 ⟨by linarith, by linarith⟩)
  have cle : ∀ x t ρ : ℝ, x = t / 4 + ρ → -M ≤ t → t ≤ M → |ρ| ≤ e → cl x = x := by
    intro x t ρ hx h1 h2 h3
    rw [abs_le] at h3
    have : x ≤ l := by linarith [h3.2]
    have : -l ≤ x := by linarith [h3.1]
    simp only [cl]
    rw [min_eq_right (by assumption), max_eq_right (by assumption)]
  refine ⟨_, _, _, R1, R4, R2, g k, fun r u => ?_, by field_simp, by field_simp, by field_simp⟩
  rw [← k1, ← k2, ← k3]
  simp only [g]
  rw [cle _ _ _ k1 a2.1 a2.2 R1, cle _ _ _ k2 a1.1 a1.2 R4, cle _ _ _ k3 a1.1 a1.2 R2]

omit B in
/-- **One step.** If the area of the frame pays for the needs `a` of the quarters and for its own distortion, then it can be cut into quarters
that all pay for their needs and their own distortion. -/
theorem step {z : Fr} {l K d : ℝ} (hl : 0 < l) (hz : z.Psi l ≤ (l / 10000) ^ 2) (hK : 0 ≤ K) (hK' : K ≤ 1 / 10 ^ 11) (a : Bool → Bool → ℝ) (hd0 : 0 ≤ d) (hd : d ≤ 1 / 10 ^ 6)
    (ha : ∀ r u r' u', |a r u - a r' u'| ≤ d * l ^ 2) (hA : sum4 a + K * z.Psi l + K * (2 * 10 ^ 6 * d ^ 2 * l ^ 2) ≤ z.area) :
    ∃ s tL tR : ℝ, ∀ r u, a r u + K * (z.kid s tL tR r u).Psi (l / 2) ≤ (z.kid s tL tR r u).area ∧ (z.kid s tL tR r u).Psi (l / 2) ≤ 1 / 2 * z.Psi l + 2 * 10 ^ 6 * d ^ 2 * l ^ 2 := by
  obtain ⟨M, B⟩ := bd_of_Psi (e := l / 10000) (by positivity) hz (by linarith)
  obtain ⟨r1, r4, r2, h1, h4, h2, g, hg, e1, e4, e2⟩ := B.fixed hl rfl hK hK' a hd ha
  refine ⟨z.ty / 4 + r1, z.tx / 4 + r4, z.tx / 4 + r2, ?_⟩
  set k := z.kid (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2) with hk
  have hH := B.H_ge
  have hH' := B.H'_ge
  have M0 := B.M0
  -- size of the error terms
  obtain ⟨ρ, hρ, hρe, ρ1, ρ4, ρ2⟩ : ∃ ρ, (ρ = |r1| ∨ ρ = |r4| ∨ ρ = |r2|) ∧ ρ ≤ l / 10000 ∧ |r1| ≤ ρ ∧ |r4| ≤ ρ ∧ |r2| ≤ ρ := by
    refine ⟨max |r1| (max |r4| |r2|), ?_, max_le h1 (max_le h4 h2), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
    rcases max_choice |r1| (max |r4| |r2|) with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (max_choice _ _)
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans ρ1
  have hD : ∀ r u r' u', |g r u - g r' u'| ≤ d * l ^ 2 + 1 / 10 ^ 9 * (l * (M + ρ)) := by
    intro r u r' u'
    have o1 := B.osc ρ1 ρ4 ρ2 hρe r u
    have o2 := B.osc ρ1 ρ4 ρ2 hρe r' u'
    have o3 := ha r u r' u'
    have o4 : g r u - g r' u' = (a r u - a r' u') + K * ((k r u).Psi (l / 2) - (k r' u').Psi (l / 2)) := by rw [hg, hg]; ring
    have o5 : |(k r u).Psi (l / 2) - (k r' u').Psi (l / 2)| ≤ 2 * (3000 * (l / 10000) * (M + ρ)) := by
      rw [abs_le] at *; constructor <;> linarith [o1.1, o1.2, o2.1, o2.2]
    have hp : 0 ≤ l * (M + ρ) := by positivity
    rw [o4]
    refine (abs_add_le _ _).trans (add_le_add o3 ?_)
    rw [abs_mul, abs_of_nonneg hK]
    calc _ ≤ 1 / 10 ^ 11 * (2 * (3000 * (l / 10000) * (M + ρ))) := mul_le_mul hK' o5 (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  obtain ⟨b1, b4, b2⟩ := B.c_le
  have small : ∀ {h r G c : ℝ}, l / 2 ≤ h → h * r = G + c → |c| ≤ 10 * (l / 10000) * M → |G| ≤ 2 * (d * l ^ 2 + 1 / 10 ^ 9 * (l * (M + ρ))) → |r| ≤ 4 * d * l + M / 400 + ρ / 10 ^ 8 := by
    intro h r G c hh e hc hG
    have h0 : 0 < h := by linarith
    have : r = (G + c) / h := by rw [← e]; field_simp
    rw [this]
    refine div_bd hl hh ((abs_add_le _ _).trans ((add_le_add hG hc).trans ?_))
    have : 0 ≤ l * M := by positivity
    have : 0 ≤ l * ρ := by positivity
    linarith
  have R1 := small hH e1 b1 (by
    have q1 := abs_le.1 (hD false false true false)
    have q2 := abs_le.1 (hD false true true true)
    exact abs_le.2 ⟨by linarith, by linarith⟩)
  have R4 := small hH' e4 b4 (by
    have q1 := abs_le.1 (hD false false false true)
    exact abs_le.2 ⟨by linarith, by linarith⟩)
  have R2 := small hH' e2 b2 (by
    have q1 := abs_le.1 (hD true false true true)
    exact abs_le.2 ⟨by linarith, by linarith⟩)
  have hdl : 0 ≤ d * l := by positivity
  have hρ' : ρ ≤ 5 * (d * l) + M / 390 := by rcases hρ with h | h | h <;> linarith
  have hr : r1 ^ 2 + r4 ^ 2 + r2 ^ 2 ≤ 150 * (d * l) ^ 2 + M ^ 2 / 20000 := by
    have h3 : ρ ^ 2 ≤ 50 * (d * l) ^ 2 + 2 * (M / 390) ^ 2 := by
      calc ρ ^ 2 ≤ (5 * (d * l) + M / 390) ^ 2 := pow_le_pow_left₀ hρ0 hρ' 2
        _ ≤ _ := by linarith [sq_nonneg (5 * (d * l) - M / 390), show (5 * (d * l) + M / 390) ^ 2 + (5 * (d * l) - M / 390) ^ 2 = 50 * (d * l) ^ 2 + 2 * (M / 390) ^ 2 by ring]
    have q1 : r1 ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ρ1 2
    have q4 : r4 ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ρ4 2
    have q2 : r2 ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ρ2 2
    have := sq_nonneg M
    linarith
  have hMQ := B.MQ
  have hQ : 64 * z.Q ≤ z.Psi l := by
    unfold Psi
    linarith [sq_nonneg (z.sxx l), sq_nonneg z.sxy, sq_nonneg z.syx, sq_nonneg (z.syy l)]
  have hdl2 : (d * l) ^ 2 = d ^ 2 * l ^ 2 := by ring
  have hdl3 := sq_nonneg (d * l)
  have hsum : sum4 g ≤ z.area := by
    have q1 := z.Psi_sum l r1 r4 r2
    have q2 : sum4 g = sum4 a + K * sum4 (fun r u => (k r u).Psi (l / 2)) := by simp only [sum4, hg]; ring
    have q3 : sum4 (fun r u => (k r u).Psi (l / 2)) ≤ z.Psi l + 2 * 10 ^ 6 * d ^ 2 * l ^ 2 := by linarith [z.Q_nonneg]
    have := mul_le_mul_of_nonneg_left q3 hK
    rw [q2]; linarith
  have hsa := z.area_kid (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2)
  have A1 := z.kink_s l _ (z.tx / 4 + r4) (z.tx / 4 + r2) _ (rfl : (z.kid (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2) false false).area + (z.kid (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2) false true).area = _)
  have A4 := z.kink_l l (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2) _ _ rfl rfl
  have A2 := z.kink_r l (z.ty / 4 + r1) (z.tx / 4 + r4) (z.tx / 4 + r2) _ _ rfl rfl
  rw [add_sub_cancel_left, e1] at A1
  rw [add_sub_cancel_left, e4] at A4
  rw [add_sub_cancel_left, e2] at A2
  rw [← hk] at hsa A1 A4 A2
  simp only [sum4] at hsa hsum
  unfold c1 at A1
  unfold c4 at A4
  unfold c2 at A2
  intro r u
  constructor
  · rw [← hg]
    match r, u with
    | false, false => linarith
    | true, false => linarith
    | true, true => linarith
    | false, true => linarith
  · have := z.Psi_kid l r1 r4 r2 r u
    have := z.Psi_nonneg l
    have e9 : 2 * 10 ^ 6 * d ^ 2 * l ^ 2 = 2 * 10 ^ 6 * (d * l) ^ 2 := by ring
    rw [e9]
    linarith

end Fr

end PlanarLayout
