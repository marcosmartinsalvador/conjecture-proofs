import conjectures.tree_drawing_area.Scale

/-! Section 5 of PROOF.md: one vertex with children that are not too large. -/

namespace TreeDrawingArea

open Filter Real

variable {V : Type*}

/-- what is used about the size of `h` -/
structure BigH (h : ℝ) : Prop where
  one : 1 ≤ h
  b1 : 32 ≤ h ^ (0.25 : ℝ)
  b2 : 2 * h ^ (1.8 : ℝ) ≤ h ^ (1.9 : ℝ)
  b3 : 2 * h ^ (0.8 : ℝ) ≤ h
  b4 : 4 * h ^ (-0.019 : ℝ) ≤ h ^ (-0.0132 : ℝ)
  b5 : 200 * h ^ (-0.036 : ℝ) ≤ h ^ (-0.0132 : ℝ)
  b6 : 200 * h ^ (1.512 : ℝ) ≤ h ^ (1.7868 : ℝ)
  b7 : 2 * h ^ (0.76 : ℝ) ≤ h ^ (0.8 : ℝ)
  b8 : 8 ≤ h ^ (0.036 : ℝ)

theorem ev_bigH : ∀ᶠ h : ℝ in atTop, BigH h := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), ev0 32 0.25 (by norm_num),
    ev 2 1.8 1.9 (by norm_num), ev 2 0.8 1 (by norm_num), ev 4 (-0.019) (-0.0132) (by norm_num),
    ev 200 (-0.036) (-0.0132) (by norm_num), ev 200 1.512 1.7868 (by norm_num),
    ev 2 0.76 0.8 (by norm_num), ev0 8 0.036 (by norm_num)] with h h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, by simpa using h3, h4, h5, h6, h7, h8⟩

theorem sm_mass (C0 : ℝ) (F : List (Tr V)) : sm (mass C0) F = C0 * wF F := by
  induction F with
  | nil => simp
  | cons t F ih => simp only [sm_cons, ih, wF_cons, mass]; push_cast; ring

/-- the narrow case of 5.1 -/
theorem star_narrow {C0 A : ℝ} (hC : 1 ≤ C0) {h : ℕ} (H : BigH h) (hCh : C0 ≤ h)
    (hyp : Hyp V C0 A) {d L : ℕ} (hd : h ≤ 2 * d) (hd' : d ≤ h) (hA : (L : ℝ) * d < A)
    (hL : (h : ℝ) ^ (0.25 : ℝ) ≤ L) (hL' : (L : ℝ) ≤ (h : ℝ) ^ (0.8 : ℝ)) {a : V} {F : List (Tr V)}
    (hn : (a :: vsF F).Nodup)
    (hx : (2 - (h : ℝ) ^ (-0.019 : ℝ)) * (C0 * wF F) + (h : ℝ) ^ (0.25 : ℝ) * d ≤ L * d) :
    BoxOK a F L d := by
  have h1 := H.one
  have h0 : (0 : ℝ) < h := by linarith
  have rp : ∀ a b : ℝ, (h : ℝ) ^ a * (h : ℝ) ^ b = (h : ℝ) ^ (a + b) :=
    fun a b => (rpow_add h0 a b).symm
  have ps : ∀ a : ℝ, 0 < (h : ℝ) ^ a := fun a => rpow_pos_of_pos h0 a
  have hdR : (h : ℝ) ≤ 2 * d := by exact_mod_cast hd
  have hdR' : (d : ℝ) ≤ h := by exact_mod_cast hd'
  have hd0 : (0 : ℝ) < d := by linarith
  have b1 := H.b1
  have hy : (h : ℝ) ^ (-0.019 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hw : (0 : ℝ) ≤ wF F := by positivity
  have hx0 : 0 ≤ C0 * wF F := by positivity
  have hLd : (L : ℝ) * d ≤ (h : ℝ) ^ (1.8 : ℝ) := by
    have e : (h : ℝ) ^ (0.8 : ℝ) * h = (h : ℝ) ^ (1.8 : ℝ) := by
      nth_rw 2 [← rpow_one (h : ℝ)]; rw [rp]; norm_num
    rw [← e]; exact mul_le_mul hL' hdR' hd0.le (ps _).le
  have hxle : C0 * wF F ≤ (h : ℝ) ^ (1.8 : ℝ) := by
    have : 0 ≤ (h : ℝ) ^ (0.25 : ℝ) * d := by have := ps 0.25; positivity
    nlinarith
  have hC18 : C0 ≤ (h : ℝ) ^ (1.8 : ℝ) := hCh.trans (by
    nth_rw 1 [← rpow_one (h : ℝ)]; exact rpow_le_rpow_of_exponent_le h1 (by norm_num))
  refine (hyp a F d L hn ?_ ?_ ?_ (by rwa [mul_comm]) ?_).swap
  · exact_mod_cast b1.trans hL
  · have := H.b3
    exact_mod_cast (by linarith : (L : ℝ) ≤ d)
  · have e : ((h : ℝ) ^ (0.25 : ℝ)) ^ 4 = h := by
      rw [← rpow_natCast, ← rpow_mul h0.le]; norm_num
    have : ((h : ℝ) ^ (0.25 : ℝ)) ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ (ps _).le hL 4
    rw [e] at this
    exact_mod_cast hdR'.trans this
  · have hX : 0 < C0 * (1 + (wF F : ℝ)) := by positivity
    have hX2 : C0 * (1 + (wF F : ℝ)) ≤ (h : ℝ) ^ (1.9 : ℝ) := by have := H.b2; linarith
    have hz : (h : ℝ) ^ (-0.019 : ℝ) ≤ (C0 * (1 + (wF F : ℝ))) ^ (-0.01 : ℝ) := by
      have := rpow_le_rpow_of_nonpos hX hX2 (by norm_num : (-0.01 : ℝ) ≤ 0)
      rw [← rpow_mul h0.le] at this
      norm_num at this ⊢
      exact this
    unfold gm
    rw [rpow99 hX]
    have k1 := mul_le_mul_of_nonneg_left hz hX.le
    have k2 : 2 * C0 ≤ (h : ℝ) ^ (0.25 : ℝ) * d := by
      have : 32 * (d : ℝ) ≤ (h : ℝ) ^ (0.25 : ℝ) * d := mul_le_mul_of_nonneg_right b1 hd0.le
      linarith
    have k3 := mul_nonneg (by linarith : 0 ≤ C0) (ps (-0.019)).le
    nlinarith

set_option maxHeartbeats 1000000 in
/-- the wide case of 5.1 -/
theorem star_wide {C0 A : ℝ} (hC : 1 ≤ C0)
    (hbig : ∀ D : ℝ, 1 ≤ D → C0 ≤ D ^ (1.85 : ℝ) → Big D) {h : ℕ} (H : BigH h) (hCh : C0 ≤ h)
    (hyp : Hyp V C0 A) {d L : ℕ} (hd : h ≤ 2 * d) (hA : (h : ℝ) * h ≤ A)
    (hL : (h : ℝ) ^ (0.8 : ℝ) ≤ L) {a : V} {F : List (Tr V)}
    (hn : (a :: vsF F).Nodup) (hF : ∀ t ∈ F, mass C0 t ≤ (h : ℝ) ^ (1.32 : ℝ))
    (hx : (2 - (h : ℝ) ^ (-0.019 : ℝ)) * (C0 * wF F) ≤ L * d) :
    BoxOK a F L d := by
  have h1 := H.one
  have h0 : (0 : ℝ) < h := by linarith
  have rp : ∀ a b : ℝ, (h : ℝ) ^ a * (h : ℝ) ^ b = (h : ℝ) ^ (a + b) :=
    fun a b => (rpow_add h0 a b).symm
  have ps : ∀ a : ℝ, 0 < (h : ℝ) ^ a := fun a => rpow_pos_of_pos h0 a
  have mo : ∀ a b : ℝ, a ≤ b → (h : ℝ) ^ a ≤ (h : ℝ) ^ b :=
    fun a b hab => rpow_le_rpow_of_exponent_le h1 hab
  have e1 : (h : ℝ) = (h : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
  have hdR : (h : ℝ) ≤ 2 * d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL0 : (0 : ℝ) < L := lt_of_lt_of_le (ps _) hL
  -- the grid of the triangles
  obtain ⟨g, hg⟩ : ∃ g : ℕ, g = ⌈(h : ℝ) ^ (0.76 : ℝ)⌉₊ := ⟨_, rfl⟩
  have g1 : (h : ℝ) ^ (0.76 : ℝ) ≤ g := by rw [hg]; exact Nat.le_ceil _
  have g2 : (g : ℝ) ≤ 2 * (h : ℝ) ^ (0.76 : ℝ) := by
    have h2 : (g : ℝ) < (h : ℝ) ^ (0.76 : ℝ) + 1 := by
      rw [hg]; exact Nat.ceil_lt_add_one (ps _).le
    have h3 : (1 : ℝ) ≤ (h : ℝ) ^ (0.76 : ℝ) := one_le_rpow h1 (by norm_num)
    linarith
  have g0 : (0 : ℝ) < g := lt_of_lt_of_le (ps _) g1
  have g0' : 0 < g := by exact_mod_cast g0
  have gL : (g : ℝ) ≤ L * (2 * (h : ℝ) ^ (-0.04 : ℝ)) := by
    have e : (h : ℝ) ^ (0.8 : ℝ) * (h : ℝ) ^ (-0.04 : ℝ) = (h : ℝ) ^ (0.76 : ℝ) := by
      rw [rp]; norm_num
    have := mul_le_mul_of_nonneg_right hL (ps (-0.04)).le
    linarith
  have gd : (g : ℝ) ≤ d * (4 * (h : ℝ) ^ (-0.24 : ℝ)) := by
    have e : (h : ℝ) * (h : ℝ) ^ (-0.24 : ℝ) = (h : ℝ) ^ (0.76 : ℝ) := by
      nth_rw 1 [e1]; rw [rp]; norm_num
    have := mul_le_mul_of_nonneg_right hdR (ps (-0.24)).le
    linarith
  have b5 := H.b5
  have z1 : (h : ℝ) ^ (-0.0132 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have k1 := mo (-0.04) (-0.036) (by norm_num)
  have k2 := mo (-0.24) (-0.036) (by norm_num)
  have ps36 := ps (-0.036)
  have gL' : g ≤ L := by
    have : (g : ℝ) ≤ L * 1 := gL.trans (mul_le_mul_of_nonneg_left (by linarith) hL0.le)
    exact_mod_cast (by linarith : (g : ℝ) ≤ L)
  have gd' : g ≤ d := by
    have : (g : ℝ) ≤ d * 1 := gd.trans (mul_le_mul_of_nonneg_left (by linarith) hd0.le)
    exact_mod_cast (by linarith : (g : ℝ) ≤ d)
  have hP : 0 < L / g := Nat.div_pos gL' g0'
  have hQ : 0 < d / g := Nat.div_pos gd' g0'
  obtain ⟨L1, u1, u2, u3⟩ := box_cut V (g := g) (P := L / g) (Q := d / g) (l := L) (d := d) g0' hP hQ
    (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  -- the area
  have ka : (L : ℝ) - g ≤ (L / g : ℕ) * g := by
    have : L < (L / g : ℕ) * g + g := Nat.lt_div_mul_add g0'
    have : (L : ℝ) < (L / g : ℕ) * g + g := by exact_mod_cast this
    linarith
  have kb : (d : ℝ) - g ≤ (d / g : ℕ) * g := by
    have : d < (d / g : ℕ) * g + g := Nat.lt_div_mul_add g0'
    have : (d : ℝ) < (d / g : ℕ) * g + g := by exact_mod_cast this
    linarith
  have area1 : L * d * (1 - 6 * (h : ℝ) ^ (-0.036 : ℝ)) ≤ arL L1 := by
    rw [u2]
    have q1 : (L : ℝ) * (1 - 2 * (h : ℝ) ^ (-0.036 : ℝ)) ≤ (L / g : ℕ) * g := by
      refine le_trans ?_ ka
      have := mul_le_mul_of_nonneg_left k1 hL0.le
      linarith
    have q2 : (d : ℝ) * (1 - 4 * (h : ℝ) ^ (-0.036 : ℝ)) ≤ (d / g : ℕ) * g := by
      refine le_trans ?_ kb
      have := mul_le_mul_of_nonneg_left k2 hd0.le
      linarith
    have q3 := mul_le_mul q1 q2 (mul_nonneg hd0.le (by linarith)) (by positivity)
    have q4 : 0 ≤ (L : ℝ) * d * (8 * ((h : ℝ) ^ (-0.036 : ℝ) * (h : ℝ) ^ (-0.036 : ℝ))) := by
      positivity
    linarith
  -- the first scale
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (h : ℝ) ^ (0.72 : ℝ) := ⟨_, rfl⟩
  have pw : ∀ a : ℝ, D ^ a = (h : ℝ) ^ (0.72 * a) := fun a => by rw [hD, ← rpow_mul h0.le]
  have hD1 : 1 ≤ D := by rw [hD]; exact one_le_rpow h1 (by norm_num)
  have hD0 : 0 < D := by linarith
  have eK : D ^ (0.05 : ℝ) = (h : ℝ) ^ (0.036 : ℝ) := by rw [pw]; norm_num
  have eDK : D * D ^ (0.05 : ℝ) = (h : ℝ) ^ (0.756 : ℝ) := by rw [eK, hD, rp]; norm_num
  have e185 : D ^ (1.85 : ℝ) = (h : ℝ) ^ (1.332 : ℝ) := by rw [pw]; norm_num
  have e21 : D ^ (2.1 : ℝ) = (h : ℝ) ^ (1.512 : ℝ) := by rw [pw]; norm_num
  have b8 := H.b8
  obtain ⟨L2, v1, v2, v3⟩ := refine_list V hD0 (by rw [eK]; linarith : (4 : ℝ) ≤ D ^ (0.05 : ℝ)) L1
    (by
      intro p hp
      obtain ⟨w1, w2, w3, w4⟩ := u1 p hp
      have : 1 / (g : ℝ) ≤ 1 / (D * D ^ (0.05 : ℝ)) := by
        apply one_div_le_one_div_of_le (by positivity)
        rw [eDK]; exact (mo _ _ (by norm_num)).trans g1
      exact ⟨w1, w2.trans this, w3, w4.trans this⟩)
  obtain ⟨n, hn2⟩ := pow_unbounded_of_one_lt D (by norm_num : (1 : ℝ) < 2)
  have b6 := H.b6
  have hLd : (h : ℝ) ^ (1.8 : ℝ) / 2 ≤ L * d := by
    have e : (h : ℝ) ^ (0.8 : ℝ) * h = (h : ℝ) ^ (1.8 : ℝ) := by
      nth_rw 2 [e1]; rw [rp]; norm_num
    have := mul_le_mul hL (by linarith : (h : ℝ) / 2 ≤ d) (by positivity) hL0.le
    linarith
  obtain ⟨F', x1, x2⟩ := scale hC hbig hyp a n D hD1 hn2.le
    (by
      rw [e21]; refine lt_of_lt_of_le ?_ hA
      have e : (h : ℝ) * h = (h : ℝ) ^ (2 : ℝ) := by nth_rw 1 2 [e1]; rw [rp]; norm_num
      rw [e]
      have := mo 1.7868 2 (by norm_num)
      have := ps 1.512
      linarith) L2 F hn v1
    (fun t ht => (hF t ht).trans (by rw [e185]; exact mo _ _ (by norm_num)))
    (by
      refine le_trans ?_ v2
      rw [e21, eK]
      have b4 := H.b4
      set z := (h : ℝ) ^ (-0.0132 : ℝ) with hz
      set y := (h : ℝ) ^ (-0.019 : ℝ) with hy
      set k := (h : ℝ) ^ (-0.036 : ℝ) with hk
      have zp : 0 < z := ps _
      have yp : 0 < y := ps _
      have q1 : sm (fun t => GD D (mass C0 t)) F ≤ (2 - z / 2) * (C0 * wF F) := by
        rw [← sm_mass, ← sm_mul]
        apply sm_le
        intro t ht
        have t1 : 1 ≤ mass C0 t := hC.trans (mass_ge (by linarith) t)
        have t0 : 0 < mass C0 t := by linarith
        have t2 : z ≤ (mass C0 t) ^ (-0.01 : ℝ) := by
          have := rpow_le_rpow_of_nonpos t0 (hF t ht) (by norm_num : (-0.01 : ℝ) ≤ 0)
          rw [← rpow_mul h0.le] at this
          norm_num at this
          rw [hz]; norm_num
          exact this
        have t3 : 0 ≤ mass C0 t * D ^ (-0.03 : ℝ) := by positivity
        unfold GD
        rw [rpow99 t0]
        have := mul_le_mul_of_nonneg_left t2 t0.le
        linarith
      have x0 : 0 ≤ C0 * (wF F : ℝ) := by positivity
      have q2 : (2 - z / 2) * (C0 * wF F) ≤ (1 - z / 8) * ((2 - y) * (C0 * wF F)) := by
        have : (2 - z / 2) ≤ (1 - z / 8) * (2 - y) := by nlinarith
        have := mul_le_mul_of_nonneg_right this x0
        linarith
      have q3 : (1 - z / 8) * ((2 - y) * (C0 * wF F)) ≤ (1 - z / 8) * (L * d) :=
        mul_le_mul_of_nonneg_left hx (by linarith)
      have eK2 : 4 / (h : ℝ) ^ (0.036 : ℝ) = 4 * k := by rw [hk, rpow_neg h0.le]; ring
      rw [eK2]
      have q4 := mul_le_mul_of_nonneg_left area1 (by linarith : 0 ≤ 1 - 4 * k)
      refine le_trans ?_ q4
      have Ld0 : (0 : ℝ) < L * d := by positivity
      have q5 : L * d * (1 - 10 * k) ≤ (1 - 4 * k) * (L * d * (1 - 6 * k)) := by
        have : 0 ≤ (L : ℝ) * d * (24 * (k * k)) := by positivity
        linarith
      refine le_trans ?_ q5
      -- what is left pays for the last term
      have q6 : 2 * (h : ℝ) ^ (1.512 : ℝ) ≤ L * d * (z / 16) := by
        have e : (h : ℝ) ^ (1.8 : ℝ) * z = (h : ℝ) ^ (1.7868 : ℝ) := by rw [hz, rp]; norm_num
        have := mul_le_mul_of_nonneg_right hLd (by positivity : 0 ≤ z / 16)
        have := ps 1.512
        linarith
      have q7 : (L : ℝ) * d * (z / 16) ≤ L * d * (z / 8 - 10 * k) :=
        mul_le_mul_of_nonneg_left (by linarith) Ld0.le
      linarith)
  obtain ⟨F2, y1, y2⟩ := v3 a F' x1 (nodup_perm x2.symm hn)
  have := u3 a F2 y1 (by rw [y2]; exact nodup_perm x2.symm hn)
  rw [y2] at this
  exact this.perm x2

/-- 5.1 -/
theorem star_box {C0 A : ℝ} (hC : 1 ≤ C0)
    (hbig : ∀ D : ℝ, 1 ≤ D → C0 ≤ D ^ (1.85 : ℝ) → Big D) {h : ℕ} (H : BigH h) (hCh : C0 ≤ h)
    (hyp : Hyp V C0 A) {d L : ℕ} (hd : h ≤ 2 * d) (hd' : d ≤ h) (hA : (h : ℝ) * h ≤ A)
    (hA' : (L : ℝ) * d < A) (hL : (h : ℝ) ^ (0.25 : ℝ) ≤ L) {a : V} {F : List (Tr V)}
    (hn : (a :: vsF F).Nodup) (hF : ∀ t ∈ F, mass C0 t ≤ (h : ℝ) ^ (1.32 : ℝ))
    (hx : (2 - (h : ℝ) ^ (-0.019 : ℝ)) * (C0 * wF F) + (h : ℝ) ^ (0.25 : ℝ) * d ≤ L * d) :
    BoxOK a F L d := by
  rcases le_total (L : ℝ) ((h : ℝ) ^ (0.8 : ℝ)) with h1 | h1
  · exact star_narrow hC H hCh hyp hd hd' hA' hL h1 hn hx
  · refine star_wide hC hbig H hCh hyp hd hA h1 hn hF ?_
    have : 0 ≤ (h : ℝ) ^ (0.25 : ℝ) * d := by positivity
    linarith

end TreeDrawingArea
