import conjectures.dirac_motzkin_explicit.Defect

/-! The six faces around a line with three points, in cyclic order. -/

namespace DME

open Classical

variable {P : Finset V}

/-- `A` is a face at the line `v`, between the slot `(x,b)` and the slot `(y,b')` -/
def Fc (P v : Finset V) (s s' : V × Bool) : Prop := ∃ A, Cor P A s.1 s'.1 ∧ ln P s.1 s'.1 = v ∧
  (∃ z, Nd P s.2 s.1 v (ln P s.1 z) ∧ Cor P A s.1 z) ∧ (∃ z, Nd P s'.2 s'.1 v (ln P s'.1 z) ∧ Cor P A s'.1 z)

lemma Fc.symm {v : Finset V} {s s' : V × Bool} (F : Fc P v s s') : Fc P v s' s := by
  obtain ⟨A, c, e, a, b⟩ := F
  exact ⟨A, c.symm, by rw [ln_comm]; exact e, b, a⟩

lemma neg_of {X C R : ℝ} (h : 0 < X * C * R) (hC : 0 < C) (hR : R < 0) : X < 0 := by
  by_contra hc
  push Not at hc
  have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc hC.le) hR.le
  linarith

lemma pos_of {X C R : ℝ} (h : 0 < X * C * R) (hC : 0 < C) (hR : 0 < R) : 0 < X := by
  by_contra hc
  push Not at hc
  have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hC.le) hR.le
  linarith

/-- the sign of the third point -/
lemma slot_sign (h : Cfg P) {A : Finset V} {x y z z' : V} {b : Bool} (h3 : 3 ≤ (Sl P x).card) (c : Cor P A x y)
    (n : Nd P b x (ln P x y) (ln P x z')) (c' : Cor P A x z') {k : ℝ} (hk : ∀ p ∈ P, 0 ≤ k * (sg A p * D x y p)) (k0 : k ≠ 0)
    (hz : z ∈ P) (hzx : z ≠ x) (hD : D x y z = 0) :
    (b = true → k * sg A z * ((y 0 - x 0) * (z 0 - x 0)) < 0) ∧ (b = false → 0 < k * sg A z * ((y 0 - x 0) * (z 0 - x 0))) := by
  have hx := hull_sub c.hx
  have hy := hull_sub c.hy
  have hz' := hull_sub c'.hy
  have hyx := c.ne.symm
  have hzx' := c'.ne.symm
  obtain ⟨m, hm⟩ := exists_gap h c.cut c.hx ⟨y, hy, hyx⟩
  have gy := gap_ends h hx hy hyx hm c.side
  have gz := gap_ends h hx hz' hzx' hm c'.side
  have n1 : nx (Sl P x) m ≠ m := by
    have := nx_iter_ne hm.1 (j := 1) (by norm_num) (by omega); simpa using this
  have n2 : nx (Sl P x) (nx (Sl P x) m) ≠ m := by
    have := nx_iter_ne hm.1 (j := 2) (by norm_num) (by omega); simpa using this
  have n3 : nx (Sl P x) (nx (Sl P x) m) ≠ nx (Sl P x) m := by
    intro e; exact n1 (nx_inj (nx_mem hm.1) hm.1 e)
  -- a point off the line
  obtain ⟨p, hp, hpD⟩ := h.nc (cr x y) (h.cr_ne hx hy c.ne)
  rw [lin_cr] at hpD
  have hpx : p ≠ x := by rintro rfl; exact hpD (D_left _ _)
  have dy := h.dx hx hy hyx
  have dp := h.dx hx hp hpx
  have hs : sl x z = sl x y := (h.sl_eq_iff hx hy hz hyx hzx).mpr hD
  have eD := h.D_sl hx hy hp hyx hpx
  have hps : sl x p - sl x y ≠ 0 := by intro h0; rw [eD, h0, mul_zero] at hpD; exact hpD rfl
  have K1 : 0 < k * (sg A p * D x y p) := lt_of_le_of_ne (hk p hp) (Ne.symm (mul_ne_zero k0 (mul_ne_zero (sg_ne _ _) hpD)))
  obtain ⟨hmS, t, ht1, ht2, d, d0, G⟩ := id hm
  have G1 := G p hp hpx
  have G2 := G z hz hzx
  rw [hs] at G2
  rw [eD] at K1
  have M := mul_pos (mul_pos G1 K1) G2
  have hC : 0 < d ^ 2 * (sg A p * sg A p) * (p 0 - x 0) ^ 2 := by
    rw [sg_sq, mul_one]; exact mul_pos (pow_pos' d0) (pow_pos' dp)
  have M' : 0 < (k * sg A z * ((y 0 - x 0) * (z 0 - x 0))) * (d ^ 2 * (sg A p * sg A p) * (p 0 - x 0) ^ 2) *
      ((sl x p - t) * (sl x p - sl x y) * (sl x y - t)) := by
    have e : (k * sg A z * ((y 0 - x 0) * (z 0 - x 0))) * (d ^ 2 * (sg A p * sg A p) * (p 0 - x 0) ^ 2) *
      ((sl x p - t) * (sl x p - sl x y) * (sl x y - t)) =
      d * (sg A p * ((p 0 - x 0) * (sl x p - t))) * (k * (sg A p * ((y 0 - x 0) * (p 0 - x 0) * (sl x p - sl x y)))) *
        (d * (sg A z * ((z 0 - x 0) * (sl x y - t)))) := by ring
    rw [e]; exact M
  have hpS := mem_Sl hp hpx
  constructor
  · rintro rfl
    obtain ⟨a1, ha1, a2, ha2, a3, a4, a5, a6, a7⟩ := n
    rw [(ln_eq_iff h hx hy ha1 hyx a3).mp a5, (ln_eq_iff h hx hz' ha2 hzx' a4).mp a6] at a7
    have ym : sl x y = m := by
      rcases gy with e | e
      · exact e
      · exfalso; rw [e] at a7
        rcases gz with e' | e'
        · exact n2 (by rw [← a7, e'])
        · exact n3 (by rw [← a7, e'])
    refine neg_of M' hC (mul_neg_of_pos_of_neg ?_ (by rw [ym]; linarith))
    rcases lt_or_gt_of_ne hps with hl | hl
    · exact mul_pos_of_neg_of_neg (by rw [ym] at hl; linarith) hl
    · have := ht2 _ hpS (by rw [ym] at hl; linarith)
      exact mul_pos (by linarith) hl
  · rintro rfl
    obtain ⟨a1, ha1, a2, ha2, a3, a4, a5, a6, a7⟩ := n
    rw [(ln_eq_iff h hx hz' ha1 hzx' a3).mp a5, (ln_eq_iff h hx hy ha2 hyx a4).mp a6] at a7
    have ym : sl x y = nx (Sl P x) m := by
      rcases gy with e | e
      · exfalso; rw [e] at a7
        rcases gz with e' | e'
        · rw [e'] at a7; exact n1 a7.symm
        · rw [e'] at a7; exact n2 a7.symm
      · exact e
    refine pos_of M' hC ?_
    have hyS := mem_Sl hy hyx
    rcases lt_or_ge m (sl x y) with hl | hl
    · -- no turn
      have h1 := ht2 _ hyS hl
      refine mul_pos ?_ (by linarith)
      rcases lt_or_gt_of_ne hps with hl2 | hl2
      · have h2 : sl x p ≤ m := by
          by_contra hc; push Not at hc
          have := (nx_up hpS hc).2
          rw [← ym] at this; linarith
        exact mul_pos_of_neg_of_neg (by linarith) hl2
      · exact mul_pos (by linarith) hl2
    · -- the turn
      have h1 : ∀ s ∈ Sl P x, s ≤ m := by
        intro s hs'
        by_contra hc; push Not at hc
        have := (nx_up hs' hc).1
        rw [← ym] at this; linarith
      have h2 := nx_top h1 hpS
      rw [← ym] at h2
      have h3 := h1 _ hpS
      have h4 : 0 < sl x p - sl x y := lt_of_le_of_ne (by linarith) (Ne.symm hps)
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) h4) (by linarith)
where
  pow_pos' {a : ℝ} (h : a ≠ 0) : 0 < a ^ 2 := by positivity

/-- two slots at a face: how the directions are related -/
lemma Fc.par (h : Cfg P) (h3 : ∀ x ∈ P, 3 ≤ (Sl P x).card) {v : Finset V} {x y z : V} {b b' : Bool} (F : Fc P v (x, b) (y, b')) (hz : z ∈ v)
    (hzx : z ≠ x) (hzy : z ≠ y) : (b = b' ∧ 0 < (z 0 - x 0) * (z 0 - y 0)) ∨ (b = !b' ∧ (z 0 - x 0) * (z 0 - y 0) < 0) := by
  obtain ⟨A, c, rfl, ⟨z1, n1, c1⟩, ⟨z2, n2, c2⟩⟩ := F
  dsimp only at c n1 c1 n2 c2 hz
  obtain ⟨hzP, hD⟩ := mem_ln.mp hz
  obtain ⟨k, k0, hk⟩ := c.side
  have hx := hull_sub c.hx
  have hy := hull_sub c.hy
  obtain ⟨s1, s2⟩ := slot_sign h (h3 x hx) c n1 c1 hk k0 hzP hzx hD
  rw [ln_comm x y] at n2
  obtain ⟨t1, t2⟩ := slot_sign h (h3 y hy) c.symm n2 c2 (k := -k) (fun p hp => by have := hk p hp; rw [D_swap x y p]; linarith)
    (neg_ne_zero.mpr k0) hzP hzy (by rw [D_swap, hD, neg_zero])
  have hC : 0 < (k * sg A z) ^ 2 * (y 0 - x 0) ^ 2 := by
    have := h.dx hx hy c.ne.symm
    have := mul_ne_zero k0 (sg_ne A z)
    positivity
  have e : (k * sg A z * ((y 0 - x 0) * (z 0 - x 0))) * (-k * sg A z * ((x 0 - y 0) * (z 0 - y 0))) =
      ((z 0 - x 0) * (z 0 - y 0)) * ((k * sg A z) ^ 2 * (y 0 - x 0) ^ 2) * 1 := by ring
  have pos : 0 < (k * sg A z * ((y 0 - x 0) * (z 0 - x 0))) * (-k * sg A z * ((x 0 - y 0) * (z 0 - y 0))) →
      0 < (z 0 - x 0) * (z 0 - y 0) := fun hp => by rw [e] at hp; exact pos_of hp hC one_pos
  have neg : (k * sg A z * ((y 0 - x 0) * (z 0 - x 0))) * (-k * sg A z * ((x 0 - y 0) * (z 0 - y 0))) < 0 →
      (z 0 - x 0) * (z 0 - y 0) < 0 := fun hp => by
    rw [e] at hp
    exact neg_of (C := (k * sg A z) ^ 2 * (y 0 - x 0) ^ 2) (R := -1) (by linarith) hC (by norm_num)
  cases b <;> cases b'
  · exact Or.inl ⟨rfl, pos (mul_pos (s2 rfl) (t2 rfl))⟩
  · exact Or.inr ⟨rfl, neg (mul_neg_of_pos_of_neg (s2 rfl) (t1 rfl))⟩
  · exact Or.inr ⟨rfl, neg (mul_neg_of_neg_of_pos (s1 rfl) (t2 rfl))⟩
  · exact Or.inl ⟨rfl, pos (mul_pos_of_neg_of_neg (s1 rfl) (t1 rfl))⟩

/-- there is a face at every slot and every other point -/
lemma Fc.ex (h : Cfg P) {v : Finset V} (hv : v ∈ Ls P) {x y z : V} (e : v = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (b : Bool) :
    ∃ b', Fc P v (x, b) (y, b') := by
  have hx : x ∈ v := by rw [e]; simp
  have hy : y ∈ v := by rw [e]; simp
  have hz : z ∈ v := by rw [e]; simp
  have hxP := Ls_sub hv hx
  obtain ⟨v', n⟩ := Nd.ex h b hxP (mem_At.mpr ⟨hv, hx⟩)
  obtain ⟨A, y1, z1, c1, c2, e1, rfl⟩ := next_face h hxP n
  have hy1 : y1 ∈ v := by rw [← e1]; exact ln_self_right (hull_sub c1.hy)
  have fin : ∀ B, Cor P B x y → (∃ w, Nd P b x v (ln P x w) ∧ Cor P B x w) → ∃ b', Fc P v (x, b) (y, b') := by
    intro B c hw
    obtain ⟨b', w, n', c'⟩ := other h c.symm
    have ev := Ls_eq h hv hx hy hxy
    refine ⟨b', B, c, ev, hw, w, ?_, c'⟩
    rw [ln_comm, ev] at n'; exact n'
  rw [e] at hy1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
  rcases hy1 with rfl | rfl | rfl
  · exact absurd rfl c1.ne
  · exact fin A c1 ⟨z1, n, c2⟩
  · have hl : ln P x y1 = {x, y1, y} := by rw [e1, e]; ext; simp; tauto
    obtain ⟨c3, -⟩ := turn h c1 hl hxy.symm hyz
    have f : FaceAt P (flip A x) x z1 := by
      obtain ⟨k, k0, hk⟩ := c2.side
      refine ⟨k, k0, fun p hp => ?_⟩
      by_cases hpx : p = x
      · subst hpx; rw [D_left]; simp
      · rw [sg_flip_ne hpx]; exact hk p hp
    obtain ⟨w, -, -, e4, c4⟩ := face_cor h c3.cut c3.hx (hull_sub c2.hy) c2.ne.symm f
    exact fin _ c3 ⟨w, by rw [e4]; exact n, c4⟩

/-- **The six slots around a line with three points, in cyclic order.** -/
lemma hexa (h : Cfg P) (h3 : ∀ x ∈ P, 3 ≤ (Sl P x).card) {v : Finset V} (hv : v ∈ Ls P) (hc : v.card = 3) :
    ∃ s : Fin 6 → V × Bool, Function.Injective s ∧ Finset.univ.image s = v ×ˢ Finset.univ ∧
      (∀ i, (s (i + 3)).1 = (s i).1) ∧ (∀ i, (s i).1 ≠ (s (i + 1)).1) ∧ ∀ i, Fc P v (s i) (s (i + 1)) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, e⟩ := Finset.card_eq_three.mp hc
  have hx : x ∈ v := by rw [e]; simp
  have hy : y ∈ v := by rw [e]; simp
  have hz : z ∈ v := by rw [e]; simp
  have ey : v = {y, z, x} := by rw [e]; ext; simp; tauto
  have ez : v = {z, x, y} := by rw [e]; ext; simp; tauto
  have k1 : ∀ b, ∃ b', Fc P v (x, b) (y, b') := Fc.ex h hv e hxy hxz hyz
  have k2 : ∀ b, ∃ b', Fc P v (y, b) (z, b') := Fc.ex h hv ey hyz hxy.symm hxz.symm
  have k3 : ∀ b, ∃ b', Fc P v (z, b) (x, b') := Fc.ex h hv ez hxz.symm hyz.symm hxy
  have hprod : ((z 0 - x 0) * (z 0 - y 0)) * ((x 0 - y 0) * (x 0 - z 0)) * ((y 0 - z 0) * (y 0 - x 0)) < 0 := by
    have a1 := h.dx (Ls_sub hv hx) (Ls_sub hv hy) hxy.symm
    have a2 := h.dx (Ls_sub hv hx) (Ls_sub hv hz) hxz.symm
    have a3 := h.dx (Ls_sub hv hy) (Ls_sub hv hz) hyz.symm
    have : 0 < (y 0 - x 0) ^ 2 * (z 0 - x 0) ^ 2 * (z 0 - y 0) ^ 2 := by positivity
    nlinarith
  -- the directions
  have main : ∃ e1 e2 e3 : Bool, (e1 ^^ e2 ^^ e3) = true ∧ (∀ b, Fc P v (x, b) (y, b ^^ e1)) ∧ (∀ b, Fc P v (y, b) (z, b ^^ e2)) ∧
      ∀ b, Fc P v (z, b) (x, b ^^ e3) := by
    have gen : ∀ {x y z : V}, (∀ b, ∃ b', Fc P v (x, b) (y, b')) → z ∈ v → z ≠ x → z ≠ y →
        (0 < (z 0 - x 0) * (z 0 - y 0) ∧ ∀ b, Fc P v (x, b) (y, b ^^ false)) ∨
          ((z 0 - x 0) * (z 0 - y 0) < 0 ∧ ∀ b, Fc P v (x, b) (y, b ^^ true)) := by
      intro x y z k hz hzx hzy
      obtain ⟨b', F⟩ := k true
      rcases F.par h h3 hz hzx hzy with ⟨-, hp⟩ | ⟨-, hp⟩
      · left; refine ⟨hp, fun b => ?_⟩
        obtain ⟨b', F⟩ := k b
        rcases F.par h h3 hz hzx hzy with ⟨e, -⟩ | ⟨-, hn⟩
        · rw [Bool.xor_false, e]; rw [e] at F; exact F
        · linarith
      · right; refine ⟨hp, fun b => ?_⟩
        obtain ⟨b', F⟩ := k b
        rcases F.par h h3 hz hzx hzy with ⟨-, hn⟩ | ⟨e, -⟩
        · linarith
        · have : (b ^^ true) = b' := by rw [e]; cases b' <;> rfl
          rw [this]; exact F
    rcases gen k1 hz hxz.symm hyz.symm with ⟨p1, f1⟩ | ⟨p1, f1⟩ <;> rcases gen k2 hx hxy hxz with ⟨p2, f2⟩ | ⟨p2, f2⟩ <;>
      rcases gen k3 hy hyz hxy.symm with ⟨p3, f3⟩ | ⟨p3, f3⟩
    · exact absurd hprod (not_lt.mpr (mul_pos (mul_pos p1 p2) p3).le)
    · exact ⟨_, _, _, rfl, f1, f2, f3⟩
    · exact ⟨_, _, _, rfl, f1, f2, f3⟩
    · exact absurd hprod (not_lt.mpr (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg p1 p2) p3).le)
    · exact ⟨_, _, _, rfl, f1, f2, f3⟩
    · exact absurd hprod (not_lt.mpr (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos p1 p2) p3).le)
    · exact absurd hprod (not_lt.mpr (mul_pos (mul_pos_of_neg_of_neg p1 p2) p3).le)
    · exact ⟨_, _, _, rfl, f1, f2, f3⟩
  obtain ⟨e1, e2, e3, he, f1, f2, f3⟩ := main
  refine ⟨![(x, true), (y, true ^^ e1), (z, (true ^^ e1) ^^ e2), (x, false), (y, false ^^ e1), (z, (false ^^ e1) ^^ e2)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm] at hij)
  · ext ⟨p, b⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    rw [e]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp at hi <;> simp [← hi.1]
    · rintro (rfl | rfl | rfl)
      · cases b
        · exact ⟨3, rfl⟩
        · exact ⟨0, rfl⟩
      · by_cases hb : b = (true ^^ e1)
        · exact ⟨1, by rw [hb]; rfl⟩
        · refine ⟨4, ?_⟩
          have : b = (false ^^ e1) := by revert hb; cases b <;> cases e1 <;> simp
          rw [this]; rfl
      · by_cases hb : b = ((true ^^ e1) ^^ e2)
        · exact ⟨2, by rw [hb]; rfl⟩
        · refine ⟨5, ?_⟩
          have : b = ((false ^^ e1) ^^ e2) := by revert hb; cases b <;> cases e1 <;> cases e2 <;> simp
          rw [this]; rfl
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> simp <;> first | exact hxy | exact hyz | exact hxz.symm
  · intro i
    have t1 : ((true ^^ e1 ^^ e2) ^^ e3) = false := by revert he; cases e1 <;> cases e2 <;> cases e3 <;> simp
    have t2 : ((false ^^ e1 ^^ e2) ^^ e3) = true := by revert he; cases e1 <;> cases e2 <;> cases e3 <;> simp
    fin_cases i
    · exact f1 true
    · exact f2 _
    · have := f3 ((true ^^ e1) ^^ e2)
      have t1' : (((true ^^ e1) ^^ e2) ^^ e3) = false := by revert he; cases e1 <;> cases e2 <;> cases e3 <;> simp
      rw [t1'] at this; exact this
    · exact f1 false
    · exact f2 _
    · have := f3 ((false ^^ e1) ^^ e2)
      have t2' : (((false ^^ e1) ^^ e2) ^^ e3) = true := by revert he; cases e1 <;> cases e2 <;> cases e3 <;> simp
      rw [t2'] at this; exact this

end DME
