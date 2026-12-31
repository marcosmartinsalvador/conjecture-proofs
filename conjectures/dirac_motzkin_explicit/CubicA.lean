import conjectures.dirac_motzkin_explicit.Polar

/-! Points on a cubic: a missing third point is on many ordinary lines. -/

namespace DME

open Classical

/-- the nine point lemma, with the factors -/
lemma nine_fac {G : V → ℝ} (hG : G ∈ M 3) {l : V} (hl : l ≠ 0) (h1 : ∀ v, lin l v = 0 → G v = 0)
    {x y z : V} (hxy : cr x y ≠ 0) (hxz : cr x z ≠ 0) (hyz : cr y z ≠ 0) (hc : D x y z = 0)
    (gx : G x = 0) (gy : G y = 0) (gz : G z = 0) (lx : lin l x ≠ 0) (ly : lin l y ≠ 0)
    (lz : lin l z ≠ 0) {s t : V} (gs : G s = 0) (gt : G t = 0)
    (ls : lin l s ≠ 0) (lt : lin l t ≠ 0) (cs : D x y s ≠ 0) (ct : D x y t ≠ 0) :
    ∃ n : V, (∀ v, G v = lin l v * (D x y v * lin n v)) ∧ lin n s = 0 ∧ lin n t = 0 := by
  obtain ⟨Q, hQ, hQ'⟩ := lin_dvd hl hG h1
  have zer : ∀ w, G w = 0 → lin l w ≠ 0 → Q w = 0 := by
    intro w h h'; rw [hQ' w] at h; exact (mul_eq_zero.mp h).resolve_left h'
  obtain ⟨N, hN, hN'⟩ := lin_dvd hxy hQ (fun w hw => quad_line hQ hxy hxz hyz hc (zer x gx lx)
    (zer y gy ly) (zer z gz lz) w hw)
  obtain ⟨n, rfl⟩ := lin_of_mem hN
  have zer' : ∀ w, Q w = 0 → D x y w ≠ 0 → lin n w = 0 := by
    intro w h h'; rw [hN' w] at h; exact (mul_eq_zero.mp h).resolve_left h'
  exact ⟨n, fun v => by rw [hQ' v, hN' v]; rfl, zer' s (zer s gs ls) cs, zer' t (zer t gt lt) ct⟩

/-- **Chasles with a tangent.** -/
lemma chas {F : V → ℝ} (hF : F ∈ M 3) (hn : NoLine F) {x r s s' b1 b2 b3 w : V} (fx : F x = 0) (fr : F r = 0)
    (fs : F s = 0) (fs' : F s' = 0) (f1 : F b1 = 0) (f2 : F b2 = 0) (f3 : F b3 = 0) (fw : F w = 0)
    (hxr : cr x r ≠ 0) (htan : po F x r = 0) (hs : D x r s ≠ 0) (hs' : D x r s' ≠ 0) (hb1 : D x r b1 ≠ 0)
    (hb2 : D x r b2 ≠ 0) (hb3 : D x r b3 ≠ 0) (h1 : D x s b1 = 0) (h2 : D x s' b3 = 0) (h3 : D s s' b2 = 0)
    (h4 : D b1 b3 w = 0) (css : cr s s' ≠ 0) (csb : cr s b2 ≠ 0) (csb' : cr s' b2 ≠ 0) (cbb : cr b1 b3 ≠ 0)
    (k1 : D s s' b1 ≠ 0) (k3 : D s s' b3 ≠ 0) (w1 : D x s w ≠ 0) (w2 : D x s' w ≠ 0) :
    D r b2 w = 0 ∧ (b2 = w → po F b2 r = 0) := by
  obtain ⟨k, hk⟩ := nine_first' hF (p := x) (d := r) (r := r) (a := cr x s) (b := cr x s') (c := cr r b2) hxr hxr
    (D_right _ _) ⟨po F r x, 0, fun X Y => by rw [po_expand hF, fx, htan, fr]; ring⟩ fr (D_left _ _) (D_left _ _)
    (D_left _ _) (by rw [lin_cr, D_flip]; exact neg_ne_zero.mpr hs) (by rw [lin_cr, D_flip]; exact neg_ne_zero.mpr hs')
    (by rw [lin_cr, D_rot]; exact hb2)
  simp only [lin_cr] at hk
  have k0 : k ≠ 0 := by
    rintro rfl
    exact hn.not_line hxr (fun v hv => by rw [hk v hv, zero_mul])
  set G : V → ℝ := F - k • (fun v => lin (cr x s) v * lin (cr x s') v * lin (cr r b2) v) with hG
  have GM : G ∈ M 3 := Submodule.sub_mem _ hF (Submodule.smul_mem _ _ (lin3_mem _ _ _))
  have G' : ∀ v, G v = F v - k * (D x s v * D x s' v * D r b2 v) := fun v => rfl
  obtain ⟨n, hn1, n1, n2⟩ := nine_fac GM hxr (fun v hv => by rw [G', hk v hv]; ring) css csb csb' h3
    (by rw [G', fs, D_right]; ring) (by rw [G', fs', D_right x s']; ring) (by rw [G', f2, D_right r]; ring)
    hs hs' hb2 (s := b1) (t := b3) (by rw [G', f1, h1]; ring) (by rw [G', f3, h2]; ring) hb1 hb3 k1 k3
  constructor
  · have h5 : G w = 0 := by rw [hn1, lin_line cbb n1 n2 w h4]; ring
    rw [G', fw] at h5
    have h6 : k * (D x s w * D x s' w * D r b2 w) = 0 := by linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left k0)).resolve_left (mul_ne_zero w1 w2)
  · rintro rfl
    have n3 := lin_line cbb n1 n2 b2 h4
    have key : ∀ t : ℝ, t * po F b2 r + t ^ 2 * po F r b2 = t ^ 2 * (lin (cr x r) b2 * (D s s' r * lin n r)) := by
      intro t
      have a1 := po_expand hF b2 r 1 t
      have a2 := G' ((1 : ℝ) • b2 + t • r)
      rw [hn1] at a2
      have a3 : D r b2 ((1 : ℝ) • b2 + t • r) = 0 := by rw [D_comb, D_left, D_right]; ring
      have a4 : D s s' ((1 : ℝ) • b2 + t • r) = t * D s s' r := by rw [D_comb, h3]; ring
      have a5 : lin (cr x r) ((1 : ℝ) • b2 + t • r) = lin (cr x r) b2 := by
        have := D_comb x r b2 r 1 t
        rw [D_right] at this
        rw [lin_cr, lin_cr, this]; ring
      have a6 : lin n ((1 : ℝ) • b2 + t • r) = t * lin n r := by rw [lin_add, lin_smul, lin_smul, n3]; ring
      rw [a3, a4, a5, a6, a1, f2, fr] at a2
      linear_combination -a2
    have b1' := key 1
    have b2' := key (-1)
    linarith

variable {P : Finset V} {F : V → ℝ}

noncomputable def CA (P : Finset V) (F : V → ℝ) : Finset V := P.filter (fun p => F p = 0)
noncomputable def CE (P : Finset V) (F : V → ℝ) : Finset V := P.filter (fun p => F p ≠ 0)
lemma mCA {p : V} : p ∈ CA P F ↔ p ∈ P ∧ F p = 0 := Finset.mem_filter
lemma mCE {p : V} : p ∈ CE P F ↔ p ∈ P ∧ F p ≠ 0 := Finset.mem_filter

section
variable (h : Cfg P) (hF : F ∈ M 3) (hn : NoLine F)
include h hF hn

lemma four_no {a b c d : V} (ha : a ∈ CA P F) (hb : b ∈ CA P F) (hc : c ∈ CA P F) (hd : d ∈ CA P F) (h1 : a ≠ b)
    (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) (e1 : D a b c = 0) (e2 : D a b d = 0) : False := by
  obtain ⟨aP, a0⟩ := mCA.mp ha
  obtain ⟨bP, b0⟩ := mCA.mp hb
  obtain ⟨cP, c0⟩ := mCA.mp hc
  obtain ⟨dP, d0⟩ := mCA.mp hd
  exact hn.not_line (h.cr_ne aP bP h1) (cub_line hF (h.cr_ne aP bP h1) (h.cr_ne aP cP h2) (h.cr_ne bP cP h4)
    (h.cr_ne aP dP h3) (h.cr_ne bP dP h5) (h.cr_ne cP dP h6) e1 e2 a0 b0 c0 d0)

/-- points of the cubic with a tangent through `r` -/
lemma tan6 {r : V} (r0 : r ≠ 0) : ((CA P F).filter (fun p => po F p r = 0)).card ≤ 6 := by
  by_cases hz : ∃ z ∈ CA P F, cr z r ≠ 0
  · obtain ⟨z, hz, hzr⟩ := hz
    exact quad_cub_le hF hn (po_mem hF r) (po_ne hF hn (mCA.mp hz).2 hzr)
      (h.indep (fun t ht => (mCA.mp (Finset.mem_filter.mp ht).1).1)) (fun t ht => (mCA.mp (Finset.mem_filter.mp ht).1).2)
      (fun t ht => (Finset.mem_filter.mp ht).2)
  · push Not at hz
    refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (le_trans (Finset.card_le_one.mpr ?_) (by norm_num))
    intro a ha b hb
    have aP := (mCA.mp ha).1
    have bP := (mCA.mp hb).1
    obtain ⟨c, hc⟩ := prop_of_cr (h.ne0 aP) (hz a ha)
    obtain ⟨d, hd⟩ := prop_of_cr (h.ne0 bP) (hz b hb)
    have c0 : c ≠ 0 := by rintro rfl; exact r0 (by rw [hc, zero_smul])
    have d0 : d ≠ 0 := by rintro rfl; exact r0 (by rw [hd, zero_smul])
    exact h.pj aP bP (Pj.trans ⟨c, c0, hc⟩ (Pj.symm ⟨d, d0, hd⟩))

/-- `x` with the points that have no third point on their line -/
noncomputable def Y1 (P : Finset V) (F : V → ℝ) (x : V) : Finset V :=
  (CA P F).filter (fun q => q ≠ x ∧ ¬ ∃ t ∈ CA P F, t ≠ x ∧ t ≠ q ∧ D x q t = 0)

omit hF hn in
lemma Y1_le {x : V} (hx : x ∈ CA P F) : (Y1 P F x).card ≤ ord P x + (CE P F).card := by
  obtain ⟨xP, x1⟩ := mCA.mp hx
  refine good_miss h xP (fun t ht => (mCA.mp (Finset.mem_filter.mp ht).1).1) ?_ (fun hE => (mCE.mp hE).2 x1)
  intro q hq
  obtain ⟨hq1, hqx, hq2⟩ := Finset.mem_filter.mp hq
  refine ⟨hqx, fun hE => (mCE.mp hE).2 (mCA.mp hq1).2, fun z hz => ?_⟩
  obtain ⟨zP, hz⟩ := mem_ln.mp hz
  by_cases z1 : F z = 0
  · by_contra hc
    push Not at hc
    exact hq2 ⟨z, mCA.mpr ⟨zP, z1⟩, hc.1, hc.2.1, hz⟩
  · exact Or.inr (Or.inr (mCE.mpr ⟨zP, z1⟩))

/-- the points whose third point with `s` is in `X` -/
noncomputable def Th (P : Finset V) (F : V → ℝ) (s : V) (X : Finset V) : Finset V :=
  (CA P F).filter (fun q => ∃ b ∈ X, b ∈ CA P F ∧ b ≠ s ∧ q ≠ s ∧ q ≠ b ∧ D s q b = 0)

lemma Th_le {s : V} (hs : s ∈ CA P F) (X : Finset V) : (Th P F s X).card ≤ X.card := by
  refine inj_le (t := X) (fun q b => b ∈ CA P F ∧ b ≠ s ∧ q ≠ s ∧ q ≠ b ∧ D s q b = 0) (fun s hs => (Finset.mem_filter.mp hs).2) ?_
  rintro q hq q' hq' b _ ⟨hb, i1, i2, i3, i4⟩ ⟨-, -, i2', i3', i4'⟩
  by_contra hne
  exact four_no h hF hn hs hb (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq').1 i1.symm i2.symm i2'.symm i3.symm
    i3'.symm hne (by rw [D_flip, i4, neg_zero]) (by rw [D_flip, i4', neg_zero])

/-- ordinary lines through `r` with two points of the cubic -/
noncomputable def Or3 (P : Finset V) (F : V → ℝ) (r : V) : Finset (Finset V) :=
  (Two P).filter (fun u => ∃ s ∈ CA P F, ∃ w ∈ CA P F, s ≠ w ∧ s ∈ u ∧ w ∈ u ∧ D s w r = 0)

/-- **A missing third point of a tangent is on many ordinary lines.** -/
lemma miss3 {x r s b1 : V} {g : ℕ} (hx : x ∈ CA P F) (fr : F r = 0) (r0 : r ≠ 0) (hxr : cr x r ≠ 0) (htan : po F x r = 0)
    (hr : ∀ y ∈ CA P F, ¬ Pj r y) (hs : s ∈ CA P F) (hb1 : b1 ∈ CA P F) (hsx : s ≠ x) (hbx : b1 ≠ x) (hbs : b1 ≠ s)
    (hD : D x s b1 = 0) (gx : ord P x ≤ g) (gs : ord P s ≤ g) (gb : ord P b1 ≤ g) :
    (CA P F).card ≤ 2 * (Or3 P F r).card + 3 * g + 6 * (CE P F).card + 9 := by
  set A := CA P F with hA
  set e := (CE P F).card
  have AP : ∀ s ∈ A, s ∈ P := fun s hs => (mCA.mp hs).1
  have A0 : ∀ s ∈ A, F s = 0 := fun s hs => (mCA.mp hs).2
  have cA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → cr a b ≠ 0 := fun a ha b hb => h.cr_ne (AP a ha) (AP b hb)
  have cr' : ∀ a ∈ A, cr a r ≠ 0 := by
    intro a ha h0
    obtain ⟨c, hc⟩ := prop_of_cr (h.ne0 (AP a ha)) h0
    refine hr a ha (Pj.symm ⟨c, ?_, hc⟩)
    rintro rfl; exact r0 (by rw [hc, zero_smul])
  have p0 : po F r x ≠ 0 := by
    intro h0
    refine hn.not_line hxr (fun v hv => ?_)
    obtain ⟨a, b, rfl⟩ := col_span hxr hv
    rw [po_expand hF, A0 x hx, htan, h0, fr]; ring
  have off : ∀ z ∈ A, z ≠ x → D x r z ≠ 0 := by
    intro z hz hzx h0
    obtain ⟨a, b, e⟩ := col_span hxr h0
    have := A0 z hz
    rw [e, po_expand hF, A0 x hx, htan, fr] at this
    have h1 : a * b ^ 2 * po F r x = 0 := by linarith
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right p0) with h2 | h2
    · refine hr z hz ⟨b, ?_, by rw [e, h2, zero_smul, zero_add]⟩
      rintro rfl; exact h.ne0 (AP z hz) (by rw [e, h2, zero_smul, zero_smul, add_zero])
    · have : b = 0 := pow_eq_zero_iff two_ne_zero |>.mp h2
      exact hzx (h.sm (AP x hx) (AP z hz) (by rw [e, this, zero_smul, add_zero]))
  set X4 := A.filter (fun p => po F p r = 0)
  set X5 := A.filter (fun b => ∃ z ∈ CE P F, D r z b = 0)
  set X6 := A.filter (fun b => ∃ u ∈ Or3 P F r, b ∈ u)
  have c1 : (Y1 P F x).card ≤ g + e := (Y1_le h hx).trans (by omega)
  have c2 : (Y1 P F s).card ≤ g + e := (Y1_le h hs).trans (by omega)
  have c3 : (Th P F x (Y1 P F b1)).card ≤ g + e := (Th_le h hF hn hx _).trans ((Y1_le h hb1).trans (by omega))
  have c4 : (Th P F s X4).card ≤ 6 := (Th_le h hF hn hs _).trans (tan6 h hF hn r0)
  have c5 : (Th P F s X5).card ≤ 3 * e := by
    refine (Th_le h hF hn hs _).trans ?_
    have : X5 ⊆ (CE P F).biUnion (fun z => A.filter (fun b => D r z b = 0)) := by
      intro b hb
      obtain ⟨h1, z, hz, h2⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
    refine (Finset.card_le_card this).trans ?_
    rw [mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ (fun z hz => ?_)
    refine line_cub_le hF hn (l := cr r z) ?_ (h.indep (fun t ht => AP t (Finset.mem_filter.mp ht).1))
      (fun t ht => A0 t (Finset.mem_filter.mp ht).1) (fun t ht => (Finset.mem_filter.mp ht).2)
    intro h0
    obtain ⟨c, hc⟩ := prop_of_cr r0 h0
    apply (mCE.mp hz).2; rw [hc, homog hF, fr, mul_zero]
  have c6 : (Th P F s X6).card ≤ 2 * (Or3 P F r).card := by
    refine (Th_le h hF hn hs _).trans ?_
    have : X6 ⊆ (Or3 P F r).biUnion id := by
      intro s hs
      obtain ⟨-, u, hu, h2⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_biUnion.mpr ⟨u, hu, h2⟩
    refine (Finset.card_le_card this).trans ?_
    rw [mul_comm]
    exact Finset.card_biUnion_le_card_mul _ _ _ (fun u hu =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.le)
  have key : A ⊆ {x, s, b1} ∪ (Y1 P F x ∪ (Y1 P F s ∪ (Th P F x (Y1 P F b1) ∪ (Th P F s X4 ∪ (Th P F s X5 ∪ Th P F s X6))))) := by
    intro s' hs'
    simp only [Finset.mem_union]
    by_contra hc
    push Not at hc
    obtain ⟨k0, k1, k2, k3, k4, k5, k6⟩ := hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at k0
    obtain ⟨n1, n2, n3⟩ := k0
    have t1 : ∃ t ∈ CA P F, t ≠ x ∧ t ≠ s' ∧ D x s' t = 0 := by
      by_contra hc; exact k1 (Finset.mem_filter.mpr ⟨hs', n1, hc⟩)
    have t2 : ∃ t ∈ CA P F, t ≠ s ∧ t ≠ s' ∧ D s s' t = 0 := by
      by_contra hc; exact k2 (Finset.mem_filter.mpr ⟨hs', n2, hc⟩)
    obtain ⟨b3, hb3, i1, i2, e3⟩ := t1
    obtain ⟨b2, hb2, j1, j2, e2⟩ := t2
    have four := @four_no P F h hF hn
    have cxs := cA x hx s hs hsx.symm
    have cxs' := cA x hx s' hs' (Ne.symm n1)
    have noline : D x s s' ≠ 0 := fun h0 => four hx hs hb1 hs' hsx.symm hbx.symm (Ne.symm n1) hbs.symm (Ne.symm n2) (Ne.symm n3) hD h0
    have b31 : b3 ≠ b1 := by
      rintro rfl
      exact noline (D_of_lin (cA x hx b3 hb1 i1.symm) (D_left _ _) (by change D x b3 s = 0; rw [D_flip, hD, neg_zero]) (by change D x b3 s' = 0; rw [D_flip, e3, neg_zero]))
    have b3s : b3 ≠ s := by
      rintro rfl; apply noline; rw [D_flip, e3, neg_zero]
    have hb3Y : b3 ∉ Y1 P F b1 := fun hc => k3 (Finset.mem_filter.mpr ⟨hs', b3, hc, hb3, i1, n1, i2.symm, e3⟩)
    have t3 : ∃ t ∈ CA P F, t ≠ b1 ∧ t ≠ b3 ∧ D b1 b3 t = 0 := by
      by_contra hc; exact hb3Y (Finset.mem_filter.mpr ⟨hb3, b31, hc⟩)
    obtain ⟨w, hw, m1, m2, e4⟩ := t3
    have css := cA s hs s' hs' (Ne.symm n2)
    have b2x : b2 ≠ x := by
      rintro rfl; apply noline; rw [← D_rot]; exact e2
    have q1 : D s s' b1 ≠ 0 := by
      intro h0
      have c := cA s hs b1 hb1 hbs.symm
      exact noline (D_of_lin c (by change D s b1 x = 0; rw [D_rot]; exact hD) (D_left _ _) (by change D s b1 s' = 0; rw [D_flip, h0, neg_zero]))
    have q3 : D s s' b3 ≠ 0 := by
      intro h0
      have c := cA s' hs' b3 hb3 i2.symm
      exact noline (D_of_lin c (by change D s' b3 x = 0; rw [D_rot]; exact e3) (by change D s' b3 s = 0; rw [D_rot]; exact h0) (D_left _ _))
    have w1 : D x s w ≠ 0 := by
      intro h0
      have c := cA b1 hb1 w hw m1.symm
      have : D x s b3 = 0 := D_of_lin c (D_of_lin cxs hD h0 (D_left _ _)) (D_of_lin cxs hD h0 (D_right _ _))
        (by change D b1 w b3 = 0; rw [D_flip, e4, neg_zero])
      exact four hx hs hb1 hb3 hsx.symm hbx.symm i1.symm hbs.symm b3s.symm b31.symm hD this
    have w2 : D x s' w ≠ 0 := by
      intro h0
      have c := cA b3 hb3 w hw m2.symm
      have : D x s' b1 = 0 := D_of_lin c (D_of_lin cxs' e3 h0 (D_left _ _)) (D_of_lin cxs' e3 h0 (D_right _ _))
        (by change D b3 w b1 = 0; rw [D_rot]; exact e4)
      exact four hx hs' hb3 hb1 (Ne.symm n1) i1.symm hbx.symm i2.symm n3 b31 e3 this
    obtain ⟨r1, r2⟩ := chas hF hn (A0 x hx) fr (A0 s hs) (A0 s' hs') (A0 b1 hb1) (A0 b2 hb2) (A0 b3 hb3) (A0 w hw) hxr htan
      (off s hs hsx) (off s' hs' n1) (off b1 hb1 hbx) (off b2 hb2 b2x) (off b3 hb3 i1) hD e3 e2 e4 css (cA s hs b2 hb2 j1.symm)
      (cA s' hs' b2 hb2 j2.symm) (cA b1 hb1 b3 hb3 b31.symm) q1 q3 w1 w2
    have hbw : b2 ≠ w := by
      intro hbw
      exact k4 (Finset.mem_filter.mpr ⟨hs', b2, Finset.mem_filter.mpr ⟨hb2, r2 hbw⟩, hb2, j1, n2, j2.symm, e2⟩)
    have cbw := cA b2 hb2 w hw hbw
    have r1' : D b2 w r = 0 := by rw [D_rot]; exact r1
    apply k6
    refine Finset.mem_filter.mpr ⟨hs', b2, Finset.mem_filter.mpr ⟨hb2, ln P b2 w, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨ln_Ls (AP b2 hb2) (AP w hw) hbw, ?_⟩, b2, hb2, w, hw, hbw, ln_self_left (AP b2 hb2),
      ln_self_right (AP w hw), r1'⟩, ln_self_left (AP b2 hb2)⟩, hb2, j1, n2, j2.symm, e2⟩
    have : ln P b2 w = {b2, w} := by
      ext z
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        obtain ⟨zP, hz⟩ := mem_ln.mp hz
        by_cases z1 : F z = 0
        · by_contra hc
          push Not at hc
          have hzA : z ∈ A := mCA.mpr ⟨zP, z1⟩
          exact hn.not_line cbw (cub_line hF cbw (cr' b2 hb2) (cr' w hw) (cA b2 hb2 z hzA (Ne.symm hc.1))
            (cA w hw z hzA (Ne.symm hc.2)) (cr_ne_swap (cr' z hzA)) r1' hz (A0 b2 hb2) (A0 w hw) fr z1)
        · exfalso
          have : D r z b2 = 0 := D_of_lin cbw r1' hz (D_left _ _)
          exact k5 (Finset.mem_filter.mpr ⟨hs', b2, Finset.mem_filter.mpr ⟨hb2, z, mCE.mpr ⟨zP, z1⟩, this⟩, hb2, j1, n2, j2.symm, e2⟩)
      · rintro (rfl | rfl)
        · exact ln_self_left (AP z hb2)
        · exact ln_self_right (AP z hw)
    rw [this, Finset.card_pair hbw]
  have := Finset.card_le_card key
  have u0 := Finset.card_union_le {x, s, b1} (Y1 P F x ∪ (Y1 P F s ∪ (Th P F x (Y1 P F b1) ∪ (Th P F s X4 ∪ (Th P F s X5 ∪ Th P F s X6)))))
  have u1 := Finset.card_union_le (Y1 P F x) (Y1 P F s ∪ (Th P F x (Y1 P F b1) ∪ (Th P F s X4 ∪ (Th P F s X5 ∪ Th P F s X6))))
  have u2 := Finset.card_union_le (Y1 P F s) (Th P F x (Y1 P F b1) ∪ (Th P F s X4 ∪ (Th P F s X5 ∪ Th P F s X6)))
  have u3 := Finset.card_union_le (Th P F x (Y1 P F b1)) (Th P F s X4 ∪ (Th P F s X5 ∪ Th P F s X6))
  have u4 := Finset.card_union_le (Th P F s X4) (Th P F s X5 ∪ Th P F s X6)
  have u5 := Finset.card_union_le (Th P F s X5) (Th P F s X6)
  have u6 : ({x, s, b1} : Finset V).card ≤ 3 := Finset.card_le_three
  omega

end

end DME
