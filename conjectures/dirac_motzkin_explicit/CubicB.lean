import conjectures.dirac_motzkin_explicit.CubicA

/-! The ending for a cubic. -/

namespace DME

open Classical

variable {P : Finset V} {F : V → ℝ}

/-- a direction along the tangent -/
lemma tan_dir (hF : F ∈ M 3) {x : V} (x0 : x ≠ 0) (fx : F x = 0) (ns : ∃ v, po F x v ≠ 0) :
    ∃ d, cr x d ≠ 0 ∧ po F x d = 0 := by
  obtain ⟨m, hm⟩ := po_lin hF x
  have m0 : m ≠ 0 := by
    rintro rfl; obtain ⟨v, hv⟩ := ns; apply hv; rw [hm]; simp [lin]
  have mx : lin m x = 0 := by rw [← hm, po_self hF, fx, mul_zero]
  refine ⟨cr m x, fun h0 => ?_, by rw [hm, lin_cr_self]⟩
  have key : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) • m = cr x (cr m x) + (lin m x) • x := by
    funext i
    fin_cases i <;> simp [cr, lin] <;> ring
  rw [h0, mx, zero_smul, add_zero] at key
  exact smul_ne_zero (norm_pos x0).ne' m0 key
where
  lin_cr_self {m x : V} : lin m (cr m x) = 0 := by simp [cr, lin]; ring

/-- an inflection point -/
def Flex (F : V → ℝ) (x : V) : Prop := ∃ d, cr x d ≠ 0 ∧ po F x d = 0 ∧ po F d x = 0

lemma third_pt (hF : F ∈ M 3) {x : V} (x0 : x ≠ 0) (fx : F x = 0) (ns : ∃ v, po F x v ≠ 0) (nf : ¬ Flex F x) :
    ∃ r, cr x r ≠ 0 ∧ F r = 0 ∧ po F x r = 0 := by
  obtain ⟨d, d1, d2⟩ := tan_dir hF x0 fx ns
  have d3 : po F d x ≠ 0 := fun h0 => nf ⟨d, d1, d2, h0⟩
  refine ⟨F d • x + (- po F d x) • d, ?_, ?_, ?_⟩
  · intro h0
    have := cr_comb x d 1 0 (F d) (- po F d x)
    rw [one_smul, zero_smul, add_zero, h0] at this
    have h1 := smul_eq_zero.mp this.symm
    rcases h1 with h1 | h1
    · apply d3; linarith
    · exact d1 h1
  · rw [po_expand hF, fx, d2]; ring
  · rw [po_comb hF, po_self hF, fx, d2]; ring

/-- **The ending for a cubic.** -/
theorem cubic_end (h : Cfg P) (hF : F ∈ M 3) (hn : NoLine F) (hP : 5000 ≤ P.card)
    (hT : 2 * (Two P).card < P.card) (hE : (CE P F).card ≤ 275) : False := by
  set A := CA P F with hA
  set E := CE P F with hEE
  have AP : ∀ s ∈ A, s ∈ P := fun s hs => (mCA.mp hs).1
  have A0 : ∀ s ∈ A, F s = 0 := fun s hs => (mCA.mp hs).2
  have cA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → cr a b ≠ 0 := fun a ha b hb => h.cr_ne (AP a ha) (AP b hb)
  have part : A.card + E.card = P.card := Finset.card_filter_add_card_filter_not (s := P) (fun p => F p = 0)
  set β := (Bad P 15).card
  have hβ : 16 * β ≤ 2 * (Two P).card := bad_card 15
  -- singular points
  set S1 := A.filter (fun x => ∀ v, po F x v = 0)
  have c1 : S1.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    by_contra hne
    refine hn.not_line (cA a ha1 b hb1 hne) (fun v hv => ?_)
    obtain ⟨s, t, rfl⟩ := col_span (cA a ha1 b hb1 hne) hv
    rw [po_expand hF, A0 a ha1, A0 b hb1, ha2, hb2]; ring
  -- inflection points
  set S2 := A.filter (fun x => (∃ v, po F x v ≠ 0) ∧ Flex F x)
  have c2 : S2.card ≤ 3 := by
    by_contra hc
    push Not at hc
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < S2.card)
    obtain ⟨p1, p2, p3⟩ := Finset.mem_filter.mp hp
    obtain ⟨q1, q2, q3⟩ := Finset.mem_filter.mp hq
    have := line_cub_le hF hn (cA p p1 q q1 hpq) (h.indep (fun t ht => AP t (Finset.mem_filter.mp ht).1))
      (T := S2) (fun t ht => A0 t (Finset.mem_filter.mp ht).1) (fun s hs => by
        obtain ⟨s1, s2, s3⟩ := Finset.mem_filter.mp hs
        by_contra hD
        exact three_flex hF hn hD (A0 p p1) (A0 q q1) (A0 s s1) p2 q2 s2 p3 q3 s3)
    omega
  -- third points
  have tp : ∀ x ∈ A, (∃ v, po F x v ≠ 0) → ¬ Flex F x → ∃ r, cr x r ≠ 0 ∧ F r = 0 ∧ po F x r = 0 :=
    fun x hx => third_pt hF (h.ne0 (AP x hx)) (A0 x hx)
  choose! r hr1 hr2 hr3 using tp
  set N := A.filter (fun x => x ∉ Bad P 15 ∧ ((∃ v, po F x v ≠ 0) ∧ ¬ Flex F x) ∧ ∀ y ∈ A, ¬ Pj (r x) y)
  have r0 : ∀ x ∈ N, r x ≠ 0 := by
    intro x hx h0
    obtain ⟨hxA, -, ⟨a1, a2⟩, -⟩ := Finset.mem_filter.mp hx
    have := hr1 x hxA a1 a2
    rw [h0] at this; apply this; simp [cr]
  have cN : N.card * (P.card / 4) ≤ (Two P).card * 6 := by
    refine Finset.card_mul_le_card_mul (fun x u => u ∈ Or3 P F (r x)) ?_ ?_
    · intro x hxN
      obtain ⟨hx, gx, ⟨a1, a2⟩, a3⟩ := Finset.mem_filter.mp hxN
      have gx' := (bad_iff (AP x hx)).mp gx
      obtain ⟨s, hs, hsx, gs, b1, hb1, gb, hbx, hbs, hD⟩ : ∃ s ∈ A, s ≠ x ∧ s ∉ Bad P 15 ∧ ∃ b1 ∈ A, b1 ∉ Bad P 15 ∧
          b1 ≠ x ∧ b1 ≠ s ∧ D x s b1 = 0 := by
        by_contra hc
        push Not at hc
        have u1 : (Y1 P F x).card ≤ ord P x + E.card := Y1_le h hx
        have u2 : (Th P F x (Bad P 15)).card ≤ β := Th_le h hF hn hx _
        have key : A ⊆ {x} ∪ (Bad P 15 ∪ (Y1 P F x ∪ Th P F x (Bad P 15))) := by
          intro s hs
          simp only [Finset.mem_union, Finset.mem_singleton]
          by_contra hc'
          push Not at hc'
          obtain ⟨k1, k2, k3, k4⟩ := hc'
          have : ∃ t ∈ CA P F, t ≠ x ∧ t ≠ s ∧ D x s t = 0 := by
            by_contra hc''; exact k3 (Finset.mem_filter.mpr ⟨hs, k1, hc''⟩)
          obtain ⟨t, ht, htx, hts, e⟩ := this
          by_cases gt : t ∈ Bad P 15
          · exact k4 (Finset.mem_filter.mpr ⟨hs, t, gt, ht, htx, k1, hts.symm, e⟩)
          · exact hc s hs k1 k2 t ht gt htx hts e
        have := Finset.card_le_card key
        have v1 := Finset.card_union_le {x} (Bad P 15 ∪ (Y1 P F x ∪ Th P F x (Bad P 15)))
        have v2 := Finset.card_union_le (Bad P 15) (Y1 P F x ∪ Th P F x (Bad P 15))
        have v3 := Finset.card_union_le (Y1 P F x) (Th P F x (Bad P 15))
        rw [Finset.card_singleton] at v1
        omega
      have m3 : A.card ≤ 2 * (Or3 P F (r x)).card + 3 * 15 + 6 * E.card + 9 :=
        miss3 h hF hn (g := 15) hx (hr2 x hx a1 a2) (r0 x hxN) (hr1 x hx a1 a2) (hr3 x hx a1 a2) a3 hs hb1 hsx hbx hbs hD gx'
          ((bad_iff (AP s hs)).mp gs) ((bad_iff (AP b1 hb1)).mp gb)
      have m4 : P.card / 4 ≤ (Or3 P F (r x)).card := by omega
      refine m4.trans (Finset.card_le_card ?_)
      intro u hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hu⟩
    · intro u hu
      rcases Finset.eq_empty_or_nonempty (Finset.bipartiteBelow (fun x u => u ∈ Or3 P F (r x)) N u) with h0 | ⟨p1, hp1⟩
      · rw [h0]; simp
      · obtain ⟨hp1N, hp1u⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp1A, -, ⟨a1, a2⟩, a3⟩ := Finset.mem_filter.mp hp1N
        refine (Finset.card_le_card ?_).trans (tan6 h hF hn (r0 p1 hp1N))
        intro p2 hp2
        obtain ⟨hp2N, hp2u⟩ := Finset.mem_filter.mp hp2
        obtain ⟨hp2A, -, ⟨a1', a2'⟩, a3'⟩ := Finset.mem_filter.mp hp2N
        refine Finset.mem_filter.mpr ⟨hp2A, ?_⟩
        obtain ⟨hu1, s, hs, w, hw, hsw, hsu, hwu, hD⟩ := Finset.mem_filter.mp hp1u
        obtain ⟨-, s', hs', w', hw', hsw', hsu', hwu', hD'⟩ := Finset.mem_filter.mp hp2u
        have e := Ls_eq h (Finset.mem_filter.mp hu1).1 hsu' hwu' hsw'
        rw [← e] at hsu hwu
        have csw := cA s hs w hw hsw
        have hD2 : D s w (r p2) = 0 := D_of_lin (cA s' hs' w' hw' hsw') (mem_ln.mp hsu).2 (mem_ln.mp hwu).2 hD'
        have cc : ∀ x ∈ N, ∀ a ∈ A, cr a (r x) ≠ 0 := by
          intro x hx a ha h0
          obtain ⟨c, hc⟩ := prop_of_cr (h.ne0 (AP a ha)) h0
          refine (Finset.mem_filter.mp hx).2.2.2 a ha (Pj.symm ⟨c, ?_, hc⟩)
          rintro rfl; exact r0 x hx (by rw [hc, zero_smul])
        by_cases c0 : cr (r p2) (r p1) = 0
        · obtain ⟨c, hc⟩ := prop_of_cr (r0 p2 hp2N) c0
          rw [hc, po_smul hF, hr3 p2 hp2A a1' a2', mul_zero]
        · exact absurd (cub_line hF csw (cc p2 hp2N s hs) (cc p2 hp2N w hw) (cc p1 hp1N s hs) (cc p1 hp1N w hw) c0 hD2 hD
            (A0 s hs) (A0 w hw) (hr2 p2 hp2A a1' a2') (hr2 p1 hp1A a1 a2)) (fun H => hn.not_line csw H)
  have cN' : N.card ≤ 13 := by
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul_right (P.card / 4) hc
    omega
  -- tangents through the other points
  set NE := A.filter (fun p => ∃ z ∈ E, po F p z = 0)
  have cNE : NE.card ≤ 6 * E.card := by
    have : NE ⊆ E.biUnion (fun x => A.filter (fun p => po F p x = 0)) := by
      intro s hs
      obtain ⟨h1, x, hx, h2⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
    refine (Finset.card_le_card this).trans ?_
    rw [mul_comm]
    exact Finset.card_biUnion_le_card_mul _ _ _ (fun x hx => tan6 h hF hn (h.ne0 (mCE.mp hx).1))
  -- ordinary tangents
  have twoz : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → po F x y = 0 → po F y x ≠ 0 := by
    intro x hx y hy hxy e1 e2
    refine hn.not_line (cA x hx y hy hxy) (fun v hv => ?_)
    obtain ⟨s, t, rfl⟩ := col_span (cA x hx y hy hxy) hv
    rw [po_expand hF, A0 x hx, A0 y hy, e1, e2]; ring
  have f1 : (A.filter (fun x => (∃ y ∈ A, y ≠ x ∧ po F x y = 0) ∧ ¬ ∃ z ∈ E, po F x z = 0)).card ≤ (Two P).card := by
    refine inj_le (t := Two P) (fun x u => x ∈ u ∧ ∃ y ∈ u, y ∈ A ∧ y ≠ x ∧ po F x y = 0) ?_ ?_
    · intro x hx
      obtain ⟨hxA, ⟨y, hy, hyx, e⟩, hxE⟩ := Finset.mem_filter.mp hx
      have xP := AP x hxA
      have yP := AP y hy
      have c := cA x hxA y hy hyx.symm
      have p0 := twoz x hxA y hy hyx.symm e
      refine ⟨ln P x y, Finset.mem_filter.mpr ⟨ln_Ls xP yP hyx.symm, ?_⟩, ln_self_left xP, y, ln_self_right yP, hy, hyx, e⟩
      have : ln P x y = {x, y} := by
        ext z
        rw [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          obtain ⟨zP, hz⟩ := mem_ln.mp hz
          obtain ⟨a, b, e'⟩ := col_span c hz
          by_cases z1 : F z = 0
          · rw [e', po_expand hF, A0 x hxA, A0 y hy, e] at z1
            have h1 : a * b ^ 2 * po F y x = 0 := by linarith
            rcases mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right p0) with h2 | h2
            · right; exact h.sm yP zP (by rw [e', h2, zero_smul, zero_add])
            · left; exact h.sm xP zP (by rw [e', pow_eq_zero_iff two_ne_zero |>.mp h2, zero_smul, add_zero])
          · exfalso
            refine hxE ⟨z, mCE.mpr ⟨zP, z1⟩, ?_⟩
            rw [e', po_comb hF, po_self hF, A0 x hxA, e]; ring
        · rintro (rfl | rfl)
          · exact ln_self_left xP
          · exact ln_self_right yP
      rw [this, Finset.card_pair hyx.symm]
    · rintro x hx x' hx' u hu ⟨i1, y, i2, hy, i3, i4⟩ ⟨i1', y', i2', hy', i3', i4'⟩
      by_contra hne
      have hxA := (Finset.mem_filter.mp hx).1
      have hxA' := (Finset.mem_filter.mp hx').1
      have e1 : y = x' := by
        by_contra hc; exact two_no hu i1 i1' i2 hne i3.symm (Ne.symm hc)
      have e2 : y' = x := by
        by_contra hc; exact two_no hu i1 i1' i2' hne (Ne.symm hc) i3'.symm
      rw [e1] at i4
      rw [e2] at i4'
      exact twoz x hxA x' hxA' hne i4 i4'
  have key : A ⊆ Bad P 15 ∪ (S1 ∪ (S2 ∪ (N ∪ (NE ∪
      A.filter (fun x => (∃ y ∈ A, y ≠ x ∧ po F x y = 0) ∧ ¬ ∃ z ∈ E, po F x z = 0))))) := by
    intro x hx
    simp only [Finset.mem_union]
    by_contra hc
    push Not at hc
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hc
    have ns : ∃ v, po F x v ≠ 0 := by
      by_contra hc; push Not at hc; exact k2 (Finset.mem_filter.mpr ⟨hx, hc⟩)
    have nf : ¬ Flex F x := fun hc => k3 (Finset.mem_filter.mpr ⟨hx, ns, hc⟩)
    have : ∃ y ∈ A, Pj (r x) y := by
      by_contra hc; push Not at hc
      exact k4 (Finset.mem_filter.mpr ⟨hx, k1, ⟨ns, nf⟩, hc⟩)
    obtain ⟨y, hy, c, c0, e⟩ := this
    refine k6 (Finset.mem_filter.mpr ⟨hx, ⟨y, hy, ?_, ?_⟩, fun z hz e => k5 (Finset.mem_filter.mpr ⟨hx, z, hz, e⟩)⟩)
    · rintro rfl
      apply hr1 y hx ns nf
      have : cr y y = c • cr y (r y) := by nth_rewrite 2 [e]; rw [cr_smul_right]
      rw [cr_self] at this
      exact (smul_eq_zero.mp this.symm).resolve_left c0
    · rw [e, po_smul hF, hr3 x hx ns nf, mul_zero]
  have := Finset.card_le_card key
  set A1 := A.filter (fun x => (∃ y ∈ A, y ≠ x ∧ po F x y = 0) ∧ ¬ ∃ z ∈ E, po F x z = 0)
  have u1 := Finset.card_union_le (Bad P 15) (S1 ∪ (S2 ∪ (N ∪ (NE ∪ A1))))
  have u2 := Finset.card_union_le S1 (S2 ∪ (N ∪ (NE ∪ A1)))
  have u3 := Finset.card_union_le S2 (N ∪ (NE ∪ A1))
  have u4 := Finset.card_union_le N (NE ∪ A1)
  have u5 := Finset.card_union_le NE A1
  omega

/-- **At least half of the points.** -/
theorem half (h : Cfg P) (hP : 5000 ≤ P.card) : P.card ≤ 2 * (Two P).card := by
  by_contra hc
  push Not at hc
  rcases one_curve h hP hc with ⟨F, hF, hn, hE⟩ | ⟨l, Q, l0, hQ, hn, hE⟩
  · exact cubic_end h hF hn hP hc hE
  · exact conic_end h hQ hn l0 hP hc hE

end DME
