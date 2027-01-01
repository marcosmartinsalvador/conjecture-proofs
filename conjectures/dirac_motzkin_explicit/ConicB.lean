import conjectures.dirac_motzkin_explicit.ConicA

/-! The ending for a conic and a line. -/

namespace DME

open Classical

variable {P : Finset V} {Q : V → ℝ} {l : V}

/-- three different points are not on a line with two points -/
lemma two_no {u : Finset V} (hu : u ∈ Two P) {a b c : V} (ha : a ∈ u) (hb : b ∈ u) (hc : c ∈ u) (h1 : a ≠ b)
    (h2 : a ≠ c) (h3 : b ≠ c) : False := by
  have h4 := (Finset.mem_filter.mp hu).2
  have : ({a, b, c} : Finset V) ⊆ u := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card this
  rw [h4, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3] at this
  omega

lemma ab_ne {a b : V} (ha : a ∈ KA P Q l) (hb : b ∈ KB P Q l) : a ≠ b := by
  rintro rfl; exact (mKA.mp ha).2.2 (mKB.mp hb).2.1

lemma eb_ne {a b : V} (ha : a ∈ KE P Q l) (hb : b ∈ KB P Q l) : a ≠ b := by
  rintro rfl; exact (mKE.mp ha).2.2 (mKB.mp hb).2.1

lemma ae_ne {a b : V} (ha : a ∈ KA P Q l) (hb : b ∈ KE P Q l) : a ≠ b := by
  rintro rfl; exact (mKE.mp hb).2.1 (mKA.mp ha).2.1

/-- the point of the line on the tangent -/
lemma tan_pt (h : Cfg P) (hQ : Q ∈ M 2) (hn : NoLine Q) (l0 : l ≠ 0) {p q : V} (hp : p ∈ KA P Q l)
    (hq : q ∈ KA P Q l) (hpq : p ≠ q) : ∃ r, lin l r = 0 ∧ Q r ≠ 0 ∧ pb Q p r = 0 := by
  obtain ⟨pP, p1, p2⟩ := mKA.mp hp
  obtain ⟨qP, q1, q2⟩ := mKA.mp hq
  obtain ⟨m, hm⟩ := pb_lin hQ p
  have r1 : lin l (cr l m) = 0 := by simp only [lin, cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have r2 : lin m (cr l m) = 0 := by simp only [lin, cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have r3 : pb Q p (cr l m) = 0 := by rw [pb_symm, hm, r2]
  have r0 : cr l m ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := prop_of_cr l0 h0
    have e1 := hm p
    rw [pb_self hQ, p1, hc, lin_smul_left] at e1
    have c0 : c = 0 := (mul_eq_zero.mp (by linarith : c * lin l p = 0)).resolve_right p2
    refine hn.not_line (h.cr_ne pP qP hpq) (fun v hv => ?_)
    obtain ⟨a, b, rfl⟩ := col_span (h.cr_ne pP qP hpq) hv
    have e2 := hm q
    rw [hc, c0, zero_smul] at e2
    rw [Q_comb hQ, p1, q1, pb_symm, e2]; simp [lin]
  refine ⟨cr l m, r1, fun h0 => ?_, r3⟩
  have hpr : cr p (cr l m) ≠ 0 := by
    intro h1
    obtain ⟨c, hc⟩ := prop_of_cr (h.ne0 pP) h1
    rw [hc, lin_smul] at r1
    have : c = 0 := (mul_eq_zero.mp r1).resolve_right p2
    apply r0; rw [hc, this, zero_smul]
  refine hn.not_line hpr (fun v hv => ?_)
  obtain ⟨a, b, rfl⟩ := col_span hpr hv
  rw [Q_comb hQ, p1, r3, h0]; ring

lemma bad_iff {x : V} {g : ℕ} (hx : x ∈ P) : x ∉ Bad P g ↔ ord P x ≤ g := by
  unfold Bad; rw [Finset.mem_filter, not_and, not_lt]; exact ⟨fun h => h hx, fun h _ => h⟩

/-- `x` is the only point of `E` on `u` -/
def Only (E : Finset V) (x : V) (u : Finset V) : Prop := x ∈ u ∧ ∀ x' ∈ E, x' ∈ u → x' = x

/-- **The ending for a conic and a line.** -/
theorem conic_end (h : Cfg P) (hQ : Q ∈ M 2) (hn : NoLine Q) (l0 : l ≠ 0) (hP : 5000 ≤ P.card)
    (hT : 2 * (Two P).card < P.card) (hE : (KE P Q l).card ≤ 236) : False := by
  set A := KA P Q l with hA
  set B := KB P Q l with hB
  set E := KE P Q l with hEE
  set L := P.filter (fun p => lin l p = 0) with hL
  have AP : ∀ s ∈ A, s ∈ P := fun s hs => (mKA.mp hs).1
  have BP : ∀ s ∈ B, s ∈ P := fun s hs => (mKB.mp hs).1
  have EP : ∀ s ∈ E, s ∈ P := fun s hs => (mKE.mp hs).1
  -- the partition
  have part : P.card ≤ A.card + (L.card + E.card) := by
    refine (Finset.card_le_card (t := A ∪ (L ∪ E)) ?_).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    intro p hp
    simp only [Finset.mem_union]
    by_cases h1 : lin l p = 0
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hp, h1⟩))
    · by_cases h2 : Q p = 0
      · exact Or.inl (mKA.mpr ⟨hp, h2, h1⟩)
      · exact Or.inr (Or.inr (mKE.mpr ⟨hp, h2, h1⟩))
  have BL : B ⊆ L := fun y hy => Finset.mem_filter.mpr ⟨BP y hy, (mKB.mp hy).2.1⟩
  -- the line
  set RR := (Rich P).filter (fun u => ∃ x ∈ E, x ∈ u) with hRR
  have nm := nums h (by omega) hT
  have LR : 4 ≤ L.card → L ∈ Rich P := by
    intro h4
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
    obtain ⟨xP, x1⟩ := Finset.mem_filter.mp hx
    obtain ⟨yP, y1⟩ := Finset.mem_filter.mp hy
    have : ln P x y = L := by
      ext z
      rw [mem_ln, hL, Finset.mem_filter]
      exact and_congr_right (fun _ => ⟨fun hz => lin_line (h.cr_ne xP yP hxy) x1 y1 z hz, fun hz => D_of_lin l0 x1 y1 hz⟩)
    exact Finset.mem_filter.mpr ⟨by rw [← this]; exact ln_Ls xP yP hxy, h4⟩
  have LT : 4 ≤ L.card → L.card + RR.card ≤ (Two P).card := by
    intro h4
    have hLR := LR h4
    have g1 := nm.g
    have g2 : ∑ u ∈ Rich P, u.card = Ex P + 4 * (Rich P).card := by
      unfold Ex
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have := (Finset.mem_filter.mp hu).2; omega
    have g3 : L.card - 4 ≤ Ex P := Finset.single_le_sum (f := fun u : Finset V => u.card - 4) (fun _ _ => Nat.zero_le _) hLR
    have g4 : (insert L RR).card ≤ (Rich P).card := by
      apply Finset.card_le_card
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hLR
      · exact (Finset.mem_filter.mp hu).1
    have g5 : L ∉ RR := by
      intro hc
      obtain ⟨-, x, hx, hxL⟩ := Finset.mem_filter.mp hc
      exact (mKE.mp hx).2.2 (Finset.mem_filter.mp hxL).2
    rw [Finset.card_insert_of_notMem g5] at g4
    omega
  have L2 : 2 * L.card < P.card := by
    by_cases h4 : 4 ≤ L.card
    · have := LT h4; omega
    · omega
  -- good points
  set β := (Bad P 15).card
  have hβ : 16 * β ≤ 2 * (Two P).card := bad_card 15
  have ha : P.card ≤ 2 * A.card + 472 := by omega
  obtain ⟨p0, hp0, gp0⟩ : ∃ p ∈ A, p ∉ Bad P 15 := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (s := A) (t := Bad P 15) hc
    omega
  have hb : A.card ≤ B.card + 252 := by
    have c1 : (X1 P Q l p0).card ≤ ord P p0 + E.card := X1_le h hQ hn hp0
    have c2 := (bad_iff (AP p0 hp0)).mp gp0
    have c3 : (A.filter (fun q => q ≠ p0 ∧ ∃ y ∈ B, Pj (rf Q y p0) q)).card ≤ B.card := by
      refine inj_le (t := B) (fun q y => Pj (rf Q y p0) q) (fun s hs => (Finset.mem_filter.mp hs).2.2) ?_
      intro a ha a' ha' y _ e e'
      exact h.pj (AP a (Finset.mem_filter.mp ha).1) (AP a' (Finset.mem_filter.mp ha').1) (e.symm.trans e')
    have key : A ⊆ {p0} ∪ (X1 P Q l p0 ∪ A.filter (fun q => q ≠ p0 ∧ ∃ y ∈ B, Pj (rf Q y p0) q)) := by
      intro q hq
      simp only [Finset.mem_union, Finset.mem_singleton]
      by_cases k1 : q = p0
      · exact Or.inl k1
      · by_cases k2 : ∃ y ∈ B, Pj (rf Q y p0) q
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hq, k1, k2⟩))
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hq, k1, k2⟩))
    have := Finset.card_le_card key
    have u1 := Finset.card_union_le {p0} (X1 P Q l p0 ∪ A.filter (fun q => q ≠ p0 ∧ ∃ y ∈ B, Pj (rf Q y p0) q))
    have u2 := Finset.card_union_le (X1 P Q l p0) (A.filter (fun q => q ≠ p0 ∧ ∃ y ∈ B, Pj (rf Q y p0) q))
    rw [Finset.card_singleton] at u1
    omega
  have hL4 : 4 ≤ L.card := by have := Finset.card_le_card BL; omega
  have hLT := LT hL4
  -- the tangents
  have tp : ∀ p ∈ A, ∃ r, lin l r = 0 ∧ Q r ≠ 0 ∧ pb Q p r = 0 := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) p
    exact tan_pt h hQ hn l0 hp hq hqp.symm
  choose! r hr1 hr2 hr3 using tp
  set N := A.filter (fun p => p ∉ Bad P 15 ∧ ¬ ∃ y ∈ B, pb Q p y = 0) with hN
  have hO : ∀ p ∈ N, 4 ≤ (Or2 P Q l (r p)).card := by
    intro p hpN
    obtain ⟨hp, gp, hpy⟩ := Finset.mem_filter.mp hpN
    have gp' := (bad_iff (AP p hp)).mp gp
    -- a good line
    obtain ⟨y, hy, gy, v, hv, gv, e⟩ : ∃ y ∈ B, y ∉ Bad P 15 ∧ ∃ v ∈ A, v ∉ Bad P 15 ∧ Pj (rf Q y p) v := by
      by_contra hc
      push Not at hc
      have c1 : (X2 P Q l p).card ≤ ord P p + E.card := X2_le h hQ hn hp
      have c2 : (B.filter (fun y => ∃ v ∈ Bad P 15, v ∈ P ∧ v ≠ p ∧ Pj (rf Q y p) v)).card ≤ β := by
        refine inj_le (t := Bad P 15) (fun y v => v ∈ P ∧ v ≠ p ∧ Pj (rf Q y p) v) (fun s hs => (Finset.mem_filter.mp hs).2) ?_
        rintro a ha a' ha' v _ ⟨i1, i2, i3⟩ ⟨-, -, i3'⟩
        exact rf_same' h (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha').1 hp i1 i2 i3 i3'
      have key : B ⊆ Bad P 15 ∪ (X2 P Q l p ∪ B.filter (fun y => ∃ v ∈ Bad P 15, v ∈ P ∧ v ≠ p ∧ Pj (rf Q y p) v)) := by
        intro y hy
        simp only [Finset.mem_union]
        by_contra hc'
        push Not at hc'
        obtain ⟨k1, k2, k3⟩ := hc'
        have : ∃ t ∈ KA P Q l, t ≠ p ∧ Pj (rf Q y p) t := by
          by_contra hc''; exact k2 (Finset.mem_filter.mpr ⟨hy, hc''⟩)
        obtain ⟨t, ht, htp, e⟩ := this
        by_cases gt : t ∈ Bad P 15
        · exact k3 (Finset.mem_filter.mpr ⟨hy, t, gt, AP t ht, htp, e⟩)
        · exact hc y hy k1 t ht gt e
      have := Finset.card_le_card key
      have u1 := Finset.card_union_le (Bad P 15) (X2 P Q l p ∪ B.filter (fun y => ∃ v ∈ Bad P 15, v ∈ P ∧ v ≠ p ∧ Pj (rf Q y p) v))
      have u2 := Finset.card_union_le (X2 P Q l p) (B.filter (fun y => ∃ v ∈ Bad P 15, v ∈ P ∧ v ≠ p ∧ Pj (rf Q y p) v))
      omega
    have : A.card ≤ 2 * (Or2 P Q l (r p)).card + 3 * 15 + 5 * E.card + 4 := miss1 h hQ hn l0 (g := 15) hp (hr1 p hp) (hr2 p hp) ?_ (tan_rf (hr2 p hp) (hr3 p hp)) hy hv e gp'
      ((bad_iff (BP y hy)).mp gy) ((bad_iff (AP v hv)).mp gv)
    · omega
    · intro y' hy' hc
      obtain ⟨c, c0, e'⟩ := hc
      apply hpy
      refine ⟨y', hy', ?_⟩
      have := hr3 p hp
      rw [e', pb_symm, pb_smul hQ, pb_symm] at this
      exact (mul_eq_zero.mp this).resolve_left c0
  -- three families of ordinary lines
  set F1 := (Two P).filter (fun u => ∃ p ∈ A, p ∉ Bad P 15 ∧ p ∈ u ∧ ∃ y ∈ B, y ∈ u) with hF1
  set F2 := (Two P).filter (fun u => (∃ p ∈ A, p ∈ Bad P 15 ∧ p ∈ u) ∨ ∃ s ∈ A, ∃ w ∈ A, s ≠ w ∧ s ∈ u ∧ w ∈ u) with hF2
  set F3 := (Two P).filter (fun u => ∃ x ∈ E, x ∈ u ∧ ∃ y ∈ B, y ∈ u) with hF3
  have d12 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨hu, p, hp, gp, hpu, y, hy, hyu⟩ := Finset.mem_filter.mp h1
    obtain ⟨-, ⟨p', hp', gp', hpu'⟩ | ⟨s, hs, w, hw, hsw, hsu, hwu⟩⟩ := Finset.mem_filter.mp h2
    · exact two_no hu hpu hpu' hyu (by rintro rfl; exact gp gp') (ab_ne hp hy) (ab_ne hp' hy)
    · exact two_no hu hsu hwu hyu hsw (ab_ne hs hy) (ab_ne hw hy)
  have d3 : Disjoint (F1 ∪ F2) F3 := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    obtain ⟨hu, x, hx, hxu, y, hy, hyu⟩ := Finset.mem_filter.mp h2
    obtain ⟨p, hp, hpu⟩ : ∃ p ∈ A, p ∈ u := by
      rcases Finset.mem_union.mp h1 with h1 | h1
      · obtain ⟨-, p, hp, -, hpu, -⟩ := Finset.mem_filter.mp h1; exact ⟨p, hp, hpu⟩
      · obtain ⟨-, ⟨p, hp, -, hpu⟩ | ⟨p, hp, -, -, -, hpu, -⟩⟩ := Finset.mem_filter.mp h1 <;> exact ⟨p, hp, hpu⟩
    exact two_no hu hpu hxu hyu (ae_ne hp hx) (ab_ne hp hy) (eb_ne hx hy)
  have sumF : F1.card + F2.card + F3.card ≤ (Two P).card := by
    rw [← Finset.card_union_of_disjoint d12, ← Finset.card_union_of_disjoint d3]
    apply Finset.card_le_card
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · rcases Finset.mem_union.mp hu with hu | hu <;> exact (Finset.mem_filter.mp hu).1
    · exact (Finset.mem_filter.mp hu).1
  -- the second family is large
  have f2a : (A ∩ Bad P 15).card * 16 ≤ F2.card * 2 := by
    refine Finset.card_mul_le_card_mul (fun p u => p ∈ u) ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_inter.mp hp
      have : 16 ≤ ord P p := (Finset.mem_filter.mp hp2).2
      refine this.trans (Finset.card_le_card ?_)
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu1, Or.inl ⟨p, hp1, hp2, hu2⟩⟩, hu2⟩
    · intro u hu
      rw [← (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2]
      exact Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2)
  have f2b : N.card * 4 ≤ F2.card * 2 := by
    refine Finset.card_mul_le_card_mul (fun p u => u ∈ Or2 P Q l (r p)) ?_ ?_
    · intro p hp
      refine (hO p hp).trans (Finset.card_le_card ?_)
      intro u hu
      obtain ⟨hu1, s, hs, w, hw, hsw, hsu, hwu, -⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hu1, Or.inr ⟨s, hs, w, hw, hsw, hsu, hwu⟩⟩, hu⟩
    · intro u hu
      rcases Finset.eq_empty_or_nonempty (Finset.bipartiteBelow (fun p u => u ∈ Or2 P Q l (r p)) N u) with h0 | ⟨p1, hp1⟩
      · rw [h0]; simp
      · obtain ⟨hp1N, hp1u⟩ := Finset.mem_filter.mp hp1
        have hp1A := (Finset.mem_filter.mp hp1N).1
        refine (Finset.card_le_card ?_).trans (tangents_le (l := l) h hQ hn (hr2 p1 hp1A))
        intro p2 hp2
        obtain ⟨hp2N, hp2u⟩ := Finset.mem_filter.mp hp2
        have hp2A := (Finset.mem_filter.mp hp2N).1
        refine Finset.mem_filter.mpr ⟨hp2A, ?_⟩
        obtain ⟨hu1, s, hs, w, hw, hsw, hsu, hwu, hD⟩ := Finset.mem_filter.mp hp1u
        obtain ⟨-, s', hs', w', hw', hsw', hsu', hwu', hD'⟩ := Finset.mem_filter.mp hp2u
        have e := Ls_eq h (Finset.mem_filter.mp hu1).1 hsu' hwu' hsw'
        rw [← e] at hsu hwu
        have hD2 : D s w (r p2) = 0 := D_of_lin (h.cr_ne (AP s' hs') (AP w' hw') hsw') (mem_ln.mp hsu).2 (mem_ln.mp hwu).2 hD'
        have e2 := mL (h.cr_ne (AP s hs) (AP w hw) hsw) (mKA.mp hs).2.2 (hr1 p2 hp2A) (hr1 p1 hp1A) hD2 hD
        have r0 : r p2 ≠ 0 := by
          intro h0; apply hr2 p2 hp2A; rw [h0]
          have := homog hQ 0 0; simpa using this
        obtain ⟨c, hc⟩ := prop_of_cr r0 e2
        rw [hc, pb_symm, pb_smul hQ, pb_symm, hr3 p2 hp2A, mul_zero]
  -- the first family
  set NE := A.filter (fun p => ∃ x ∈ E, pb Q p x = 0)
  have cNE : NE.card ≤ 2 * E.card := by
    have : NE ⊆ E.biUnion (fun x => A.filter (fun p => pb Q p x = 0)) := by
      intro s hs
      obtain ⟨h1, x, hx, h2⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
    refine (Finset.card_le_card this).trans ?_
    rw [mul_comm]
    exact Finset.card_biUnion_le_card_mul _ _ _ (fun x hx => tangents_le h hQ hn (mKE.mp hx).2.1)
  have f1 : (A.filter (fun p => p ∉ Bad P 15 ∧ (∃ y ∈ B, pb Q p y = 0) ∧ ¬ ∃ x ∈ E, pb Q p x = 0)).card ≤ F1.card := by
    refine inj_le (t := F1) (fun p u => p ∈ u) ?_ ?_
    · intro p hp
      obtain ⟨hpA, gp, ⟨y, hy, hpy⟩, hpE⟩ := Finset.mem_filter.mp hp
      obtain ⟨pP, p1, p2⟩ := mKA.mp hpA
      obtain ⟨yP, y1, y2⟩ := mKB.mp hy
      have hne := ab_ne hpA hy
      have c := h.cr_ne pP yP hne
      refine ⟨ln P p y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ln_Ls pP yP hne, ?_⟩, p, hpA, gp,
        ln_self_left pP, y, hy, ln_self_right yP⟩, ln_self_left pP⟩
      have : ln P p y = {p, y} := by
        ext z
        rw [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hz
          obtain ⟨zP, hz⟩ := mem_ln.mp hz
          by_cases z2 : lin l z = 0
          · right
            by_contra hzy
            exact h.cr_ne zP yP hzy (mL c p2 z2 y1 hz (D_right _ _))
          · obtain ⟨a, b, e⟩ := col_span c hz
            by_cases z1 : Q z = 0
            · left
              rw [e, Q_comb hQ, p1, hpy] at z1
              have : b = 0 := by
                have : b ^ 2 * Q y = 0 := by linarith
                exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_right y2)
              rw [this, zero_smul, add_zero] at e
              exact h.sm pP zP e
            · exfalso
              refine hpE ⟨z, mKE.mpr ⟨zP, z1, z2⟩, ?_⟩
              rw [e, pb_symm, pb_comb hQ, pb_self hQ, p1, pb_symm Q y p, hpy]; ring
        · rintro (rfl | rfl)
          · exact ln_self_left pP
          · exact ln_self_right yP
      rw [this, Finset.card_pair hne]
    · intro a ha a' ha' u hu i i'
      by_contra hne
      obtain ⟨hu1, -, -, -, -, y, hy, hyu⟩ := Finset.mem_filter.mp hu
      exact two_no hu1 i i' hyu hne (ab_ne (Finset.mem_filter.mp ha).1 hy) (ab_ne (Finset.mem_filter.mp ha').1 hy)
  have cA : A.card ≤ (A ∩ Bad P 15).card + (N.card + (2 * E.card + F1.card)) := by
    have key : A ⊆ (A ∩ Bad P 15) ∪ (N ∪ (NE ∪
        A.filter (fun p => p ∉ Bad P 15 ∧ (∃ y ∈ B, pb Q p y = 0) ∧ ¬ ∃ x ∈ E, pb Q p x = 0))) := by
      intro p hp
      simp only [Finset.mem_union]
      by_cases k1 : p ∈ Bad P 15
      · exact Or.inl (Finset.mem_inter.mpr ⟨hp, k1⟩)
      · by_cases k2 : ∃ y ∈ B, pb Q p y = 0
        · by_cases k3 : ∃ x ∈ E, pb Q p x = 0
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hp, k3⟩)))
          · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hp, k1, k2, k3⟩)))
        · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hp, k1, k2⟩))
    refine (Finset.card_le_card key).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
        (Nat.add_le_add cNE f1)) _)) _))
  -- the points off the curves
  have f3 : E.card * 3 ≤ (F3 ∪ RR).card * 1 := by
    refine Finset.card_mul_le_card_mul (Only E) ?_ ?_
    swap
    · intro u _
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨ha1, ha2, ha3⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb1, hb2, hb3⟩ := Finset.mem_filter.mp hb
      exact hb3 a ha1 ha2
    intro x hx
    obtain ⟨xP, x1, x2⟩ := mKE.mp hx
    set W := Finset.bipartiteAbove (Only E) (F3 ∪ RR) x with hW
    have cxy : ∀ y ∈ B, cr x y ≠ 0 := fun y hy => h.cr_ne xP (BP y hy) (eb_ne hx hy)
    -- two points of `B` on a line through `x`
    have uniq : ∀ y ∈ B, ∀ y' ∈ B, ∀ q, cr x q ≠ 0 → D x q y = 0 → D x q y' = 0 → y = y' := by
      intro y hy y' hy' q hq e e'
      by_contra hne
      exact h.cr_ne (BP y hy) (BP y' hy') hne (mL hq x2 (mKB.mp hy).2.1 (mKB.mp hy').2.1 e e')
    have cxp : ∀ p ∈ P, p ≠ x → cr x p ≠ 0 := fun p hp hne => h.cr_ne xP hp hne.symm
    set Z2 := B.filter (fun y => ∃ x' ∈ E, x' ≠ x ∧ D x x' y = 0)
    set Z3 := B.filter (fun y => ∃ p ∈ Bad P 15, p ∈ A ∧ D x p y = 0)
    set Z4 := B.filter (fun y => ∃ p ∈ A.filter (fun p => pb Q p x = 0), D x p y = 0)
    set Z5 := B.filter (fun y => ∃ p ∈ A, p ∉ Bad P 15 ∧ y ∉ Bad P 15 ∧ D x p y = 0 ∧ ∀ t ∈ A, ¬ Pj (rf Q y p) t)
    set Z0 := B.filter (fun y => ∃ u ∈ W, y ∈ u)
    have z2 : Z2.card ≤ E.card := inj_le (t := E) (fun y x' => x' ≠ x ∧ D x x' y = 0) (fun s hs => (Finset.mem_filter.mp hs).2)
      (fun a ha a' ha' x' hx' i i' => uniq a (Finset.mem_filter.mp ha).1 a' (Finset.mem_filter.mp ha').1 x'
        (cxp x' (EP x' hx') i.1) i.2 i'.2)
    have z3 : Z3.card ≤ β := inj_le (t := Bad P 15) (fun y p => p ∈ A ∧ D x p y = 0) (fun s hs => (Finset.mem_filter.mp hs).2)
      (fun a ha a' ha' p hp i i' => uniq a (Finset.mem_filter.mp ha).1 a' (Finset.mem_filter.mp ha').1 p
        (cxp p (AP p i.1) (ae_ne i.1 hx)) i.2 i'.2)
    have z4 : Z4.card ≤ 2 := (inj_le (fun y p => D x p y = 0) (fun s hs => (Finset.mem_filter.mp hs).2)
      (fun a ha a' ha' p hp i i' => uniq a (Finset.mem_filter.mp ha).1 a' (Finset.mem_filter.mp ha').1 p
        (cxp p (AP p (Finset.mem_filter.mp hp).1) (ae_ne (Finset.mem_filter.mp hp).1 hx)) i i')).trans
        (tangents_le h hQ hn x1)
    have z0 : Z0.card ≤ W.card := by
      refine inj_le (t := W) (fun y u => y ∈ u) (fun s hs => (Finset.mem_filter.mp hs).2) ?_
      intro a ha a' ha' u hu i i'
      by_contra hne
      have haB := (Finset.mem_filter.mp ha).1
      have haB' := (Finset.mem_filter.mp ha').1
      obtain ⟨hu1, hu2, -⟩ := Finset.mem_filter.mp hu
      have huL : u ∈ Ls P := by
        rcases Finset.mem_union.mp hu1 with hu1 | hu1
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).1
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu1).1).1
      have := Ls_eq h huL i i' hne
      rw [← this] at hu2
      exact x2 (lin_line (h.cr_ne (BP a haB) (BP a' haB') hne) (mKB.mp haB).2.1 (mKB.mp haB').2.1 x (mem_ln.mp hu2).2)
    have big : ∀ y ∈ B, y ∉ Bad P 15 → ∀ p ∈ A, p ∉ Bad P 15 → (∀ t ∈ A, ¬ Pj (rf Q y p) t) →
        B.card ≤ (Ok2 P Q l (rf Q y p)).card + 45 + 4 * E.card + 2 := by
      intro y hy gy p hp gp hk
      obtain ⟨s, hs, gs, t, ht, gt, e⟩ : ∃ s ∈ A, s ∉ Bad P 15 ∧ ∃ t ∈ A, t ∉ Bad P 15 ∧ Pj (rf Q y s) t := by
        by_contra hc
        push Not at hc
        have c1 : (X3 P Q l y).card ≤ ord P y + E.card := X3_le h hQ hn hy
        have c0 := (bad_iff (BP y hy)).mp gy
        have c2 : (A.filter (fun s => ∃ v ∈ Bad P 15, Pj (rf Q y s) v)).card ≤ β := by
          refine inj_le (t := Bad P 15) (fun s v => Pj (rf Q y s) v) (fun s hs => (Finset.mem_filter.mp hs).2) ?_
          intro a ha a' ha' v _ i i'
          exact rf_same h hQ (mKB.mp hy).2.2 (AP a (Finset.mem_filter.mp ha).1) (AP a' (Finset.mem_filter.mp ha').1) i i'
        have key : A ⊆ Bad P 15 ∪ (X3 P Q l y ∪ A.filter (fun s => ∃ v ∈ Bad P 15, Pj (rf Q y s) v)) := by
          intro s hs
          simp only [Finset.mem_union]
          by_contra hc'
          push Not at hc'
          obtain ⟨k1, k2, k3⟩ := hc'
          have : ∃ t ∈ KA P Q l, t ≠ s ∧ Pj (rf Q y s) t := by
            by_contra hc''; exact k2 (Finset.mem_filter.mpr ⟨hs, hc''⟩)
          obtain ⟨t, ht, htp, e⟩ := this
          by_cases gt : t ∈ Bad P 15
          · exact k3 (Finset.mem_filter.mpr ⟨hs, t, gt, e⟩)
          · exact hc s hs k1 t ht gt e
        have := Finset.card_le_card key
        have u1 := Finset.card_union_le (Bad P 15) (X3 P Q l y ∪ A.filter (fun s => ∃ v ∈ Bad P 15, Pj (rf Q y s) v))
        have u2 := Finset.card_union_le (X3 P Q l y) (A.filter (fun s => ∃ v ∈ Bad P 15, Pj (rf Q y s) v))
        omega
      exact miss2 h hQ hn l0 (g := 15) hp hy hk hs ht e ((bad_iff (AP p hp)).mp gp) ((bad_iff (AP s hs)).mp gs)
        ((bad_iff (AP t ht)).mp gt)
    have z5' : ∀ y y' p p', y ∈ B → y' ∈ B → p ∈ A → p' ∈ A → D x p y = 0 → D x p' y' = 0 → (∀ t ∈ A, ¬ Pj (rf Q y p) t) →
        (∀ t ∈ A, ¬ Pj (rf Q y' p') t) → y ≠ y' → Disjoint (Ok2 P Q l (rf Q y p)) (Ok2 P Q l (rf Q y' p')) := by
      intro y y' p p' hyB hyB' hp hp' hD hD' hk hk' hne
      have kk : ∀ y ∈ B, ∀ p ∈ A, D x p y = 0 → D x y (rf Q y p) = 0 ∧ Q (rf Q y p) = 0 ∧ rf Q y p ≠ 0 := by
        intro y hy p hp hD
        have e1 : D x y p = 0 := by rw [D_flip, hD, neg_zero]
        refine ⟨?_, by rw [Q_rf hQ, (mKA.mp hp).2.1, mul_zero], ?_⟩
        · have : rf Q y p = Q y • p + (-pb Q p y) • y := by unfold rf; rw [neg_smul, sub_eq_add_neg]
          rw [this, D_comb, e1, D_right]; ring
        · intro h0
          have : lin l (rf Q y p) = Q y * lin l p := by
            unfold rf; rw [lin_sub, lin_smul, lin_smul, (mKB.mp hy).2.1, mul_zero, sub_zero]
          rw [h0] at this
          exact mul_ne_zero (mKB.mp hy).2.2 (mKA.mp hp).2.2 (by rw [← this]; simp [lin])
      obtain ⟨k1, k2, k3⟩ := kk y hyB p hp hD
      obtain ⟨k1', k2', k3'⟩ := kk y' hyB' p' hp' hD'
      have ck : cr (rf Q y p) (rf Q y' p') ≠ 0 := by
        intro h0
        obtain ⟨c, hc⟩ := prop_of_cr k3 h0
        have c0 : c ≠ 0 := by rintro rfl; exact k3' (by rw [hc, zero_smul])
        have e1 : D x y (rf Q y' p') = 0 := by
          have := D_comb x y (rf Q y p) 0 c 0
          rw [hc]; simpa [k1] using this
        have hxk : cr x (rf Q y' p') ≠ 0 := by
          intro h1
          obtain ⟨d, hd⟩ := prop_of_cr (h.ne0 xP) h1
          rw [hd, homog hQ] at k2'
          have : d = 0 := pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp k2').resolve_right x1)
          exact k3' (by rw [hd, this, zero_smul])
        exact hne (uniq y hyB y' hyB' _ hxk (by rw [D_flip, e1, neg_zero]) (by rw [D_flip, k1', neg_zero]))
      have dj : Disjoint (Ok2 P Q l (rf Q y p)) (Ok2 P Q l (rf Q y' p')) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        obtain ⟨hu, a, ha, w, hw, hau, hwu, e1⟩ := Finset.mem_filter.mp h1
        obtain ⟨-, a', ha', w', hw', hau', hwu', e1'⟩ := Finset.mem_filter.mp h2
        have huL := (Finset.mem_filter.mp hu).1
        have hwa := (ab_ne hw ha).symm
        have hwa' := (ab_ne hw' ha').symm
        have e := Ls_eq h huL hau hwu hwa
        rw [← e] at hau' hwu'
        have e2 : D a w (rf Q y' p') = 0 := by
          have e := Ls_eq h huL (by rw [← e]; exact hau') (by rw [← e]; exact hwu') hwa'
          rw [← e] at hau hwu
          exact D_of_lin (h.cr_ne (BP a' ha') (AP w' hw') hwa') (mem_ln.mp hau).2 (mem_ln.mp hwu).2 e1'
        have e3 : D (rf Q y p) (rf Q y' p') w = 0 := D_of_lin (h.cr_ne (BP a ha) (AP w hw) hwa) e1 e2 (D_right _ _)
        have w0 := h.ne0 (AP w hw)
        rcases chord_only hQ hn ck k2 k2' e3 (mKA.mp hw).2.1 with ⟨c, hc⟩ | ⟨c, hc⟩
        · exact hk w hw ⟨c, by rintro rfl; exact w0 (by rw [hc, zero_smul]), hc⟩
        · exact hk' w hw ⟨c, by rintro rfl; exact w0 (by rw [hc, zero_smul]), hc⟩
      exact dj
    have z5 : Z5.card ≤ 2 := by
      by_contra hc
      push Not at hc
      obtain ⟨y1, m1, y2, m2, y3, m3, n12, n13, n23⟩ := Finset.two_lt_card.mp hc
      obtain ⟨i1, p1, j1, k1, l1, q1, r1⟩ := Finset.mem_filter.mp m1
      obtain ⟨i2, p2, j2, k2, l2, q2, r2⟩ := Finset.mem_filter.mp m2
      obtain ⟨i3, p3, j3, k3, l3, q3, r3⟩ := Finset.mem_filter.mp m3
      have b1 := big y1 i1 l1 p1 j1 k1 r1
      have b2 := big y2 i2 l2 p2 j2 k2 r2
      have b3 := big y3 i3 l3 p3 j3 k3 r3
      have d12 := z5' y1 y2 p1 p2 i1 i2 j1 j2 q1 q2 r1 r2 n12
      have d13 := z5' y1 y3 p1 p3 i1 i3 j1 j3 q1 q3 r1 r3 n13
      have d23 := z5' y2 y3 p2 p3 i2 i3 j2 j3 q2 q3 r2 r3 n23
      have e1 := Finset.card_union_of_disjoint d12
      have e2 := Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13, d23⟩)
      have h3 : ((Ok2 P Q l (rf Q y1 p1) ∪ Ok2 P Q l (rf Q y2 p2)) ∪ Ok2 P Q l (rf Q y3 p3)).card ≤ (Two P).card :=
        Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.filter_subset _ _))
      omega
    have key : B ⊆ Bad P 15 ∪ (Z2 ∪ (Z3 ∪ (Z4 ∪ (Z5 ∪ Z0)))) := by
      intro y hy
      simp only [Finset.mem_union]
      by_contra hc
      push Not at hc
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hc
      obtain ⟨yP, y1, y2⟩ := mKB.mp hy
      have hxy := eb_ne hx hy
      have c := cxy y hy
      have onlyE : ∀ x' ∈ E, x' ∈ ln P x y → x' = x := by
        intro x' hx' hc'
        by_contra hne
        exact k2 (Finset.mem_filter.mpr ⟨hy, x', hx', hne, by rw [D_flip, (mem_ln.mp hc').2, neg_zero]⟩)
      apply k6
      refine Finset.mem_filter.mpr ⟨hy, ln P x y, Finset.mem_filter.mpr ⟨?_, ln_self_left xP, onlyE⟩, ln_self_right yP⟩
      by_cases hp : ∃ p ∈ A, D x y p = 0
      · obtain ⟨p, hp, hD⟩ := hp
        have hD' : D x p y = 0 := by rw [D_flip, hD, neg_zero]
        obtain ⟨pP, p1, p2⟩ := mKA.mp hp
        have cpy := h.cr_ne pP yP (ab_ne hp hy)
        have gp : p ∉ Bad P 15 := fun hc => k3 (Finset.mem_filter.mpr ⟨hy, p, hc, hp, hD'⟩)
        have ht : ∃ t ∈ A, Pj (rf Q y p) t := by
          by_contra hc
          push Not at hc
          exact k5 (Finset.mem_filter.mpr ⟨hy, p, hp, gp, k1, hD', hc⟩)
        obtain ⟨t, ht, e⟩ := ht
        have hpyx : D p y x = 0 := by rw [D_rot, hD']
        have htp : t ≠ p := by
          rintro rfl
          have e2 := rf_tan cpy e
          obtain ⟨a, b, e3⟩ := col_span cpy hpyx
          refine k4 (Finset.mem_filter.mpr ⟨hy, t, Finset.mem_filter.mpr ⟨hp, ?_⟩, hD'⟩)
          rw [e3, pb_symm, pb_comb hQ, pb_self hQ, p1, pb_symm Q y t, e2]; ring
        have hD2 := line_rf e
        have hD2' : D p y t = 0 := by rw [D_flip, hD2, neg_zero]
        have hD3 : D x y t = 0 := D_of_lin cpy hpyx (D_right _ _) hD2'
        apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ln_Ls xP yP hxy, ?_⟩, x, hx, ln_self_left xP⟩
        have hsub : ({x, y, p, t} : Finset V) ⊆ ln P x y := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact ln_self_left xP
          · exact ln_self_right yP
          · exact mem_ln.mpr ⟨pP, hD⟩
          · exact mem_ln.mpr ⟨AP z ht, hD3⟩
        have h4 : ({x, y, p, t} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair htp.symm]
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨(ab_ne hp hy).symm, (ab_ne ht hy).symm⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hxy, (ae_ne hp hx).symm, (ae_ne ht hx).symm⟩
        rw [← h4]; exact Finset.card_le_card hsub
      · push Not at hp
        apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ln_Ls xP yP hxy, ?_⟩, x, hx, ln_self_left xP, y, hy, ln_self_right yP⟩
        have : ln P x y = {x, y} := by
          ext z
          rw [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hz
            obtain ⟨zP, hz'⟩ := mem_ln.mp hz
            by_cases z2 : lin l z = 0
            · right
              by_contra hzy
              exact h.cr_ne zP yP hzy (mL c x2 z2 y1 hz' (D_right _ _))
            · by_cases z1 : Q z = 0
              · exact absurd hz' (hp z (mKA.mpr ⟨zP, z1, z2⟩))
              · exact Or.inl (onlyE z (mKE.mpr ⟨zP, z1, z2⟩) hz)
          · rintro (rfl | rfl)
            · exact ln_self_left xP
            · exact ln_self_right yP
        rw [this, Finset.card_pair hxy]
    have := Finset.card_le_card key
    have u1 := Finset.card_union_le (Bad P 15) (Z2 ∪ (Z3 ∪ (Z4 ∪ (Z5 ∪ Z0))))
    have u2 := Finset.card_union_le Z2 (Z3 ∪ (Z4 ∪ (Z5 ∪ Z0)))
    have u3 := Finset.card_union_le Z3 (Z4 ∪ (Z5 ∪ Z0))
    have u4 := Finset.card_union_le Z4 (Z5 ∪ Z0)
    have u5 := Finset.card_union_le Z5 Z0
    omega
  have := Finset.card_union_le F3 RR
  omega

end DME
