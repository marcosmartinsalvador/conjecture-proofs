import conjectures.dirac_motzkin_explicit.Refl

/-! Points on a conic and a line: good points, and the lines through a missing point. -/

namespace DME

open Classical

variable {P : Finset V} {Q : V → ℝ} {l : V}

noncomputable def KA (P : Finset V) (Q : V → ℝ) (l : V) : Finset V := P.filter (fun p => Q p = 0 ∧ lin l p ≠ 0)
noncomputable def KB (P : Finset V) (Q : V → ℝ) (l : V) : Finset V := P.filter (fun p => lin l p = 0 ∧ Q p ≠ 0)
noncomputable def KE (P : Finset V) (Q : V → ℝ) (l : V) : Finset V := P.filter (fun p => Q p ≠ 0 ∧ lin l p ≠ 0)

lemma mKA {p : V} : p ∈ KA P Q l ↔ p ∈ P ∧ Q p = 0 ∧ lin l p ≠ 0 := Finset.mem_filter
lemma mKB {p : V} : p ∈ KB P Q l ↔ p ∈ P ∧ lin l p = 0 ∧ Q p ≠ 0 := Finset.mem_filter
lemma mKE {p : V} : p ∈ KE P Q l ↔ p ∈ P ∧ Q p ≠ 0 ∧ lin l p ≠ 0 := Finset.mem_filter

lemma Cfg.pj (h : Cfg P) {p q : V} (hp : p ∈ P) (hq : q ∈ P) (e : Pj p q) : p = q := by
  by_contra hne; exact h.cr_ne hp hq hne e.cr

lemma Cfg.ne0 (h : Cfg P) {p : V} (hp : p ∈ P) : p ≠ 0 := by
  rintro rfl; have := h.one _ hp; simp at this

lemma Cfg.sm (h : Cfg P) {p q : V} (hp : p ∈ P) (hq : q ∈ P) {c : ℝ} (e : q = c • p) : q = p := by
  refine (h.pj hp hq ⟨c, ?_, e⟩).symm
  rintro rfl; exact h.ne0 hq (by rw [e, zero_smul])

lemma inj_le {α β : Type*} {s : Finset α} {t : Finset β} (r : α → β → Prop) (H : ∀ a ∈ s, ∃ b ∈ t, r a b)
    (I : ∀ a ∈ s, ∀ a' ∈ s, ∀ b ∈ t, r a b → r a' b → a = a') : s.card ≤ t.card :=
  Finset.card_le_card_of_forall_subsingleton r H
    (fun b hb a ha a' ha' => I a ha.1 a' ha'.1 b hb ha.2 ha'.2)

/-- two points of `L` on a line through a point that is not on `L` -/
lemma mL {s w z r : V} (hsw : cr s w ≠ 0) (hs : lin l s ≠ 0) (hz : lin l z = 0) (hr : lin l r = 0)
    (h1 : D s w z = 0) (h2 : D s w r = 0) : cr z r = 0 := by
  by_contra hc
  exact hs (lin_line hc hz hr s (D_of_lin hsw h1 h2 (D_left s w)))

lemma conic_line_le (h : Cfg P) (hQ : Q ∈ M 2) (hn : NoLine Q) {m : V} (m0 : m ≠ 0) {T : Finset V} (hT : T ⊆ P)
    (h1 : ∀ t ∈ T, Q t = 0) (h2 : ∀ t ∈ T, lin m t = 0) : T.card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨p, q, r, hp, hq, hr, n1, n2, n3⟩ := Finset.two_lt_card_iff.mp hc
  exact conic_D hQ hn (h.cr_ne (hT hp) (hT hq) n1) (h.cr_ne (hT hp) (hT hr) n2) (h.cr_ne (hT hq) (hT hr) n3)
    (h1 p hp) (h1 q hq) (h1 r hr) (D_of_lin m0 (h2 p hp) (h2 q hq) (h2 r hr))

lemma pb_lin (hQ : Q ∈ M 2) (r : V) : ∃ m : V, ∀ v, pb Q v r = lin m v := by
  obtain ⟨m, hm⟩ := exists_lin
    { toFun := fun v => pb Q v r
      map_add' := fun x y => by have := pb_comb hQ x y r 1 1; simpa using this
      map_smul' := fun c x => by simp [pb_smul hQ] }
  exact ⟨m, hm⟩

/-- tangents through a point off the conic -/
lemma tangents_le (h : Cfg P) (hQ : Q ∈ M 2) (hn : NoLine Q) {r : V} (hr : Q r ≠ 0) :
    ((KA P Q l).filter (fun p => pb Q p r = 0)).card ≤ 2 := by
  obtain ⟨m, hm⟩ := pb_lin hQ r
  refine conic_line_le h hQ hn (m := m) ?_ (fun t ht => (mKA.mp (Finset.mem_filter.mp ht).1).1)
    (fun t ht => (mKA.mp (Finset.mem_filter.mp ht).1).2.1) (fun t ht => by rw [← hm]; exact (Finset.mem_filter.mp ht).2)
  rintro rfl
  have := hm r
  rw [pb_self hQ] at this
  apply hr
  simpa [lin] using this

noncomputable def X1 (P : Finset V) (Q : V → ℝ) (l x : V) : Finset V :=
  (KA P Q l).filter (fun q => q ≠ x ∧ ¬ ∃ y ∈ KB P Q l, Pj (rf Q y x) q)
noncomputable def X2 (P : Finset V) (Q : V → ℝ) (l x : V) : Finset V :=
  (KB P Q l).filter (fun y => ¬ ∃ t ∈ KA P Q l, t ≠ x ∧ Pj (rf Q y x) t)
noncomputable def X3 (P : Finset V) (Q : V → ℝ) (l y : V) : Finset V :=
  (KA P Q l).filter (fun s => ¬ ∃ t ∈ KA P Q l, t ≠ s ∧ Pj (rf Q y s) t)

variable (h : Cfg P) (hQ : Q ∈ M 2) (hn : NoLine Q)
include h hQ hn

lemma X1_le {x : V} (hx : x ∈ KA P Q l) : (X1 P Q l x).card ≤ ord P x + (KE P Q l).card := by
  obtain ⟨xP, x1, x2⟩ := mKA.mp hx
  refine good_miss h xP (fun t ht => (mKA.mp (Finset.mem_filter.mp ht).1).1) ?_ (fun hE => (mKE.mp hE).2.1 x1)
  intro q hq
  obtain ⟨hq1, hqx, hq2⟩ := Finset.mem_filter.mp hq
  obtain ⟨qP, q1, q2⟩ := mKA.mp hq1
  have c := h.cr_ne xP qP hqx.symm
  refine ⟨hqx, fun hE => (mKE.mp hE).2.1 q1, fun z hz => ?_⟩
  obtain ⟨zP, hz⟩ := mem_ln.mp hz
  by_cases z1 : Q z = 0
  · rcases chord_only hQ hn c x1 q1 hz z1 with ⟨d, e⟩ | ⟨d, e⟩
    · exact Or.inl (h.sm xP zP e)
    · exact Or.inr (Or.inl (h.sm qP zP e))
  · by_cases z2 : lin l z = 0
    · exact absurd ⟨z, mKB.mpr ⟨zP, z2, z1⟩, rf_line hQ x1 q1 c z1 hz⟩ hq2
    · exact Or.inr (Or.inr (mKE.mpr ⟨zP, z1, z2⟩))

lemma X2_le {x : V} (hx : x ∈ KA P Q l) : (X2 P Q l x).card ≤ ord P x + (KE P Q l).card := by
  obtain ⟨xP, x1, x2⟩ := mKA.mp hx
  refine good_miss h xP (fun t ht => (mKB.mp (Finset.mem_filter.mp ht).1).1) ?_ (fun hE => (mKE.mp hE).2.1 x1)
  intro y hy
  obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
  obtain ⟨yP, y1, y2⟩ := mKB.mp hy1
  have hyx : y ≠ x := by rintro rfl; exact x2 y1
  have c := h.cr_ne xP yP hyx.symm
  refine ⟨hyx, fun hE => (mKE.mp hE).2.2 y1, fun z hz => ?_⟩
  obtain ⟨zP, hz⟩ := mem_ln.mp hz
  by_cases z2 : lin l z = 0
  · right; left
    by_contra hzy
    exact h.cr_ne zP yP hzy (mL c x2 z2 y1 hz (D_right _ _))
  · by_cases z1 : Q z = 0
    · left
      by_contra hzx
      refine hy2 ⟨z, mKA.mpr ⟨zP, z1, z2⟩, hzx, rf_line hQ x1 z1 (h.cr_ne xP zP (Ne.symm hzx)) y2 ?_⟩
      rw [D_flip, hz, neg_zero]
    · exact Or.inr (Or.inr (mKE.mpr ⟨zP, z1, z2⟩))

lemma X3_le {y : V} (hy : y ∈ KB P Q l) : (X3 P Q l y).card ≤ ord P y + (KE P Q l).card := by
  obtain ⟨yP, y1, y2⟩ := mKB.mp hy
  refine good_miss h yP (fun t ht => (mKA.mp (Finset.mem_filter.mp ht).1).1) ?_ (fun hE => (mKE.mp hE).2.2 y1)
  intro s hs
  obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
  obtain ⟨sP, s1, s2⟩ := mKA.mp hs1
  have hys : s ≠ y := by rintro rfl; exact s2 y1
  have c := h.cr_ne sP yP hys
  refine ⟨hys, fun hE => (mKE.mp hE).2.1 s1, fun z hz => ?_⟩
  obtain ⟨zP, hz⟩ := mem_ln.mp hz
  have hz' : D s y z = 0 := by rw [D_swap, hz, neg_zero]
  by_cases z2 : lin l z = 0
  · left
    by_contra hzy
    exact h.cr_ne zP yP hzy (mL c s2 z2 y1 hz' (D_right _ _))
  · by_cases z1 : Q z = 0
    · right; left
      by_contra hzs
      refine hs2 ⟨z, mKA.mpr ⟨zP, z1, z2⟩, hzs, rf_line hQ s1 z1 (h.cr_ne sP zP (Ne.symm hzs)) y2 ?_⟩
      rw [D_flip, hz', neg_zero]
    · exact Or.inr (Or.inr (mKE.mpr ⟨zP, z1, z2⟩))

omit hn in
/-- two points of the conic with the same second point -/
lemma rf_same {y s s' t : V} (hy : Q y ≠ 0) (hs : s ∈ P) (hs' : s' ∈ P) (h1 : Pj (rf Q y s) t) (h2 : Pj (rf Q y s') t) :
    s = s' := h.pj hs hs' ((h1.rf_back hQ hy).symm.trans (h2.rf_back hQ hy))

omit hQ hn in
/-- two points of `L` with the same second point -/
lemma rf_same' {y y' s t : V} (hy : y ∈ KB P Q l) (hy' : y' ∈ KB P Q l) (hs : s ∈ KA P Q l) (ht : t ∈ P) (hne : t ≠ s)
    (h1 : Pj (rf Q y s) t) (h2 : Pj (rf Q y' s) t) : y = y' := by
  by_contra hc
  obtain ⟨sP, -, s2⟩ := mKA.mp hs
  obtain ⟨yP, y1, -⟩ := mKB.mp hy
  obtain ⟨yP', y1', -⟩ := mKB.mp hy'
  exact h.cr_ne yP yP' hc (mL (h.cr_ne sP ht hne.symm) s2 y1 y1' (line_rf h1) (line_rf h2))

/-- ordinary lines through `r` with two points of the conic -/
noncomputable def Or2 (P : Finset V) (Q : V → ℝ) (l r : V) : Finset (Finset V) :=
  (Two P).filter (fun u => ∃ s ∈ KA P Q l, ∃ w ∈ KA P Q l, s ≠ w ∧ s ∈ u ∧ w ∈ u ∧ D s w r = 0)

/-- **A missing point of the line is on many ordinary lines.** -/
lemma miss1 (l0 : l ≠ 0) {p q r y v : V} {g : ℕ} (hq : q ∈ KA P Q l) (r1 : lin l r = 0) (r2 : Q r ≠ 0)
    (hr : ∀ y ∈ KB P Q l, ¬ Pj y r) (hpq : Pj (rf Q r p) q) (hy : y ∈ KB P Q l) (hv : v ∈ KA P Q l)
    (hpv : Pj (rf Q y p) v) (gq : ord P q ≤ g) (gy : ord P y ≤ g) (gv : ord P v ≤ g) :
    (KA P Q l).card ≤ 2 * (Or2 P Q l r).card + 3 * g + 5 * (KE P Q l).card + 4 := by
  set e := (KE P Q l).card
  obtain ⟨yP, y1, y2⟩ := mKB.mp hy
  set A := KA P Q l with hA
  have AP : ∀ s ∈ A, s ∈ P := fun s hs => (mKA.mp hs).1
  set N2 := A.filter (fun s => ∃ t ∈ insert q (X1 P Q l q), Pj (rf Q y s) t)
  set N3 := A.filter (fun s => ∃ z ∈ insert y (X2 P Q l v), Q z ≠ 0 ∧ ∃ t, Pj (rf Q y s) t ∧ Pj (rf Q z q) t)
  set N4 := A.filter (fun s => pb Q s r = 0)
  set N5 := A.filter (fun s => ∃ x ∈ KE P Q l, D x r s = 0)
  set S := A.filter (fun s => ∃ u ∈ Or2 P Q l r, s ∈ u)
  have c1 : (X3 P Q l y).card ≤ g + e := (X3_le h hQ hn hy).trans (by omega)
  have c2 : N2.card ≤ g + e + 1 := by
    refine (inj_le (t := insert q (X1 P Q l q)) (fun s t => Pj (rf Q y s) t) (fun s hs => (Finset.mem_filter.mp hs).2) ?_).trans
      ((Finset.card_insert_le _ _).trans ?_)
    · intro s hs s' hs' t _ e1 e2
      exact rf_same h hQ y2 (AP s (Finset.mem_filter.mp hs).1) (AP s' (Finset.mem_filter.mp hs').1) e1 e2
    · have := X1_le h hQ hn hq; omega
  have c3 : N3.card ≤ g + e + 1 := by
    refine (inj_le (t := insert y (X2 P Q l v)) (fun s z => Q z ≠ 0 ∧ ∃ t, Pj (rf Q y s) t ∧ Pj (rf Q z q) t)
      (fun s hs => (Finset.mem_filter.mp hs).2) ?_).trans ((Finset.card_insert_le _ _).trans ?_)
    · rintro s hs s' hs' z _ ⟨-, t, e1, e2⟩ ⟨-, t', e1', e2'⟩
      exact rf_same h hQ y2 (AP s (Finset.mem_filter.mp hs).1) (AP s' (Finset.mem_filter.mp hs').1) e1
        (e1'.trans (e2'.symm.trans e2))
    · have := X2_le h hQ hn hv; omega
  have c4 : N4.card ≤ 2 := tangents_le h hQ hn r2
  have c5 : N5.card ≤ 2 * e := by
    have : N5 ⊆ (KE P Q l).biUnion (fun x => A.filter (fun s => D x r s = 0)) := by
      intro s hs
      obtain ⟨h1, x, hx, h2⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨h1, h2⟩⟩
    refine (Finset.card_le_card this).trans ?_
    rw [mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ (fun x hx => ?_)
    refine conic_line_le h hQ hn (m := cr x r) ?_ (fun t ht => AP t (Finset.mem_filter.mp ht).1)
      (fun t ht => (mKA.mp (Finset.mem_filter.mp ht).1).2.1) (fun t ht => (Finset.mem_filter.mp ht).2)
    intro h0
    obtain ⟨xP, -, x2⟩ := mKE.mp hx
    obtain ⟨c, hc⟩ := prop_of_cr (h.ne0 xP) h0
    rw [hc, lin_smul] at r1
    have : c = 0 := (mul_eq_zero.mp r1).resolve_right x2
    apply r2; rw [hc, homog hQ, this]; ring
  have c6 : S.card ≤ 2 * (Or2 P Q l r).card := by
    have : S ⊆ (Or2 P Q l r).biUnion id := by
      intro s hs
      obtain ⟨-, u, hu, h2⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_biUnion.mpr ⟨u, hu, h2⟩
    refine (Finset.card_le_card this).trans ?_
    rw [mul_comm]
    exact Finset.card_biUnion_le_card_mul _ _ _ (fun u hu =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.le)
  have key : A ⊆ X3 P Q l y ∪ (N2 ∪ (N3 ∪ (N4 ∪ (N5 ∪ S)))) := by
    intro s hs
    simp only [Finset.mem_union]
    by_contra hc
    push Not at hc
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hc
    obtain ⟨sP, s1, s2⟩ := mKA.mp hs
    have k1' : ∃ t ∈ KA P Q l, t ≠ s ∧ Pj (rf Q y s) t := by
      by_contra hc; exact k1 (Finset.mem_filter.mpr ⟨hs, hc⟩)
    obtain ⟨t, ht, hts, e1⟩ := k1'
    have ht2 : t ∉ insert q (X1 P Q l q) := fun hc => k2 (Finset.mem_filter.mpr ⟨hs, t, hc, e1⟩)
    rw [Finset.mem_insert, not_or] at ht2
    have k2' : ∃ z ∈ KB P Q l, Pj (rf Q z q) t := by
      by_contra hc; exact ht2.2 (Finset.mem_filter.mpr ⟨ht, ht2.1, hc⟩)
    obtain ⟨z, hz, e2⟩ := k2'
    obtain ⟨zP, z1, z2⟩ := mKB.mp hz
    have hz2 : z ∉ insert y (X2 P Q l v) := fun hc => k3 (Finset.mem_filter.mpr ⟨hs, z, hc, z2, t, e1, e2⟩)
    rw [Finset.mem_insert, not_or] at hz2
    have k3' : ∃ w ∈ KA P Q l, w ≠ v ∧ Pj (rf Q z v) w := by
      by_contra hc; exact hz2.2 (Finset.mem_filter.mpr ⟨hz, hc⟩)
    obtain ⟨w, hw, -, e3⟩ := k3'
    obtain ⟨wP, w1, w2⟩ := mKA.mp hw
    have cyz := h.cr_ne yP zP (Ne.symm hz2.1)
    have e4 : Pj (rf Q r s) w := chain5 hQ y2 z2 cyz (D_of_lin l0 y1 z1 r1) e1 (e2.rf_back hQ z2)
      (hpq.rf_back hQ r2) hpv e3
    have hsr : cr s r ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := prop_of_cr (h.ne0 sP) h0
      apply r2; rw [hc, homog hQ, s1, mul_zero]
    have hws : s ≠ w := by
      rintro rfl
      exact k4 (Finset.mem_filter.mpr ⟨hs, rf_tan hsr e4⟩)
    have csw := h.cr_ne sP wP hws
    have hD := line_rf e4
    apply k6
    refine Finset.mem_filter.mpr ⟨hs, ln P s w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ln_Ls sP wP hws, ?_⟩,
      s, hs, w, hw, hws, ln_self_left sP, ln_self_right wP, hD⟩, ln_self_left sP⟩
    have : ln P s w = {s, w} := by
      ext x
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨xP, hx⟩ := mem_ln.mp hx
        by_cases x1 : Q x = 0
        · rcases chord_only hQ hn csw s1 w1 hx x1 with ⟨d, e⟩ | ⟨d, e⟩
          · exact Or.inl (h.sm sP xP e)
          · exact Or.inr (h.sm wP xP e)
        · exfalso
          by_cases x2 : lin l x = 0
          · have h0 := mL csw s2 x2 r1 hx hD
            obtain ⟨c, hc⟩ := prop_of_cr (h.ne0 xP) h0
            refine hr x (mKB.mpr ⟨xP, x2, x1⟩) ⟨c, ?_, hc⟩
            rintro rfl; apply r2; rw [hc, homog hQ]; ring
          · exact k5 (Finset.mem_filter.mpr ⟨hs, x, mKE.mpr ⟨xP, x1, x2⟩,
              D_of_lin csw hx hD (D_left _ _)⟩)
      · rintro (rfl | rfl)
        · exact ln_self_left sP
        · exact ln_self_right wP
    rw [this, Finset.card_pair hws]
  have := Finset.card_le_card key
  have u1 := Finset.card_union_le (X3 P Q l y) (N2 ∪ (N3 ∪ (N4 ∪ (N5 ∪ S))))
  have u2 := Finset.card_union_le N2 (N3 ∪ (N4 ∪ (N5 ∪ S)))
  have u3 := Finset.card_union_le N3 (N4 ∪ (N5 ∪ S))
  have u4 := Finset.card_union_le N4 (N5 ∪ S)
  have u5 := Finset.card_union_le N5 S
  omega

/-- ordinary lines through `k` with one point of the conic and one of the line -/
noncomputable def Ok2 (P : Finset V) (Q : V → ℝ) (l k : V) : Finset (Finset V) :=
  (Two P).filter (fun u => ∃ y ∈ KB P Q l, ∃ w ∈ KA P Q l, y ∈ u ∧ w ∈ u ∧ D y w k = 0)

/-- **A missing point of the conic is on many ordinary lines.** -/
lemma miss2 (l0 : l ≠ 0) {p y s t : V} {g : ℕ} (hp : p ∈ KA P Q l) (hy : y ∈ KB P Q l)
    (hk : ∀ t ∈ KA P Q l, ¬ Pj (rf Q y p) t) (hs : s ∈ KA P Q l) (ht : t ∈ KA P Q l)
    (hst : Pj (rf Q y s) t) (gp : ord P p ≤ g) (gs : ord P s ≤ g) (gt : ord P t ≤ g) :
    (KB P Q l).card ≤ (Ok2 P Q l (rf Q y p)).card + 3 * g + 4 * (KE P Q l).card + 2 := by
  set e := (KE P Q l).card
  set k := rf Q y p with hkd
  obtain ⟨yP, y1, y2⟩ := mKB.mp hy
  obtain ⟨pP, p1, p2⟩ := mKA.mp hp
  obtain ⟨sP, s1, s2⟩ := mKA.mp hs
  have kQ : Q k = 0 := by rw [hkd, Q_rf hQ, p1, mul_zero]
  have kl : lin l k ≠ 0 := by
    rw [hkd]; unfold rf; rw [lin_sub, lin_smul, lin_smul, y1, mul_zero, sub_zero]
    exact mul_ne_zero y2 p2
  have k0 : k ≠ 0 := by intro h0; apply kl; rw [h0]; simp [lin]
  set B := KB P Q l with hB
  set N2 := B.filter (fun y' => ∃ v ∈ insert p (X1 P Q l p), v ∈ P ∧ v ≠ s ∧ Pj (rf Q y' s) v)
  set N3 := B.filter (fun y' => ∃ z ∈ X2 P Q l t, ∃ v ∈ P, v ≠ s ∧ Pj (rf Q y' s) v ∧ Pj (rf Q z p) v)
  set N5 := B.filter (fun y' => ∃ x ∈ KE P Q l, D k x y' = 0)
  set S := B.filter (fun y' => ∃ u ∈ Ok2 P Q l k, y' ∈ u)
  have c1 : (X2 P Q l s).card ≤ g + e := (X2_le h hQ hn hs).trans (by omega)
  have c2 : N2.card ≤ g + e + 1 := by
    refine (inj_le (t := insert p (X1 P Q l p)) (fun y' v => v ∈ P ∧ v ≠ s ∧ Pj (rf Q y' s) v)
      (fun s hs => (Finset.mem_filter.mp hs).2) ?_).trans ((Finset.card_insert_le _ _).trans ?_)
    · rintro a ha a' ha' v _ ⟨i1, i2, i3⟩ ⟨-, -, i3'⟩
      exact rf_same' h (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha').1 hs i1 i2 i3 i3'
    · have := X1_le h hQ hn hp; omega
  have c3 : N3.card ≤ g + e := by
    refine (inj_le (t := X2 P Q l t) (fun y' z => ∃ v ∈ P, v ≠ s ∧ Pj (rf Q y' s) v ∧ Pj (rf Q z p) v)
      (fun s hs => (Finset.mem_filter.mp hs).2) ?_).trans ?_
    · rintro a ha a' ha' z _ ⟨v, i1, i2, i3, i4⟩ ⟨v', i1', i2', i3', i4'⟩
      obtain rfl := h.pj i1 i1' (i4.symm.trans i4')
      exact rf_same' h (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha').1 hs i1 i2 i3 i3'
    · have := X2_le h hQ hn ht; omega
  have c5 : N5.card ≤ e := by
    refine inj_le (t := KE P Q l) (fun y' x => D k x y' = 0) (fun s hs => (Finset.mem_filter.mp hs).2) ?_
    intro a ha a' ha' x hx i i'
    by_contra hne
    obtain ⟨aP, a1, a2⟩ := mKB.mp (Finset.mem_filter.mp ha).1
    obtain ⟨aP', a1', a2'⟩ := mKB.mp (Finset.mem_filter.mp ha').1
    obtain ⟨xP, x1, x2⟩ := mKE.mp hx
    refine h.cr_ne aP aP' hne (mL (l := l) (s := k) (w := x) ?_ kl a1 a1' i i')
    intro h0
    obtain ⟨c, hc⟩ := prop_of_cr k0 h0
    apply x1; rw [hc, homog hQ, kQ, mul_zero]
  have c6 : S.card ≤ (Ok2 P Q l k).card := by
    refine inj_le (t := Ok2 P Q l k) (fun y' u => y' ∈ u) (fun s hs => (Finset.mem_filter.mp hs).2) ?_
    intro a ha a' ha' u hu i i'
    by_contra hne
    obtain ⟨aP, a1, a2⟩ := mKB.mp (Finset.mem_filter.mp ha).1
    obtain ⟨aP', a1', a2'⟩ := mKB.mp (Finset.mem_filter.mp ha').1
    obtain ⟨hu1, -, -, w, hw, -, hwu, -⟩ := Finset.mem_filter.mp hu
    have := Ls_eq h (Finset.mem_filter.mp hu1).1 i i' hne
    rw [← this] at hwu
    exact (mKA.mp hw).2.2 (lin_line (h.cr_ne aP aP' hne) a1 a1' w (mem_ln.mp hwu).2)
  have key : B ⊆ {y} ∪ (X2 P Q l s ∪ (N2 ∪ (N3 ∪ (N5 ∪ S)))) := by
    intro y' hy'
    simp only [Finset.mem_union, Finset.mem_singleton]
    by_contra hc
    push Not at hc
    obtain ⟨k0', k1, k2, k3, k5, k6⟩ := hc
    obtain ⟨yP', y1', y2'⟩ := mKB.mp hy'
    have k1' : ∃ v ∈ KA P Q l, v ≠ s ∧ Pj (rf Q y' s) v := by
      by_contra hc; exact k1 (Finset.mem_filter.mpr ⟨hy', hc⟩)
    obtain ⟨v, hv, hvs, e1⟩ := k1'
    have vP := (mKA.mp hv).1
    have hv2 : v ∉ insert p (X1 P Q l p) := fun hc => k2 (Finset.mem_filter.mpr ⟨hy', v, hc, vP, hvs, e1⟩)
    rw [Finset.mem_insert, not_or] at hv2
    have k2' : ∃ z ∈ KB P Q l, Pj (rf Q z p) v := by
      by_contra hc; exact hv2.2 (Finset.mem_filter.mpr ⟨hv, hv2.1, hc⟩)
    obtain ⟨z, hz, e2⟩ := k2'
    obtain ⟨zP, z1, z2⟩ := mKB.mp hz
    have k3' : ∃ w ∈ KA P Q l, w ≠ t ∧ Pj (rf Q z t) w := by
      by_contra hc
      exact k3 (Finset.mem_filter.mpr ⟨hy', z, Finset.mem_filter.mpr ⟨hz, hc⟩, v, vP, hvs, e1, e2⟩)
    obtain ⟨w, hw, -, e3⟩ := k3'
    obtain ⟨wP, w1, w2⟩ := mKA.mp hw
    have e4 := chain5 hQ y2 y2' (h.cr_ne yP yP' (Ne.symm k0')) (D_of_lin l0 y1 y1' z1) (hst.rf_back hQ y2) e1
      (e2.rf_back hQ z2) (Pj.refl k) (Pj.refl (rf Q y' k))
    have e5 : Pj (rf Q y' k) w := e4.symm.trans e3
    have hkw : cr k w ≠ 0 := by
      intro h0
      obtain ⟨c, hc⟩ := prop_of_cr k0 h0
      refine hk w hw ⟨c, ?_, hc⟩
      rintro rfl; exact h.ne0 wP (by rw [hc, zero_smul])
    have hD := line_rf e5
    have hyw : y' ≠ w := by rintro rfl; exact w2 y1'
    have cyw := h.cr_ne yP' wP hyw
    have hD' : D y' w k = 0 := by rw [D_rot, D_flip, hD, neg_zero]
    apply k6
    refine Finset.mem_filter.mpr ⟨hy', ln P y' w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ln_Ls yP' wP hyw, ?_⟩,
      y', hy', w, hw, ln_self_left yP', ln_self_right wP, hD'⟩, ln_self_left yP'⟩
    have : ln P y' w = {y', w} := by
      ext x
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        obtain ⟨xP, hx⟩ := mem_ln.mp hx
        have hx2 : D k w x = 0 := D_of_lin cyw hD' (D_right _ _) hx
        by_cases x1 : Q x = 0
        · right
          rcases chord_only hQ hn hkw kQ w1 hx2 x1 with ⟨d, e⟩ | ⟨d, e⟩
          · exfalso
            have d0 : d ≠ 0 := by rintro rfl; exact h.ne0 xP (by rw [e, zero_smul])
            refine hk x (mKA.mpr ⟨xP, x1, ?_⟩) ⟨d, d0, e⟩
            rw [e, lin_smul]; exact mul_ne_zero d0 kl
          · exact h.sm wP xP e
        · by_cases x2 : lin l x = 0
          · left
            by_contra hne
            exact h.cr_ne xP yP' hne (mL (l := l) hkw kl x2 y1' hx2 hD)
          · exact absurd (Finset.mem_filter.mpr ⟨hy', x, mKE.mpr ⟨xP, x1, x2⟩,
              D_of_lin cyw hD' hx (D_left _ _)⟩) k5
      · rintro (rfl | rfl)
        · exact ln_self_left yP'
        · exact ln_self_right wP
    rw [this, Finset.card_pair hyw]
  have := Finset.card_le_card key
  have u1 := Finset.card_union_le {y} (X2 P Q l s ∪ (N2 ∪ (N3 ∪ (N5 ∪ S))))
  have u2 := Finset.card_union_le (X2 P Q l s) (N2 ∪ (N3 ∪ (N5 ∪ S)))
  have u3 := Finset.card_union_le N2 (N3 ∪ (N5 ∪ S))
  have u4 := Finset.card_union_le N3 (N5 ∪ S)
  have u5 := Finset.card_union_le N5 S
  rw [Finset.card_singleton] at u1
  omega

end DME
