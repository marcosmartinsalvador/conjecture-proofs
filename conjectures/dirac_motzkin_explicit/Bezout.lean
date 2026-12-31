import conjectures.dirac_motzkin_explicit.Conic

/-! A cubic without a line and another cubic meet in at most nine points. -/

namespace DME

/-- the evaluation of polynomials as functions -/
noncomputable def ev : MvPolynomial (Fin 3) ℝ →ₗ[ℝ] (V → ℝ) :=
  { toFun := fun p v => MvPolynomial.eval v p
    map_add' := fun p q => by funext v; simp
    map_smul' := fun c p => by funext v; simp [MvPolynomial.smul_eval] }

/-- the exponent as a finitely supported function -/
noncomputable def expo (e : ℕ × ℕ × ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e.1, e.2.1, e.2.2]

lemma expo_inj : Function.Injective expo := by
  intro e f h
  have := Finsupp.equivFunOnFinite.symm.injective h
  have h0 := congrFun this 0
  have h1 := congrFun this 1
  have h2 := congrFun this 2
  simp at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

lemma ev_mono (e : ℕ × ℕ × ℕ) : ev (MvPolynomial.monomial (expo e) 1) = mono e := by
  funext v
  show MvPolynomial.eval v (MvPolynomial.monomial (expo e) 1) = mono e v
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => by simp), Fin.prod_univ_three]
  simp [expo, mono]

lemma mono_li : LinearIndependent ℝ mono := by
  have h1 : LinearIndependent ℝ (fun s : Fin 3 →₀ ℕ => MvPolynomial.monomial s (1 : ℝ)) := by
    have := (MvPolynomial.basisMonomials (Fin 3) ℝ).linearIndependent
    simpa [MvPolynomial.coe_basisMonomials] using this
  have h2 := h1.map' ev (by
    rw [LinearMap.ker_eq_bot]
    intro p q h
    exact MvPolynomial.funext (fun v => congrFun h v))
  have h3 := h2.comp expo expo_inj
  have : mono = (⇑ev ∘ fun s : Fin 3 →₀ ℕ => MvPolynomial.monomial s (1 : ℝ)) ∘ expo := by
    funext e; exact (ev_mono e).symm
  rw [this]; exact h3

lemma finrank_M (d : ℕ) : Module.finrank ℝ (M d) = (exps d).card := by
  classical
  have h := finrank_span_finset_eq_card (R := ℝ) (s := (exps d).image mono) (by
    have := (mono_li.comp (fun x : (exps d) => (x : ℕ × ℕ × ℕ)) Subtype.val_injective)
    have h2 := this.linearIndepOn_id
    convert h2 using 1
    ext x; simp)
  rw [Finset.coe_image] at h
  rw [show Module.finrank ℝ (M d) = _ from h, Finset.card_image_of_injective _ mono_li.injective]

lemma fr2 : Module.finrank ℝ (M 2) = 6 := by rw [finrank_M]; decide
lemma fr3 : Module.finrank ℝ (M 3) = 10 := by rw [finrank_M]; decide
lemma fr4 : Module.finrank ℝ (M 4) = 15 := by rw [finrank_M]; decide

lemma exists_form' {d : ℕ} (S : Finset V) (h : S.card < Module.finrank ℝ (M d)) :
    ∃ f ∈ M d, f ≠ 0 ∧ ∀ p ∈ S, f p = 0 := by
  obtain ⟨f, hf, hf0, h0⟩ := exists_form (fun i => ((S.equivFin.symm i : S) : V)) h
  refine ⟨f, hf, hf0, fun p hp => ?_⟩
  have := h0 (S.equivFin ⟨p, hp⟩)
  simpa using this

lemma NoLine.ne_zero {f : V → ℝ} (h : NoLine f) : f ≠ 0 := by
  rintro rfl
  obtain ⟨v, -, hv⟩ := h (Pi.single 0 1) (by intro h; have := congrFun h 0; simp at this)
  exact hv rfl

lemma NoLine.no_factor {f Q : V → ℝ} (h : NoLine f) (m : V) (e : ∀ v, f v = Q v * lin m v) : False := by
  by_cases hm : m = 0
  · apply h.ne_zero; funext v; rw [e, hm]; simp [lin]
  · obtain ⟨v, hv, hv'⟩ := h m hm
    apply hv'; rw [e, hv, mul_zero]

/-- parameters of finitely many points of a conic -/
lemma params {Q : V → ℝ} (hQ : Q ∈ M 2) (hn : NoLine Q) {T : Finset V} (hT : Indep T)
    (h2 : 1 < T.card) (h0 : ∀ t ∈ T, Q t = 0) : ∃ g1 g2 g3, Par Q g1 g2 g3 ∧ ∃ f : V → ℝ,
      (∀ t ∈ T, ∃ c : ℝ, c ≠ 0 ∧ t = c • gam g1 g2 g3 (f t)) ∧ Set.InjOn f T := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
  obtain ⟨g1, g2, g3, hP, h⟩ := par_avoid hQ hn (hT p hp q hq hpq) (h0 p hp) (h0 q hq) T
  have nz : ∀ t ∈ T, t ≠ 0 := by
    intro t ht
    by_cases e : t = p
    · rw [e]; exact (ne_zero_of_cr (hT p hp q hq hpq)).1
    · exact (ne_zero_of_cr (hT t ht p hp e)).1
  choose! c s hc hs using fun v (hv : v ∈ T) => h v hv (nz v hv) (h0 v hv)
  refine ⟨g1, g2, g3, hP, s, fun t ht => ⟨c t, hc t ht, hs t ht⟩, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  apply hT x hx y hy hne
  rw [hs x hx, hs y hy, hxy, cr_smul_left, cr_smul_right, cr_self]; simp

/-- a conic has at most six points on a cubic -/
lemma conic_cub_le {F Q : V → ℝ} (hF : F ∈ M 3) (hFn : NoLine F) (hQ : Q ∈ M 2) (hn : NoLine Q)
    {T : Finset V} (hT : Indep T) (hF0 : ∀ t ∈ T, F t = 0) (hQ0 : ∀ t ∈ T, Q t = 0) : T.card ≤ 6 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨g1, g2, g3, hP, f, hf, hinj⟩ := params hQ hn hT (by omega) hQ0
  have z := conic_zeros hF g1 g2 g3 (T.image f) (by
    rw [Finset.card_image_of_injOn hinj]; omega) (by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨c, hc, e⟩ := hf t ht
    have := hF0 t ht
    rw [e, homog hF] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hc))
  obtain ⟨m, hm⟩ := conic_dvd3 hQ hn hP hF z
  exact hFn.no_factor m hm

/-- a quadratic form with a line is a product -/
lemma not_noLine {Q : V → ℝ} (hQ : Q ∈ M 2) (hQ0 : Q ≠ 0) (hn : ¬ NoLine Q) :
    ∃ l m : V, l ≠ 0 ∧ m ≠ 0 ∧ ∀ v, Q v = lin l v * lin m v := by
  unfold NoLine at hn
  push Not at hn
  obtain ⟨l, hl, h⟩ := hn
  obtain ⟨g, hg, hg'⟩ := lin_dvd hl (d := 1) hQ h
  obtain ⟨m, rfl⟩ := lin_of_mem hg
  refine ⟨l, m, hl, ?_, hg'⟩
  rintro rfl
  apply hQ0; funext v; rw [hg']; simp [lin]

/-- a quadratic form, possibly two lines, has at most six points on a cubic without lines -/
lemma quad_cub_le {F Q : V → ℝ} (hF : F ∈ M 3) (hFn : NoLine F) (hQ : Q ∈ M 2) (hn : Q ≠ 0)
    {T : Finset V} (hT : Indep T) (hF0 : ∀ t ∈ T, F t = 0) (hQ0 : ∀ t ∈ T, Q t = 0) : T.card ≤ 6 := by
  classical
  by_cases h : NoLine Q
  · exact conic_cub_le hF hFn hQ h hT hF0 hQ0
  · obtain ⟨l, m, hl, hm, e⟩ := not_noLine hQ hn h
    have h1 := line_cub_le hF hFn hl (hT.mono (Finset.filter_subset (fun t => lin l t = 0) T))
      (fun t ht => hF0 t (Finset.mem_filter.mp ht).1) (fun t ht => (Finset.mem_filter.mp ht).2)
    have h2 := line_cub_le hF hFn hm (hT.mono (Finset.filter_subset (fun t => lin m t = 0) T))
      (fun t ht => hF0 t (Finset.mem_filter.mp ht).1) (fun t ht => (Finset.mem_filter.mp ht).2)
    have h3 : T ⊆ T.filter (fun t => lin l t = 0) ∪ T.filter (fun t => lin m t = 0) := by
      intro t ht
      have := hQ0 t ht
      rw [e] at this
      rcases mul_eq_zero.mp this with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h⟩)
    have := Finset.card_le_card h3
    have := Finset.card_union_le (T.filter (fun t => lin l t = 0)) (T.filter (fun t => lin m t = 0))
    omega

/-- two cubics with three common points on a line -/
lemma pencil_line {F G : V → ℝ} (hF : F ∈ M 3) (hG : G ∈ M 3) (hFn : NoLine F) {x y z : V}
    (hxy : cr x y ≠ 0) (hxz : cr x z ≠ 0) (hyz : cr y z ≠ 0) (hc : D x y z = 0)
    (Fx : F x = 0) (Fy : F y = 0) (Fz : F z = 0) (Gx : G x = 0) (Gy : G y = 0) (Gz : G z = 0) :
    ∃ c : ℝ, ∀ v, D x y v = 0 → (G - c • F) v = 0 := by
  obtain ⟨a, b, rfl⟩ := col_span hxy hc
  obtain ⟨B, C, hB⟩ := cub_expand hF x y
  obtain ⟨B', C', hB'⟩ := cub_expand hG x y
  have ha : a ≠ 0 := by
    rintro rfl; apply hyz; have := cr_comb x y 0 1 0 b; simpa using this
  have hb : b ≠ 0 := by
    rintro rfl; apply hxz; have := cr_comb x y 1 0 a 0; simpa using this
  rw [hB, Fx, Fy] at Fz
  rw [hB', Gx, Gy] at Gz
  have e1 : a * B + b * C = 0 := by
    have : a * b * (a * B + b * C) = 0 := by linear_combination Fz
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha hb)
  have e2 : a * B' + b * C' = 0 := by
    have : a * b * (a * B' + b * C') = 0 := by linear_combination Gz
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero ha hb)
  have B0 : B ≠ 0 := by
    rintro rfl
    have C0 : C = 0 := by
      have : b * C = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hb
    refine hFn.not_line hxy (fun v hv => ?_)
    obtain ⟨s, t, rfl⟩ := col_span hxy hv
    rw [hB, Fx, Fy, C0]; ring
  refine ⟨B' / B, fun v hv => ?_⟩
  obtain ⟨s, t, rfl⟩ := col_span hxy hv
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hB, hB', Fx, Fy, Gx, Gy]
  have e3 : C' * B = B' * C := by
    apply mul_left_cancel₀ hb
    linear_combination B * e2 - B' * e1
  field_simp
  linear_combination s * t ^ 2 * e3

section
variable {F G : V → ℝ} (hF : F ∈ M 3) (hG : G ∈ M 3) (hFn : NoLine F) (hGF : ∀ c : ℝ, G ≠ c • F)
  {T : Finset V} (hT : Indep T) (h10 : 10 ≤ T.card) (F0 : ∀ t ∈ T, F t = 0) (G0 : ∀ t ∈ T, G t = 0)
include hF hG hFn hGF hT h10 F0 G0

lemma no_three {x y z : V} (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) : D x y z ≠ 0 := by
  classical
  intro hc
  have hl := hT x hx y hy hxy
  obtain ⟨c, h⟩ := pencil_line hF hG hFn hl (hT x hx z hz hxz) (hT y hy z hz hyz) hc
    (F0 x hx) (F0 y hy) (F0 z hz) (G0 x hx) (G0 y hy) (G0 z hz)
  obtain ⟨Q, hQ, hQ'⟩ := lin_dvd hl (d := 2) (sub_mem hG (Submodule.smul_mem _ c hF)) h
  have Q0 : Q ≠ 0 := by
    rintro rfl
    apply hGF c; funext v
    have := hQ' v
    simp only [Pi.sub_apply, Pi.zero_apply, mul_zero] at this
    linarith
  have h1 := line_cub_le hF hFn hl (hT.mono (Finset.filter_subset (fun t => lin (cr x y) t = 0) T))
    (fun t ht => F0 t (Finset.mem_filter.mp ht).1) (fun t ht => (Finset.mem_filter.mp ht).2)
  have h2 := quad_cub_le hF hFn hQ Q0 (hT.mono (Finset.filter_subset (fun t => ¬ lin (cr x y) t = 0) T))
    (fun t ht => F0 t (Finset.mem_filter.mp ht).1) (fun t ht => by
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
      have := hQ' t
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, F0 t ht1, G0 t ht1] at this
      have h3 : lin (cr x y) t * Q t = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left ht2)
  have := Finset.card_filter_add_card_filter_not (s := T) (fun t => lin (cr x y) t = 0)
  omega

omit h10 in
lemma three_on_line (h10 : 10 ≤ T.card) {U : Finset V} (hU : U ⊆ T) (h3 : 3 ≤ U.card) {l : V} (hl : l ≠ 0)
    (h : ∀ t ∈ U, lin l t = 0) : False := by
  obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3⟩ := Finset.two_lt_card.mp h3
  exact no_three hF hG hFn hGF hT h10 F0 G0 (hU hx) (hU hy) (hU hz) h1 h2 h3
    (D_of_lin hl (h x hx) (h y hy) (h z hz))

lemma no_six {Q : V → ℝ} (hQ : Q ∈ M 2) (Q0 : Q ≠ 0) {U : Finset V} (hU : U ⊆ T) (h6 : 6 ≤ U.card)
    (h : ∀ t ∈ U, Q t = 0) : False := by
  classical
  by_cases hn : NoLine Q
  · obtain ⟨g1, g2, g3, hP, f, hf, hinj⟩ := params hQ hn (hT.mono hU) (by omega) h
    -- a parameter with F ≠ 0
    obtain ⟨s0, hs0⟩ : ∃ s, F (gam g1 g2 g3 s) ≠ 0 := by
      by_contra hc
      push Not at hc
      obtain ⟨m, hm⟩ := conic_dvd3 hQ hn hP hF hc
      exact hFn.no_factor m hm
    set c := G (gam g1 g2 g3 s0) / F (gam g1 g2 g3 s0) with hc
    have hH : (G - c • F) ∈ M 3 := sub_mem hG (Submodule.smul_mem _ c hF)
    have zF : ∀ t ∈ U, F (gam g1 g2 g3 (f t)) = 0 := by
      intro t ht
      obtain ⟨c, hc, e⟩ := hf t ht
      have := F0 t (hU ht)
      rw [e, homog hF] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hc)
    have zG : ∀ t ∈ U, G (gam g1 g2 g3 (f t)) = 0 := by
      intro t ht
      obtain ⟨c, hc, e⟩ := hf t ht
      have := G0 t (hU ht)
      rw [e, homog hG] at this
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hc)
    have hs : s0 ∉ U.image f := by
      intro hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact hs0 (zF t ht)
    have z := conic_zeros hH g1 g2 g3 (insert s0 (U.image f)) (by
      rw [Finset.card_insert_of_notMem hs, Finset.card_image_of_injOn hinj]; omega) (by
      intro s hs
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rcases Finset.mem_insert.mp hs with rfl | hs
      · rw [hc]; field_simp; ring
      · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
        rw [zF t ht, zG t ht]; ring)
    obtain ⟨m, hm⟩ := conic_dvd3 hQ hn hP hH z
    have m0 : m ≠ 0 := by
      rintro rfl
      apply hGF c; funext v
      have := hm v
      simp only [Pi.sub_apply, lin, Pi.zero_apply, zero_mul, add_zero, mul_zero] at this
      linarith
    have h1 := conic_cub_le hF hFn hQ hn (hT.mono (Finset.filter_subset (fun t => Q t = 0) T))
      (fun t ht => F0 t (Finset.mem_filter.mp ht).1) (fun t ht => (Finset.mem_filter.mp ht).2)
    have h2 := Finset.card_filter_add_card_filter_not (s := T) (fun t => Q t = 0)
    refine three_on_line hF hG hFn hGF hT F0 G0 h10 (Finset.filter_subset (fun t => ¬ Q t = 0) T)
      (by omega) m0 (fun t ht => ?_)
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    have := hm t
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, F0 t ht1, G0 t ht1] at this
    have h3 : Q t * lin m t = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left ht2
  · obtain ⟨l, m, hl, hm, e⟩ := not_noLine hQ Q0 hn
    have h2 := Finset.card_filter_add_card_filter_not (s := U) (fun t => lin l t = 0)
    by_cases h3 : 3 ≤ (U.filter (fun t => lin l t = 0)).card
    · exact three_on_line hF hG hFn hGF hT F0 G0 h10 ((Finset.filter_subset _ _).trans hU) h3 hl
        (fun t ht => (Finset.mem_filter.mp ht).2)
    · refine three_on_line hF hG hFn hGF hT F0 G0 h10
        ((Finset.filter_subset (fun t => ¬ lin l t = 0) _).trans hU) (by omega) hm (fun t ht => ?_)
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
      have := h t ht1
      rw [e] at this
      exact (mul_eq_zero.mp this).resolve_left ht2

omit h10 in
lemma quartic (h10 : T.card = 10) {p : V} (hp : p ∈ T) : ∃ q ∈ M 4, q p = 1 ∧ ∀ t ∈ T, t ≠ p → q t = 0 := by
  classical
  have h9 : (T.erase p).card = 9 := by rw [Finset.card_erase_of_mem hp]; omega
  obtain ⟨U, hU, hU5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (T.erase p).card by omega)
  have h4 : ((T.erase p) \ U).card = 4 := by rw [Finset.card_sdiff_of_subset hU]; omega
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, e⟩ := Finset.card_eq_four.mp h4
  have mem : ∀ x ∈ (T.erase p) \ U, x ∈ T ∧ x ≠ p := by
    intro x hx
    have := Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1
    exact ⟨this.2, this.1⟩
  have ha := mem a (by rw [e]; simp)
  have hb := mem b (by rw [e]; simp)
  have hc := mem c (by rw [e]; simp)
  have hd := mem d (by rw [e]; simp)
  obtain ⟨Q, hQ, Q0, hQU⟩ := exists_form' (d := 2) U (by rw [fr2]; omega)
  have hUT : U ⊆ T := hU.trans (Finset.erase_subset _ _)
  have hQp : Q p ≠ 0 := by
    intro h
    have hpU : p ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
    refine no_six hF hG hFn hGF hT (by omega) F0 G0 hQ Q0 (U := insert p U)
      (Finset.insert_subset hp hUT) (by rw [Finset.card_insert_of_notMem hpU]; omega) ?_
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact h
    · exact hQU t ht
  have h1 := no_three hF hG hFn hGF hT (by omega) F0 G0 ha.1 hb.1 hp hab ha.2 hb.2
  have h2 := no_three hF hG hFn hGF hT (by omega) F0 G0 hc.1 hd.1 hp hcd hc.2 hd.2
  refine ⟨(Q p * D a b p * D c d p)⁻¹ • (Q * lin (cr a b) * lin (cr c d)),
    Submodule.smul_mem _ _ (M_cast (a := 2 + 1 + 1) (by norm_num)
      (mul_mem (mul_mem hQ (lin_mem _)) (lin_mem _))), ?_, ?_⟩
  · simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero hQp h1) h2)
  · intro t ht htp
    simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    by_cases htU : t ∈ U
    · rw [hQU t htU]; ring
    · have : t ∈ (T.erase p) \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨htp, ht⟩, htU⟩
      rw [e] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      have e1 : ∀ x y : V, lin (cr x y) x = 0 := fun x y => D_left x y
      have e2 : ∀ x y : V, lin (cr x y) y = 0 := fun x y => D_right x y
      rcases this with rfl | rfl | rfl | rfl <;> simp [e1, e2]

end

/-- a form that vanishes off a line is zero -/
lemma zero_off {d : ℕ} (hd : d < 100) {F : V → ℝ} (hF : F ∈ M d) {l : V} (hl : l ≠ 0)
    (h : ∀ v, lin l v ≠ 0 → F v = 0) : F = 0 := by
  obtain ⟨w, hw⟩ := lin_ne hl
  funext v
  have := zero_on_line hF w v ((Finset.Icc (1:ℕ) 100).image (fun k : ℕ => (1:ℝ) / ((|lin l v| + 1) * (k + 1))))
    (by
      rw [Finset.card_image_of_injective]
      · simpa using hd
      · intro a b hab
        have h1 : (|lin l v| + 1) ≠ 0 := by positivity
        have h2 : ((a:ℝ) + 1) ≠ 0 := by positivity
        have h3 : ((b:ℝ) + 1) ≠ 0 := by positivity
        field_simp at hab
        have : (a:ℝ) = b := by linarith
        exact_mod_cast this) (by
      intro t ht
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
      apply h
      rw [lin_add, lin_smul, hw]
      have hp : 0 < |lin l v| + 1 := by positivity
      have hk : (0:ℝ) < k + 1 := by positivity
      intro h2
      field_simp at h2
      have h3 := neg_abs_le (lin l v)
      nlinarith [abs_nonneg (lin l v), (Nat.cast_nonneg k : (0:ℝ) ≤ k)]) 0 1
  simpa using this

lemma lin_ext {l m : V} (h : ∀ v, lin l v = lin m v) : l = m := by
  funext i
  have := h (Pi.single i 1)
  fin_cases i <;> simpa [lin] using this

/-- the syzygies of two cubics -/
lemma no_syz {F G : V → ℝ} (hF : F ∈ M 3) (hG : G ∈ M 3) (hFn : NoLine F) (hGF : ∀ c : ℝ, G ≠ c • F)
    {l m : V} (h : ∀ v, lin l v * F v + lin m v * G v = 0) : l = 0 ∧ m = 0 := by
  by_cases hm : m = 0
  · refine ⟨?_, hm⟩
    by_contra hl
    subst hm
    refine hFn.ne_zero (zero_off (by norm_num) hF hl (fun v hv => ?_))
    have := h v
    have e : lin (0:V) v = 0 := by simp [lin]
    rw [e, zero_mul, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hv
  · exfalso
    by_cases hl : ∃ c : ℝ, l = c • m
    · obtain ⟨c, rfl⟩ := hl
      have hH : (c • F + G) ∈ M 3 := add_mem (Submodule.smul_mem _ _ hF) hG
      have := zero_off (by norm_num) hH hm (fun v hv => by
        have := h v
        have e : lin (c • m) v = c * lin m v := by simp [lin]; ring
        rw [e] at this
        have h1 : lin m v * (c * F v + G v) = 0 := by linarith
        simpa using (mul_eq_zero.mp h1).resolve_left hv)
      apply hGF (-c)
      funext v
      have := congrFun this v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      linarith
    · push Not at hl
      obtain ⟨v, hv, hFv⟩ := hFn m hm
      have lv : lin l v = 0 := by
        have := h v; rw [hv, zero_mul, add_zero] at this
        exact (mul_eq_zero.mp this).resolve_right hFv
      obtain ⟨w, hw⟩ := lin_ne hm
      obtain ⟨y, hy, hy'⟩ : ∃ y, lin m y = 0 ∧ lin l y ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hl (lin l w)
        apply lin_ext
        intro v
        have := hc (v - lin m v • w) (by rw [lin_sub, lin_smul, hw]; ring)
        rw [lin_sub, lin_smul] at this
        have e : lin (lin l w • m) v = lin l w * lin m v := by simp [lin]; ring
        rw [e]; linarith
      have := zero_on_line hF v y {1, 2, 3, 4} (by norm_num) (by
        intro t ht
        have t0 : t ≠ 0 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> norm_num
        have := h (v + t • y)
        rw [lin_add, lin_add, lin_smul, lin_smul, hv, hy, lv] at this
        have h1 : (t * lin l y) * F (v + t • y) = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero t0 hy')) 1 0
      apply hFv; simpa using this

/-- **Two cubics, the first without a line, meet in at most nine points.** -/
theorem cub_cub_le {F G : V → ℝ} (hF : F ∈ M 3) (hG : G ∈ M 3) (hFn : NoLine F)
    (hGF : ∀ c : ℝ, G ≠ c • F) {T : Finset V} (hT : Indep T) (F0 : ∀ t ∈ T, F t = 0)
    (G0 : ∀ t ∈ T, G t = 0) : T.card ≤ 9 := by
  classical
  by_contra hc
  push Not at hc
  obtain ⟨T, hU, h10⟩ := Finset.exists_subset_card_eq (show 10 ≤ T.card by omega)
  replace hT := hT.mono hU
  replace F0 := fun t ht => F0 t (hU ht)
  replace G0 := fun t ht => G0 t (hU ht)
  choose! q hq hq1 hq0 using fun p (hp : p ∈ T) => quartic hF hG hFn hGF hT F0 G0 h10 hp
  let E : M 4 →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun f i => f.1 i
      map_add' := fun f g => by funext i; simp
      map_smul' := fun c f => by funext i; simp }
  have surj : Function.Surjective E := by
    intro y
    refine ⟨∑ t : T, y t • ⟨q t, hq t t.2⟩, ?_⟩
    funext s
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single s]
    · show (y s • E ⟨q s, hq s s.2⟩) s = y s
      simp [E, hq1 s s.2]
    · intro b _ hb
      show (y b • E ⟨q b, hq b b.2⟩) s = 0
      have : q b s = 0 := hq0 b b.2 s s.2 (fun h => hb (Subtype.ext h.symm))
      simp [E, this]
    · intro h; exact absurd (Finset.mem_univ s) h
  have h1 := LinearMap.finrank_range_add_finrank_ker E
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, fr4] at h1
  have h2 : Module.finrank ℝ (T → ℝ) = 10 := by simp [h10]
  let S : (V × V) →ₗ[ℝ] LinearMap.ker E :=
    { toFun := fun x => ⟨⟨lin x.1 * F + lin x.2 * G, add_mem
          (M_cast (a := 1 + 3) (by norm_num) (mul_mem (lin_mem _) hF))
          (M_cast (a := 1 + 3) (by norm_num) (mul_mem (lin_mem _) hG))⟩, by
          rw [LinearMap.mem_ker]; funext t
          show lin x.1 t * F t + lin x.2 t * G t = 0
          rw [F0 t t.2, G0 t t.2]; ring⟩
      map_add' := fun x y => by
        apply Subtype.ext; apply Subtype.ext; funext v; simp [lin]; ring
      map_smul' := fun c x => by
        apply Subtype.ext; apply Subtype.ext; funext v; simp [lin]; ring }
  have inj : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).mpr ?_
    intro x hx
    have := no_syz hF hG hFn hGF (l := x.1) (m := x.2) (fun v => by
      have := congrArg (fun z : LinearMap.ker E => z.1.1 v) hx
      simpa [S] using this)
    exact Prod.ext this.1 this.2
  have h3 := LinearMap.finrank_le_finrank_of_injective inj
  have h4 : Module.finrank ℝ (V × V) = 6 := by simp
  omega

end DME
