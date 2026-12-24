import conjectures.planar_layout_area.Fall

/-! The fall of the potential: a stage with tiles, and a rectangle that is not split. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ cf L η c5 C1 θ K Λ : ℝ} {m J : ℕ}

/-- the tasks of all tiles are a partition -/
theorem tasks_part {B : Finset Dq} [Fintype (Tl l g B)] {bx : Tl l g B → Rct} (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx) {F : Tl l g B → Finset Rct} (hF : ∀ W, Tsk P R bx θ K Λ W (F W)) :
    Part R.cells (Finset.univ.biUnion F) ∧ ∀ q : Rct → ℝ, ∑ T ∈ Finset.univ.biUnion F, q T = ∑ W, ∑ T ∈ F W, q T := by
  have dj : ∀ W W' : Tl l g B, W ≠ W' → Disjoint (wt R bx W) (wt R bx W') := by
    intro W W' hne
    refine Finset.disjoint_left.2 fun x h h' => hne ?_
    exact Option.some.inj ((Finset.mem_filter.1 h).2.symm.trans (Finset.mem_filter.1 h').2)
  refine ⟨⟨?_, ?_, ?_⟩, fun q => Finset.sum_biUnion fun W _ W' _ hne => Part.fdisj (hF W).part (hF W').part (dj W W' hne)⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨T, hT, h1⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨W, _, h2⟩ := Finset.mem_biUnion.1 hT
      exact (Finset.mem_filter.1 ((hF W).part.sub h2 h1)).1
    · intro hx
      obtain ⟨W, hW⟩ := H.own_some S hx
      have h1 : x ∈ wt R bx W := Finset.mem_filter.2 ⟨hx, hW⟩
      rw [← (hF W).part.un] at h1
      obtain ⟨T, hT, h2⟩ := Finset.mem_biUnion.1 h1
      exact Finset.mem_biUnion.2 ⟨T, Finset.mem_biUnion.2 ⟨W, Finset.mem_univ _, hT⟩, h2⟩
  · intro T hT T' hT' hne
    obtain ⟨W, _, h1⟩ := Finset.mem_biUnion.1 hT
    obtain ⟨W', _, h2⟩ := Finset.mem_biUnion.1 hT'
    by_cases e : W = W'
    · subst e; exact (hF W).part.dj T h1 T' h2 hne
    · exact Finset.disjoint_of_subset_left ((hF W).part.sub h1) (Finset.disjoint_of_subset_right ((hF W').part.sub h2) (dj W W' e))
  · intro T hT
    obtain ⟨W, _, h1⟩ := Finset.mem_biUnion.1 hT
    exact (hF W).part.ne T h1

/-- **The fall at a stage.** -/
theorem fallB [Fintype (Tl l g (bad P R l cf L δ (C1 * P.X R.cells / l) J))] {bx : Tl l g (bad P R l cf L δ (C1 * P.X R.cells / l) J) → Rct} (S : Stg P R l g δ lam (C1 * P.X R.cells / l) ρ m (bad P R l cf L δ (C1 * P.X R.cells / l) J))
    (H : Bxs P R l g m (bad P R l cf L δ (C1 * P.X R.cells / l) J) Λ bx) {F : Tl l g (bad P R l cf L δ (C1 * P.X R.cells / l) J) → Finset Rct} (hF : ∀ W, Tsk P R bx θ K Λ W (F W))
    (hJ : Lev P R cf L J) (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2) (hη : 4 * θ * g = η) (d0 : 0 < δ) (d1 : δ ≤ 1) (hd : 100 * η ≤ δ) (hcf : 24 ≤ η ^ 2 * cf) (cf0 : 0 < cf) (hc : 16 * cf * η ^ 2 ≤ c5) (c50 : 0 < c5) (hL : 1 ≤ L) (hC1 : 9800 * g ^ 2 ≤ C1) (hn : c5 * L < P.n R.cells) (h8 : 8 ≤ P.n R.cells) :
    ∑ W, ∑ T ∈ F W, pot P c5 L T + δ ^ 2 * (1 / (9800 * g ^ 2)) / 19200 * wR P R L ≤ pot P c5 L R := by
  have hl := S.l0
  have hg := S.T.hg
  have η0 : 0 < η := by rw [← hη]; positivity
  obtain ⟨hp, hs⟩ := tasks_part S H hF
  rw [← hs]
  have hu : ∀ U ∈ bad P R l cf L δ (C1 * P.X R.cells / l) J, l ≤ η * U.sd l * R.wd ∧ l ≤ η * U.sd l * R.ht := fun U hU => bad_unit hl S.ok hL cf0 hJ η0 hcf (mem_bad.1 hU).1.1
  have hw := S.ok.wd_pos
  have hh := S.ok.ht_pos
  obtain ⟨V, hV, h1, h2, h3⟩ := cover S.T S.ok fun U hU => by
    have u0 := U.sd_pos hl
    have : η ≤ 1 := by linarith
    exact ⟨(hu U hU).1.trans (by gcongr), (hu U hU).2.trans (by gcongr)⟩
  have hsm : ∀ U ∈ V, Sml R l η (Finset.univ.biUnion F) U := by
    intro U hU
    have key : ∀ T ∈ mt R l (Finset.univ.biUnion F) U, T.wd * l ≤ η * U.sd l * R.wd ∧ T.ht * l ≤ η * U.sd l * R.ht := by
      intro T hT
      obtain ⟨hT1, x, hx, hxU⟩ := Finset.mem_filter.1 hT
      obtain ⟨W, _, hT2⟩ := Finset.mem_biUnion.1 hT1
      have h4 := H.wt_box S ((hF W).part.sub hT2 hx)
      obtain ⟨q, hq, h5⟩ := H.close S W h4
      have w0 := W.1.sd_pos hl
      obtain ⟨w1, w2⟩ := unit_le S.hm w0
      obtain ⟨a1, a2⟩ := W.mem S.T hq
      have h6 := h2 U hU q _ a1 hxU (by rw [a2]; linarith)
      rw [a2] at h6
      have h7 : 2 * θ * W.1.sd l ≤ η * U.sd l := by
        calc 2 * θ * W.1.sd l ≤ 2 * θ * (2 * g * U.sd l) := by gcongr
          _ = _ := by rw [← hη]; ring
      exact ⟨((hF W).smx T hT2).trans (by gcongr), ((hF W).smy T hT2).trans (by gcongr)⟩
    exact ⟨(mem_bad.1 (hV hU)).1.2, (hu U (hV hU)).1, (hu U (hV hU)).2, fun T hT => (key T hT).1, fun T hT => (key T hT).2⟩
  have hfc := few_c (P := P) (R := R) (C1 := C1) (V := V.filter fun U => ¬ Bd P R l cf L δ U) hl (fun U hU U' hU' => h1 U (Finset.mem_filter.1 hU).1 U' (Finset.mem_filter.1 hU').1) (lt_of_lt_of_le (by positivity) hC1) (fun U hU => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hU
    exact (mem_bad.1 (hV a)).2.resolve_left b)
  have hsum := Finset.sum_filter_add_sum_filter_not V (fun U => Bd P R l cf L δ U) fun U => (U.sd l / l) ^ 2
  have g0 : 0 < 9800 * g ^ 2 := by positivity
  have h4 : 1 / C1 ≤ 1 / (9800 * g ^ 2) := one_div_le_one_div_of_le g0 hC1
  have h5 : 2 * (1 / (9800 * g ^ 2)) ≤ ∑ U ∈ V, (U.sd l / l) ^ 2 := by
    have : 2 * (1 / (9800 * g ^ 2)) = 1 / (4900 * g ^ 2) := by field_simp; norm_num
    rw [this, div_le_iff₀ (by positivity)]; linarith
  refine fall0 (V := V.filter fun U => Bd P R l cf L δ U) (fun U hU U' hU' => h1 U (Finset.mem_filter.1 hU).1 U' (Finset.mem_filter.1 hU').1) (fun U hU => hsm U (Finset.mem_filter.1 hU).1) S.ok hl hp η0.le d0 d1 hd hc c50 hL (fun U hU => (Finset.mem_filter.1 hU).2)
    (by positivity) (by rw [div_le_one g0]; nlinarith) (by linarith) hn h8 ?_
  intro T hT
  obtain ⟨W, _, hT2⟩ := Finset.mem_biUnion.1 hT
  have h9 : P.n T.cells ≤ P.n (wt R bx W) := P.n_mono ((hF W).part.sub hT2)
  refine h9.trans ?_
  have h10 := (H.wt_n S d0.le d1 W).2
  have w0 := W.1.sd_pos hl
  have w2 : W.1.sd l ≤ l / 2 := by
    unfold sd
    have : (2 : ℝ) ^ 1 ≤ 2 ^ W.1.j := pow_le_pow_right₀ (by norm_num) (S.tj W)
    rw [pow_one] at this
    exact div_le_div_of_nonneg_left hl.le (by norm_num) this
  have p1 : (230 : ℝ) / 2 ^ m ≤ 2 / 100 := by
    have : (2 : ℝ) ^ 14 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) S.hm
    rw [div_le_iff₀ (by positivity)]; linarith
  have p2 : (1 + 230 / (2 : ℝ) ^ m) ^ 2 * (1 + δ) ≤ (1 + 2 / 100) ^ 2 * (1 + 1) := by gcongr
  have p3 : W.1.sd l ^ 2 ≤ (l / 2) ^ 2 := by gcongr
  have p4 : (1 + 230 / (2 : ℝ) ^ m) ^ 2 * (1 + δ) * W.1.sd l ^ 2 ≤ (1 + 2 / 100) ^ 2 * (1 + 1) * (l / 2) ^ 2 := by gcongr
  have p5 : 0 < lam ^ 2 := by have := S.hlam; positivity
  have ll := S.ll
  refine le_of_mul_le_mul_left ?_ p5
  have := P.n_nonneg R.cells
  have : 0 ≤ lam ^ 2 * P.n R.cells := by positivity
  nlinarith

/-- the fall when one bad square is almost as large as the chip -/
theorem fallA {F : Finset Rct} {U : Dq} (hF : Part R.cells F) (hR : R.Ok) (hl : 0 < l) (hg : 1 ≤ g) (hJ : Lev P R cf L J) (hU : U ∈ bad P R l cf L δ (C1 * P.X R.cells / l) J) (hUg : l ≤ g * U.sd l) (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2) (hη : θ * g = η)
    (sm : ∀ T ∈ F, T.wd ≤ θ * R.wd ∧ T.ht ≤ θ * R.ht) (d0 : 0 < δ) (d1 : δ ≤ 1) (hd : 100 * η ≤ δ) (hcf : 24 ≤ η ^ 2 * cf) (cf0 : 0 < cf) (hc : 16 * cf * η ^ 2 ≤ c5) (c50 : 0 < c5) (hL : 1 ≤ L) (hC1 : 9800 * g ^ 2 ≤ C1) (hn : c5 * L < P.n R.cells) (hn8 : 8 ≤ P.n R.cells) (hm : ∀ T ∈ F, P.n T.cells ≤ 2 / 3 * P.n R.cells) :
    ∑ T ∈ F, pot P c5 L T + δ ^ 2 * (1 / (9800 * g ^ 2)) / 19200 * wR P R L ≤ pot P c5 L R := by
  have η0 : 0 < η := by rw [← hη]; positivity
  have hu := bad_unit hl hR hL cf0 hJ η0 hcf (mem_bad.1 hU).1.1
  have hw := hR.wd_pos
  have hh := hR.ht_pos
  have u0 := U.sd_pos hl
  have h7 : θ * l ≤ η * U.sd l := by
    calc θ * l ≤ θ * (g * U.sd l) := by gcongr
      _ = _ := by rw [← hη]; ring
  have g0 : 0 < 9800 * g ^ 2 := by positivity
  have h8 : 1 / g ≤ U.sd l / l := by rw [div_le_div_iff₀ (by linarith) hl]; linarith
  have h9 : 1 / g ^ 2 ≤ (U.sd l / l) ^ 2 := by
    rw [← one_div_pow]; gcongr
  have h10 : 1 / (9800 * g ^ 2) ≤ 1 / g ^ 2 := one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg g])
  have bd : Bd P R l cf L δ U := by
    refine (mem_bad.1 hU).2.resolve_right fun hB => ?_
    have := few_c (P := P) (R := R) (C1 := C1) (V := {U}) hl (fun a ha b hb _ _ _ => by rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]) (lt_of_lt_of_le g0 hC1) (fun a ha => by rw [Finset.mem_singleton.1 ha]; exact hB)
    rw [Finset.sum_singleton] at this
    have h4 : 1 / C1 ≤ 1 / (9800 * g ^ 2) := one_div_le_one_div_of_le g0 hC1
    have h5 : 1 / (9800 * g ^ 2) = 1 / g ^ 2 / 9800 := by field_simp
    have h6 : 0 < 1 / g ^ 2 := by positivity
    linarith
  refine fall0 (V := {U}) (fun a ha b hb _ _ _ => by rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb]) (fun a ha => ?_) hR hl hF η0.le d0 d1 hd hc c50 hL (fun a ha => by rw [Finset.mem_singleton.1 ha]; exact bd)
    (by positivity) (by rw [div_le_one g0]; nlinarith) (by rw [Finset.sum_singleton]; linarith) hn hn8 hm
  · rw [Finset.mem_singleton.1 ha]
    refine ⟨(mem_bad.1 hU).1.2, hu.1, hu.2, fun T hT => ?_, fun T hT => ?_⟩
    · calc T.wd * l ≤ θ * R.wd * l := by have := (sm T (mt_sub hT)).1; gcongr
        _ = θ * l * R.wd := by ring
        _ ≤ _ := by gcongr
    · calc T.ht * l ≤ θ * R.ht * l := by have := (sm T (mt_sub hT)).2; gcongr
        _ = θ * l * R.ht := by ring
        _ ≤ _ := by gcongr

end PlanarLayout
