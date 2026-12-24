import conjectures.planar_layout_area.Core

/-! The fall of the potential when a rectangle is replaced by a train and small parts. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R Z : Rct} {p : Cell} {k : ℕ} {T S : ℕ → Rct} {F : Finset Rct} {L η nm : ℝ}

theorem Part.ar {T : Rct} (oT : T.Ok) {F : Finset Rct} (h : Part T.cells F) : ∑ Q ∈ F, Q.ar = T.ar := by
  have := h.sum fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  rw [← Rct.card_cells oT, ← this]
  exact Finset.sum_congr rfl fun S hS => (Rct.card_cells' (h.ne S hS)).symm

/-- a dense spot makes the sizes uneven -/
theorem uneven {A Ak n nk : ℝ} (hA : 0 < A) (hAk : 0 < Ak) (n0 : 0 < n) (h1 : 400 * Ak ≤ A) (h2 : n / 2 ≤ nk) : 1 / 5 ≤ 1 / 2 * (Ak / A * (1 - √(nk / Ak) / √(n / A)) ^ 2) := by
  obtain ⟨u, hu⟩ : ∃ u, u = √(Ak / A) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have u2 : u ^ 2 = Ak / A := by rw [hu]; exact Real.sq_sqrt (by positivity)
  have u3 : u ≤ 1 / 20 := by
    rw [hu]; refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hA]; linarith
  obtain ⟨v, hv⟩ : ∃ v, v = u * (√(nk / Ak) / √(n / A)) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have nk0 : 0 ≤ nk := by linarith
  have v2 : v ^ 2 = nk / n := by
    rw [hv, mul_pow, div_pow, u2, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
  have v3 : 7 / 10 ≤ v := by
    refine abs_le_of_sq_le_sq' ?_ v0 |>.2
    rw [v2, le_div_iff₀ n0]; linarith
  rw [← u2]
  have : u ^ 2 * (1 - √(nk / Ak) / √(n / A)) ^ 2 = (v - u) ^ 2 := by rw [hv]; ring
  rw [this]
  have : (65 / 100 : ℝ) ^ 2 ≤ (v - u) ^ 2 := by gcongr; linarith
  linarith

namespace Jp

variable (J : Jp P R Z p k T S F)
include J

/-- the parts of `R`: what is cut off, and the last rectangle -/
theorem main_fall (hL : 1 ≤ L) (hn : 0 < P.n R.cells) :
    ∑ t ∈ Finset.Ico 0 k, pf2 L (S t).ar (P.s (S t).cells) (P.n (S t).cells) + pf2 L (T k).ar (P.s (T k).cells) (P.n (T k).cells) + (√L / 2 * en P R T S 0 k + P.s R.cells * √(P.n R.cells / R.ar) * (1 / 2 * ((T k).ar / R.ar * (1 - √(P.n (T k).cells / (T k).ar) / √(P.n R.cells / R.ar)) ^ 2)))
      ≤ pf2 L R.ar (P.s R.cells) (P.n R.cells) + P.n R.cells / (2 * √L) := by
  have oR := J.ok
  have A1 := oR.ar_pos
  have ok : ∀ t < k, (S t).Ok := fun t ht => (J.H.cen t ht).ok2
  have okk := (J.H.ok k le_rfl).1
  let Q : ℕ → Rct := fun t => if t < k then S t else T k
  have Q1 : ∀ t < k, Q t = S t := fun t ht => if_pos ht
  have Q2 : Q k = T k := if_neg (lt_irrefl k)
  have oQ : ∀ t ∈ Finset.range (k + 1), (Q t).Ok := by
    intro t ht
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 ht) with h | rfl
    · rw [Q1 t h]; exact ok t h
    · rw [Q2]; exact okk
  have sm : ∀ f : Rct → ℝ, ∑ t ∈ Finset.range (k + 1), f (Q t) = ∑ t ∈ Finset.Ico 0 k, f (S t) + f (T k) := by
    intro f
    rw [Finset.sum_range_succ, Q2, Finset.range_eq_Ico]
    congr 1
    exact Finset.sum_congr rfl fun t ht => by rw [Q1 t (Finset.mem_Ico.1 ht).2]
  have ea : ∑ t ∈ Finset.range (k + 1), (Q t).ar = R.ar := by
    rw [sm]
    have := J.sum fun _ => 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [Rct.card_cells oR, Rct.card_cells okk] at this
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun t ht => (Rct.card_cells (ok t (Finset.mem_Ico.1 ht).2)).symm
  have d := pf2_drop (F := Finset.range (k + 1)) (A' := fun t => (Q t).ar) (s' := fun t => P.s (Q t).cells) (n' := fun t => P.n (Q t).cells) (A := R.ar) (s := P.s R.cells) (n := P.n R.cells) hL A1 (P.s_nonneg _) hn
    (fun t ht => (oQ t ht).ar_pos) (fun t _ => P.s_nonneg _) (fun t ht => by rw [← Rct.card_cells (oQ t ht)]; exact P.sq_le _) ea ((sm fun X => P.s X.cells).trans (J.sum P.w)) ((sm fun X => P.n X.cells).trans (J.sum P.m))
  rw [sm fun X => pf2 L X.ar (P.s X.cells) (P.n X.cells)] at d
  have e1 : ∑ t ∈ Finset.range (k + 1), (Q t).ar * (P.s (Q t).cells / (Q t).ar - P.s R.cells / R.ar) ^ 2 = en P R T S 0 k := by
    rw [sm fun X => X.ar * (P.s X.cells / X.ar - P.s R.cells / R.ar) ^ 2]
    have : ∀ X : Rct, X.Ok → X.ar * (P.s X.cells / X.ar - P.s R.cells / R.ar) ^ 2 = ex P R X ^ 2 / X.ar := by
      intro X hX
      have := hX.ar_pos
      have h0 : X.ar ≠ 0 := by linarith
      have : P.s X.cells / X.ar - P.s R.cells / R.ar = ex P R X / X.ar := by unfold ex dn; field_simp
      rw [this, div_pow]; field_simp
    unfold en
    rw [this _ okk]
    congr 1
    exact Finset.sum_congr rfl fun t ht => this _ (ok t (Finset.mem_Ico.1 ht).2)
  rw [e1] at d
  have e2 : (T k).ar / R.ar * (1 - √(P.n (T k).cells / (T k).ar) / √(P.n R.cells / R.ar)) ^ 2 ≤ ∑ t ∈ Finset.range (k + 1), (Q t).ar / R.ar * (1 - √(P.n (Q t).cells / (Q t).ar) / √(P.n R.cells / R.ar)) ^ 2 := by
    have := Finset.single_le_sum (f := fun t => (Q t).ar / R.ar * (1 - √(P.n (Q t).cells / (Q t).ar) / √(P.n R.cells / R.ar)) ^ 2) (s := Finset.range (k + 1)) (fun t ht => by have := (oQ t ht).ar_pos; positivity) (Finset.mem_range.2 (Nat.lt_succ_self k))
    simp only [Q2] at this
    exact this
  have s0 := P.s_nonneg R.cells
  have e3 : P.s R.cells * √(P.n R.cells / R.ar) * (1 / 2 * ((T k).ar / R.ar * (1 - √(P.n (T k).cells / (T k).ar) / √(P.n R.cells / R.ar)) ^ 2)) ≤ P.s R.cells * √(P.n R.cells / R.ar) * (1 / 2 * ∑ t ∈ Finset.range (k + 1), (Q t).ar / R.ar * (1 - √(P.n (Q t).cells / (Q t).ar) / √(P.n R.cells / R.ar)) ^ 2) := by gcongr
  linarith

/-- the energy is at most the size -/
theorem en_le : en P R T S 0 k ≤ P.n R.cells := by
  have oR := J.ok
  have A1 := oR.ar_pos
  have okk := (J.H.ok k le_rfl).1
  have hx : ∀ X : Rct, X.Ok → ex P R X ^ 2 / X.ar ≤ P.n X.cells - 2 * dn P R * P.s X.cells + dn P R ^ 2 * X.ar := by
    intro X oX
    have := oX.ar_pos
    have h1 : P.s X.cells ^ 2 / X.ar ≤ P.n X.cells := by
      rw [div_le_iff₀ (by linarith), ← Rct.card_cells oX, mul_comm]; exact P.sq_le _
    have h2 : ex P R X ^ 2 / X.ar = P.s X.cells ^ 2 / X.ar - 2 * dn P R * P.s X.cells + dn P R ^ 2 * X.ar := by unfold ex; field_simp; ring
    linarith
  have h1 : ∑ t ∈ Finset.Ico 0 k, ex P R (S t) ^ 2 / (S t).ar ≤ ∑ t ∈ Finset.Ico 0 k, (P.n (S t).cells - 2 * dn P R * P.s (S t).cells + dn P R ^ 2 * (S t).ar) :=
    Finset.sum_le_sum fun t ht => hx _ (J.H.cen t (Finset.mem_Ico.1 ht).2).ok2
  have h2 := hx _ okk
  have e1 := J.sum P.m
  have e2 := J.sum P.w
  have e3 := J.sum fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at e3
  rw [Rct.card_cells oR, Rct.card_cells okk, Finset.sum_congr rfl fun t ht => Rct.card_cells (J.H.cen t (Finset.mem_Ico.1 ht).2).ok2] at e3
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  change ∑ t ∈ Finset.Ico 0 k, P.n (S t).cells + P.n (T k).cells = P.n R.cells at e1
  change ∑ t ∈ Finset.Ico 0 k, P.s (S t).cells + P.s (T k).cells = P.s R.cells at e2
  have e4 : dn P R * R.ar = P.s R.cells := by unfold dn; field_simp
  have e5 : 0 ≤ dn P R ^ 2 * R.ar := by positivity
  have e6 : dn P R ^ 2 * R.ar = dn P R * P.s R.cells := by rw [← e4]; ring
  unfold en
  rw [← e2] at e6; rw [← e3] at e6 e5
  linarith

/-- what the jump may cost -/
theorem cost_le (hL : 1 ≤ L) (hm : P.n R.cells ≤ nm) : P.s R.cells * √(nm / R.ar) ≤ nm ∧ P.s R.cells * √(nm / R.ar) + √L * en P R T S 0 k + nm / √L ≤ 3 * √L * nm := by
  have n0 := P.n_nonneg R.cells
  have m0 : 0 ≤ nm := by linarith
  have r1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have oR := J.ok
  have A1 := oR.ar_pos
  have h1 := J.en_le
  have h2 : P.s R.cells * √(nm / R.ar) ≤ nm := by
    have hs : P.s R.cells ^ 2 ≤ R.ar * P.n R.cells := by rw [← Rct.card_cells oR]; exact P.sq_le _
    refine abs_le_of_sq_le_sq' ?_ m0 |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ (by linarith)]
    calc _ ≤ R.ar * P.n R.cells * nm := by gcongr
      _ ≤ R.ar * nm * nm := by gcongr
      _ = _ := by ring
  have h3 : √L * en P R T S 0 k ≤ √L * nm := by gcongr; linarith
  have h4 : nm / √L ≤ nm := div_le_self m0 r1
  have h5 : nm ≤ √L * nm := le_mul_of_one_le_left m0 r1
  exact ⟨h2, by linarith⟩

/-- the size of the train -/
theorem sz_tr (h0 : 0 ≤ η) (hL : 1 ≤ L) (hm : P.n R.cells ≤ nm) : (jtr P R k T S L η nm).sz P = ∑ t ∈ Finset.Ico 0 k, P.n (S t).cells + ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η nm).e t ∧ ∑ t ∈ Finset.Ico 0 k, (jtr P R k T S L η nm).e t ≤ 630 * η * nm := by
  refine ⟨Finset.sum_add_distrib, ?_⟩
  have m0 : 0 ≤ nm := (P.n_nonneg _).trans hm
  have r1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  obtain ⟨-, h2⟩ := J.e_sum (η := η) h0 hL m0
  obtain ⟨h3, -⟩ := J.cost_le hL hm
  have h4 := J.en_le
  refine le_of_mul_le_mul_left (h2.trans ?_) (by linarith : 0 < √L)
  have h5 : √L * en P R T S 0 k ≤ √L * nm := by gcongr; linarith
  have h6 : nm ≤ √L * nm := le_mul_of_one_le_left m0 r1
  have h7 : 21 * η * (6 * (P.s R.cells * √(nm / R.ar)) + 24 * (√L * en P R T S 0 k)) ≤ 21 * η * (6 * (√L * nm) + 24 * (√L * nm)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine h7.trans (le_of_eq ?_)
  ring

end Jp

end PlanarLayout
