import conjectures.planar_layout_area.Pay4
import conjectures.planar_layout_area.Make
import conjectures.planar_layout_area.Tasks2

/-! The fall of the potential at a stage. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ cf L η c5 C1 : ℝ} {m J : ℕ}

theorem abs_pd {p q : ℝ × ℝ} {d : ℝ} (h : pd p q ≤ d) : (p.1 ≤ q.1 + d ∧ q.1 ≤ p.1 + d) ∧ p.2 ≤ q.2 + d ∧ q.2 ≤ p.2 + d := by
  have h1 := abs_le.1 ((le_max_left _ _).trans h)
  have h2 := abs_le.1 ((le_max_right _ _).trans h)
  exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, by linarith [h2.2], by linarith [h2.1]⟩

/-- a point of a square and the centre -/
theorem cen (hl : 0 < l) {U : Dq} {p : ℝ × ℝ} (h : U.Mem l p) : pd p (U.cx l, U.cy l) ≤ U.sd l / 2 := by
  have := U.sd_pos hl
  refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;> unfold cx cy <;> simp only <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

theorem pd_cen (U V : Dq) : pd (U.cx l, U.cy l) (V.cx l, V.cy l) = dc l U V := rfl

/-- **Disjoint bad squares that cover the chip when enlarged.** -/
theorem cover {B : Finset Dq} (T : Til l g B) (hR : R.Ok) (hu : ∀ U ∈ B, l ≤ 1 * U.sd l * R.wd ∧ l ≤ 1 * U.sd l * R.ht) :
    ∃ V ⊆ B, Dj l V ∧ (∀ U ∈ V, ∀ q q', In l q → U.Mem l q' → pd q q' ≤ (tl l g B q).sd l → (tl l g B q).sd l ≤ 2 * g * U.sd l) ∧ 1 ≤ 4900 * g ^ 2 * ∑ U ∈ V, (U.sd l / l) ^ 2 := by
  have hl := T.hl
  have hg := T.hg
  obtain ⟨B', hB'⟩ : ∃ B', B' = B.filter fun U => ∀ q q', In l q → U.Mem l q' → pd q q' ≤ (tl l g B q).sd l → (tl l g B q).sd l ≤ 2 * g * U.sd l := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = B'.filter fun U => ∀ U' ∈ B', ∀ p, U.Mem l p → U'.Mem l p → U.j ≤ U'.j := ⟨_, rfl⟩
  have V1 : ∀ U ∈ V, U ∈ B' ∧ ∀ U' ∈ B', ∀ p, U.Mem l p → U'.Mem l p → U.j ≤ U'.j := fun U h => by rw [hV] at h; exact Finset.mem_filter.1 h
  have B1 : ∀ U ∈ B', U ∈ B ∧ ∀ q q', In l q → U.Mem l q' → pd q q' ≤ (tl l g B q).sd l → (tl l g B q).sd l ≤ 2 * g * U.sd l := fun U h => by rw [hB'] at h; exact Finset.mem_filter.1 h
  -- every good square meets a chosen one that is not smaller
  have big : ∀ U ∈ B', ∃ U1 ∈ V, U.sd l ≤ U1.sd l ∧ ∃ p, U.Mem l p ∧ U1.Mem l p := by
    intro U hU
    have h0 := corner_mem hl U
    obtain ⟨U1, h1, h2⟩ := (B'.filter fun U' => U'.j ≤ U.j ∧ U'.Mem l (U.X l, U.Y l)).exists_min_image Dq.j ⟨U, Finset.mem_filter.2 ⟨hU, le_rfl, h0⟩⟩
    obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 h1
    refine ⟨U1, ?_, ?_, _, h0, a3⟩
    · rw [hV]
      refine Finset.mem_filter.2 ⟨a1, fun U' hU' p hp hp' => ?_⟩
      by_contra hh
      have hj := not_le.1 hh
      have b1 := at_anc (l := l) hl hj.le (p := p) (q := (U.X l, U.Y l)) (by rw [a3.at hl, hp.at hl])
      rw [hp'.at hl] at b1
      have b2 : U'.Mem l (U.X l, U.Y l) := (mem_iff hl (h0.nn hl).1 (h0.nn hl).2).2 b1
      have := h2 U' (Finset.mem_filter.2 ⟨hU', by omega, b2⟩)
      omega
    · unfold sd
      exact div_le_div_of_nonneg_left hl.le (by positivity) (pow_le_pow_right₀ (by norm_num) a2)
  refine ⟨V, fun U h => (B1 U (V1 U h).1).1, ?_, fun U h => (B1 U (V1 U h).1).2, ?_⟩
  · intro U hU U' hU' p hp hp'
    have e : U.j = U'.j := le_antisymm ((V1 U hU).2 U' (V1 U' hU').1 p hp hp') ((V1 U' hU').2 U (V1 U hU).1 p hp' hp)
    rw [← hp.at hl, ← hp'.at hl, e]
  · have sub : R.cells ⊆ V.biUnion fun U => wn R l (U.X l - 17 * g * U.sd l) (U.Y l - 17 * g * U.sd l) (35 * g * U.sd l) := by
      intro x hx
      have hx' := (pos_in hl hR).1 hx
      obtain ⟨U, hU, h1, h2⟩ := T.best hx'
      obtain ⟨U1, hU1, h3, p, h4, h5⟩ := big U (by rw [hB']; exact Finset.mem_filter.2 ⟨hU, h2⟩)
      have w0 := (tl l g B (pos R l x)).sd_pos hl
      have u0 := U.sd_pos hl
      have c1 := cen hl (T.tl_mem hx')
      have c2 := cen hl h4
      have c3 := pd_tri (pos R l x) ((tl l g B (pos R l x)).cx l, (tl l g B (pos R l x)).cy l) (U.cx l, U.cy l)
      have c4 := pd_tri (pos R l x) (U.cx l, U.cy l) p
      rw [pd_cen] at c3
      rw [pd_comm (U.cx l, U.cy l) p] at c4
      have c5 : pd (pos R l x) p ≤ 17 * g * U1.sd l := by
        have : U.sd l ≤ g * U.sd l := by nlinarith
        have : g * U.sd l ≤ g * U1.sd l := by gcongr
        linarith
      have c6 : U1.sd l ≤ g * U1.sd l := by nlinarith [U1.sd_pos hl]
      obtain ⟨⟨d1, d2⟩, d3, d4⟩ := abs_pd c5
      obtain ⟨⟨e1, e2⟩, e3, e4⟩ := h5
      exact Finset.mem_biUnion.2 ⟨U1, hU1, Finset.mem_filter.2 ⟨hx, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
    have h1 := (Finset.card_le_card sub).trans Finset.card_biUnion_le
    have h2 : (R.cells.card : ℝ) ≤ ∑ U ∈ V, ((wn R l (U.X l - 17 * g * U.sd l) (U.Y l - 17 * g * U.sd l) (35 * g * U.sd l)).card : ℝ) := by exact_mod_cast h1
    have A0 := hR.ar_pos
    have h3 : ∑ U ∈ V, ((wn R l (U.X l - 17 * g * U.sd l) (U.Y l - 17 * g * U.sd l) (35 * g * U.sd l)).card : ℝ) ≤ ∑ U ∈ V, 4900 * g ^ 2 * (U.sd l / l) ^ 2 * R.ar := by
      refine Finset.sum_le_sum fun U hU => ?_
      have u0 := U.sd_pos hl
      have h4 := hu U (B1 U (V1 U hU).1).1
      have c6 : U.sd l ≤ 35 * g * U.sd l := by nlinarith
      have := hR.wd_pos
      have := hR.ht_pos
      refine (wn_up (η := 1) hR hl (by positivity) zero_le_one (h4.1.trans (by gcongr)) (h4.2.trans (by gcongr))).trans (le_of_eq ?_)
      ring
    rw [Rct.card_cells hR] at h2
    rw [← Finset.sum_mul, ← Finset.mul_sum] at h3
    have h4 := h2.trans h3
    nlinarith

/-- all steps that leave the rectangle -/
theorem xb_sum (R : Rct) : ∑ x ∈ R.cells, xb P R x = P.X R.cells := by
  unfold xb Pic.X
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.1) (t := R.cells) fun t ht => (Finset.mem_filter.1 ht).2.1]
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨a, rfl, b⟩; exact ⟨⟨a, hx, b⟩, rfl⟩
  · rintro ⟨⟨a, _, b⟩, rfl⟩; exact ⟨a, rfl, b⟩

/-- squares with many steps out of `R` cover little -/
theorem few_c {V : Finset Dq} (hl : 0 < l) (hV : Dj l V) (hC : 0 < C1) (h : ∀ U ∈ V, Bc P R l (C1 * P.X R.cells / l) U) : ∑ U ∈ V, (U.sd l / l) ^ 2 ≤ 1 / C1 := by
  have h1 : ∑ U ∈ V, ((∑ x ∈ nc R l U, xb P R x : ℕ) : ℝ) ≤ P.X R.cells := by
    rw [← xb_sum R]
    have : ∑ U ∈ V, ∑ x ∈ nc R l U, xb P R x ≤ ∑ x ∈ R.cells, xb P R x := by
      rw [← Finset.sum_biUnion]
      · exact Finset.sum_le_sum_of_subset (Finset.biUnion_subset.2 fun U _ => Finset.filter_subset _ _)
      · intro U hU U' hU' hne
        refine Finset.disjoint_left.2 fun x h1 h2 => hne ?_
        exact hV U hU U' hU' _ (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    exact_mod_cast this
  have h2 : ∑ U ∈ V, C1 * P.X R.cells / l * U.sd l ≤ P.X R.cells := (Finset.sum_le_sum fun U hU => (h U hU).le).trans h1
  rcases V.eq_empty_or_nonempty with rfl | ⟨U0, hU0⟩
  · simp; positivity
  rcases (Nat.cast_nonneg (α := ℝ) (P.X R.cells)).eq_or_lt with h0 | h0
  · exfalso
    have a1 := h U0 hU0
    unfold Bc at a1
    rw [← h0] at a1 h1
    have a2 : ((∑ x ∈ nc R l U0, xb P R x : ℕ) : ℝ) ≤ ∑ U ∈ V, ((∑ x ∈ nc R l U, xb P R x : ℕ) : ℝ) := Finset.single_le_sum (f := fun U => ((∑ x ∈ nc R l U, xb P R x : ℕ) : ℝ)) (fun _ _ => Nat.cast_nonneg _) hU0
    simp only [mul_zero, zero_div, zero_mul] at a1
    linarith
  · have h3 : C1 * ∑ U ∈ V, U.sd l / l ≤ 1 := by
      have e : ∑ U ∈ V, C1 * P.X R.cells / l * U.sd l = P.X R.cells * (C1 * ∑ U ∈ V, U.sd l / l) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun U _ => by ring
      rw [e] at h2
      nlinarith
    rw [le_div_iff₀ hC]
    have h4 : ∑ U ∈ V, (U.sd l / l) ^ 2 ≤ ∑ U ∈ V, U.sd l / l := by
      refine Finset.sum_le_sum fun U _ => ?_
      have a1 := U.sd_pos hl
      have a2 : U.sd l / l ≤ 1 := by rw [div_le_one hl]; exact U.sd_le hl
      have a3 : 0 < U.sd l / l := by positivity
      nlinarith
    nlinarith

/-- what the fall is compared with -/
def wR (P : Pic G C0) (R : Rct) (L : ℝ) : ℝ := P.s R.cells * √(P.n R.cells / R.ar) + P.n R.cells / √L

/-- the potential of a rectangle -/
def pot (P : Pic G C0) (c5 L : ℝ) (S : Rct) : ℝ := pt c5 L S.ar (P.s S.cells) (P.n S.cells)

/-- the fall of the potential, from a set of bad squares -/
theorem fall0 {β : ℝ} {F : Finset Rct} {V : Finset Dq} (hV : Dj l V) (D : ∀ U ∈ V, Sml R l η F U) (hR : R.Ok) (hl : 0 < l) (hF : Part R.cells F) (h0 : 0 ≤ η) (d0 : 0 < δ) (d1 : δ ≤ 1) (hd : 100 * η ≤ δ) (hc : 16 * cf * η ^ 2 ≤ c5) (c50 : 0 < c5) (hL : 1 ≤ L)
    (hB : ∀ U ∈ V, Bd P R l cf L δ U) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hs : β ≤ ∑ U ∈ V, (U.sd l / l) ^ 2) (hn : c5 * L < P.n R.cells) (h8 : 8 ≤ P.n R.cells) (har : ∀ S ∈ F, P.n S.cells ≤ 2 / 3 * P.n R.cells) :
    ∑ S ∈ F, pot P c5 L S + δ ^ 2 * β / 19200 * wR P R L ≤ pot P c5 L R := by
  have n0 : 0 < P.n R.cells := lt_of_le_of_lt (by positivity) hn
  have h1 := pay (P := P) hV D hR hl hF n0 h0 d0 d1 hd hc hL hB hβ hβ' hs
  have sum : ∀ f : Cell → ℝ, ∑ S ∈ F, ∑ x ∈ S.cells, f x = ∑ x ∈ R.cells, f x := hF.sum
  have ea : ∑ S ∈ F, S.ar = R.ar := by
    have := sum fun _ => 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [← Rct.card_cells hR, ← this]
    exact Finset.sum_congr rfl fun S hS => (Rct.card_cells' (hF.ne S hS)).symm
  have h2 := pt_drop (F := F) (A' := Rct.ar) (s' := fun S => P.s S.cells) (n' := fun S => P.n S.cells) (c5 := c5) (L := L) (A := R.ar) (s := P.s R.cells) (n := P.n R.cells) hL hR.ar_pos (P.s_nonneg _) c50.le hn h8
    (fun S hS => Rct.ar_pos' (hF.ne S hS)) (fun S _ => P.s_nonneg _) (fun S hS => by rw [← Rct.card_cells' (hF.ne S hS)]; exact P.sq_le _) ea (sum P.w) (sum P.m) har
  unfold pot wR
  linarith

end PlanarLayout
