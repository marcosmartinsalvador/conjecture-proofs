import conjectures.planar_layout_area.Pay3

/-! **The payment lemma**: disjoint bad squares that fill a fixed share of the chip make the potential fall. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l η : ℝ} {F : Finset Rct}

/-- in one direction, one of the two ends lies in the interval -/
theorem end1 {a b x X s : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : b < a + s) (h4 : X ≤ x ∧ x < X + s) : (X ≤ a ∧ a < X + s) ∨ (X ≤ b ∧ b < X + s) := by
  by_cases h : X ≤ a
  · exact Or.inl ⟨h, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith [not_le.1 h]⟩

/-- the corners of a rectangle -/
def crn (S : Rct) (t : Bool × Bool) : Cell := (if t.1 then S.x0 else S.x1 - 1, if t.2 then S.y0 else S.y1 - 1)

theorem crn_mem {S : Rct} (h : S.x0 < S.x1 ∧ S.y0 < S.y1) (t : Bool × Bool) : crn S t ∈ S.cells := by
  rw [Rct.mem_cells]; unfold crn
  constructor <;> dsimp only <;> split_ifs <;> omega

/-- a task near a square has a corner in it -/
theorem Sml.crn {U : Dq} (D : Sml R l η F U) (hR : R.Ok) (hl : 0 < l) (hF : Part R.cells F) (h1 : η ≤ 1) {S : Rct} (hS : S ∈ mt R l F U) : ∃ t, U.Mem l (pos R l (crn S t)) := by
  obtain ⟨hS', x, hx, h2⟩ := Finset.mem_filter.1 hS
  have hn := hF.ne S hS'
  have hx' := Rct.mem_cells.1 hx
  have hs := sd_pos hl U
  have e1 : η * U.sd l ≤ U.sd l := by nlinarith
  have a1 := D.near hR hl hS (crn_mem hn (false, false)) (crn_mem hn (true, true))
  have b1 : ps l R.x0 R.x1 S.x0 ≤ ps l R.x0 R.x1 x.1 := (ps_le hl hR.hx).2 hx'.1.1
  have b2 : ps l R.x0 R.x1 x.1 ≤ ps l R.x0 R.x1 (S.x1 - 1) := (ps_le hl hR.hx).2 (by omega)
  have b3 : ps l R.y0 R.y1 S.y0 ≤ ps l R.y0 R.y1 x.2 := (ps_le hl hR.hy).2 hx'.2.1
  have b4 : ps l R.y0 R.y1 x.2 ≤ ps l R.y0 R.y1 (S.y1 - 1) := (ps_le hl hR.hy).2 (by omega)
  have c1 : ps l R.x0 R.x1 (S.x1 - 1) < ps l R.x0 R.x1 S.x0 + U.sd l := by
    have : ps l R.x0 R.x1 (S.x1 - 1) < ps l R.x0 R.x1 S.x0 + η * U.sd l := a1.1
    linarith
  have c2 : ps l R.y0 R.y1 (S.y1 - 1) < ps l R.y0 R.y1 S.y0 + U.sd l := by
    have : ps l R.y0 R.y1 (S.y1 - 1) < ps l R.y0 R.y1 S.y0 + η * U.sd l := a1.2
    linarith
  rcases end1 b1 b2 c1 h2.1 with d1 | d1 <;> rcases end1 b3 b4 c2 h2.2 with d2 | d2
  · exact ⟨(true, true), d1, d2⟩
  · exact ⟨(true, false), d1, d2⟩
  · exact ⟨(false, true), d1, d2⟩
  · exact ⟨(false, false), d1, d2⟩

/-- a family of squares without common points -/
def Dj (l : ℝ) (V : Finset Dq) : Prop := ∀ U ∈ V, ∀ U' ∈ V, ∀ p, U.Mem l p → U'.Mem l p → U = U'

/-- a task meets at most four of them -/
theorem four {V : Finset Dq} (hV : Dj l V) (D : ∀ U ∈ V, Sml R l η F U) (hR : R.Ok) (hl : 0 < l) (hF : Part R.cells F) (h1 : η ≤ 1) (S : Rct) : (V.filter fun U => S ∈ mt R l F U).card ≤ 4 := by
  have key : ∀ U ∈ V.filter (fun U => S ∈ mt R l F U), ∃ t : Bool × Bool, U.Mem l (pos R l (crn S t)) := fun U hU => (D U (Finset.mem_filter.1 hU).1).crn hR hl hF h1 (Finset.mem_filter.1 hU).2
  choose! t ht using key
  have : (V.filter fun U => S ∈ mt R l F U).card ≤ (Finset.univ : Finset (Bool × Bool)).card := by
    refine Finset.card_le_card_of_injOn t (fun U _ => Finset.mem_univ _) fun U hU U' hU' e => ?_
    have h2 := ht U hU
    have h3 := ht U' hU'
    rw [← e] at h3
    exact hV U (Finset.mem_filter.1 hU).1 U' (Finset.mem_filter.1 hU').1 _ h2 h3
  simpa using this

theorem mult {V : Finset Dq} (hV : Dj l V) (D : ∀ U ∈ V, Sml R l η F U) (hR : R.Ok) (hl : 0 < l) (hF : Part R.cells F) (h1 : η ≤ 1) {V' : Finset Dq} (hV' : V' ⊆ V) {φ : Rct → ℝ} (h0 : ∀ S ∈ F, 0 ≤ φ S) :
    ∑ U ∈ V', ∑ S ∈ mt R l F U, φ S ≤ 4 * ∑ S ∈ F, φ S := by
  have e : ∀ U ∈ V', ∑ S ∈ mt R l F U, φ S = ∑ S ∈ F, if S ∈ mt R l F U then φ S else 0 := by
    intro U _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext S; rw [Finset.mem_filter]; exact ⟨fun h => ⟨mt_sub h, h⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl e, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h0 S hS)
  exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ hV')).trans (four hV D hR hl hF h1 S)

/-- **The payment lemma.** -/
theorem pay {cf L δ c5 β : ℝ} {V : Finset Dq} (hV : Dj l V) (D : ∀ U ∈ V, Sml R l η F U) (hR : R.Ok) (hl : 0 < l) (hF : Part R.cells F) (hn : 0 < P.n R.cells) (h0 : 0 ≤ η) (d0 : 0 < δ) (d1 : δ ≤ 1) (hd : 100 * η ≤ δ) (hc : 16 * cf * η ^ 2 ≤ c5) (hL : 1 ≤ L)
    (hB : ∀ U ∈ V, Bd P R l cf L δ U) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hs : β ≤ ∑ U ∈ V, (U.sd l / l) ^ 2) :
    δ ^ 2 * β / 19200 * (P.s R.cells * √(P.n R.cells / R.ar) + P.n R.cells / √L) ≤ √L / 2 * ∑ S ∈ F, S.ar * (P.s S.cells / S.ar - P.s R.cells / R.ar) ^ 2
      + P.s R.cells * √(P.n R.cells / R.ar) * (1 / 2 * ∑ S ∈ F, S.ar / R.ar * (1 - √(P.n S.cells / S.ar) / √(P.n R.cells / R.ar)) ^ 2) + P.n R.cells / (2 * √L)
      + ∑ S ∈ F.filter (fun S => P.n S.cells ≤ c5 * L), P.n S.cells := by
  have hA : 0 < R.ar := by linarith [hR.ar_pos]
  have hS : ∀ S ∈ F, 0 < S.ar := fun S hS => by linarith [Rct.ar_pos' (hF.ne S hS)]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ S ∈ F, S.ar * (P.s S.cells / S.ar - P.s R.cells / R.ar) ^ 2 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 1 / 2 * ∑ S ∈ F, S.ar / R.ar * (1 - rd P R S) ^ 2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ∑ S ∈ F.filter (fun S => P.n S.cells ≤ c5 * L), P.n S.cells := ⟨_, rfl⟩
  have q1 : ∀ S ∈ F, 0 ≤ S.ar * (P.s S.cells / S.ar - P.s R.cells / R.ar) ^ 2 := fun S h => mul_nonneg (hS S h).le (sq_nonneg _)
  have q2 : ∀ S ∈ F, 0 ≤ S.ar / R.ar * (1 - rd P R S) ^ 2 := fun S h => mul_nonneg (div_pos (hS S h) hA).le (sq_nonneg _)
  have q3 : ∀ S ∈ F, 0 ≤ if P.n S.cells ≤ c5 * L then P.n S.cells else 0 := fun S _ => by split_ifs; exacts [P.n_nonneg _, le_rfl]
  have Q0 : 0 ≤ Q := by rw [hQ]; exact Finset.sum_nonneg q1
  have ν0 : 0 ≤ ν := by rw [hν]; have := Finset.sum_nonneg q2; positivity
  have f0 : 0 ≤ f := by rw [hf]; exact Finset.sum_nonneg fun S _ => P.n_nonneg _
  have key := fun U hU => one (P := P) (c5 := c5) (D U hU) hR hl hF hn h0 d0 d1 hd hc (by linarith) (hB U hU)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = δ ^ 2 / 400 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ ≤ 1 := by rw [hκ]; nlinarith
  simp only [← hκ] at key
  have share : ∀ (p : Dq → Prop) (z : ℝ) (φ : Rct → ℝ), 0 ≤ z → (∀ S ∈ F, 0 ≤ φ S) → (∀ U ∈ V, p U → κ * (U.sd l / l) ^ 2 * z ≤ ∑ S ∈ mt R l F U, φ S) → κ * z * ∑ U ∈ V.filter p, (U.sd l / l) ^ 2 ≤ 4 * ∑ S ∈ F, φ S := by
    intro p z φ hz hφ h
    refine le_trans ?_ (mult hV D hR hl hF (by linarith) (Finset.filter_subset p V) hφ)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun U hU => ?_
    have := h U (Finset.mem_filter.1 hU).1 (Finset.mem_filter.1 hU).2
    linarith
  obtain ⟨p1, hp1⟩ : ∃ p1 : Dq → Prop, p1 = fun U => κ * (U.sd l / l) ^ 2 * (P.s R.cells ^ 2 / R.ar) ≤ ∑ S ∈ mt R l F U, S.ar * (P.s S.cells / S.ar - P.s R.cells / R.ar) ^ 2 := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2 : Dq → Prop, p2 = fun U => κ * (U.sd l / l) ^ 2 ≤ 1 / 2 * ∑ S ∈ mt R l F U, S.ar / R.ar * (1 - rd P R S) ^ 2 := ⟨_, rfl⟩
  obtain ⟨p3, hp3⟩ : ∃ p3 : Dq → Prop, p3 = fun U => κ * (U.sd l / l) ^ 2 * P.n R.cells ≤ ∑ S ∈ (mt R l F U).filter (fun S => P.n S.cells ≤ c5 * L), P.n S.cells := ⟨_, rfl⟩
  have s1 := share p1 (P.s R.cells ^ 2 / R.ar) _ (by positivity) q1 (fun U _ h => by rw [hp1] at h; exact h)
  have s2 := share p2 1 (fun S => 1 / 2 * (S.ar / R.ar * (1 - rd P R S) ^ 2)) (by norm_num) (fun S h => by have := q2 S h; linarith) (fun U _ h => by rw [hp2] at h; rw [← Finset.mul_sum]; linarith)
  have s3 := share p3 (P.n R.cells) _ hn.le q3 (fun U _ h => by rw [hp3] at h; rw [← Finset.sum_filter]; exact h)
  rw [← hQ] at s1
  rw [← Finset.mul_sum, ← hν] at s2
  rw [← Finset.sum_filter, ← hf] at s3
  have cov : ∑ U ∈ V, (U.sd l / l) ^ 2 ≤ ∑ U ∈ V.filter p1, (U.sd l / l) ^ 2 + (∑ U ∈ V.filter p2, (U.sd l / l) ^ 2 + ∑ U ∈ V.filter p3, (U.sd l / l) ^ 2) := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun U hU => ?_
    have e : 0 ≤ (U.sd l / l) ^ 2 := sq_nonneg _
    have k : p1 U ∨ p2 U ∨ p3 U := by rw [hp1, hp2, hp3]; exact key U hU
    rcases k with k | k | k
    · rw [if_pos k]; have : 0 ≤ if p2 U then (U.sd l / l) ^ 2 else 0 := by split_ifs <;> linarith
      have : 0 ≤ if p3 U then (U.sd l / l) ^ 2 else 0 := by split_ifs <;> linarith
      linarith
    · rw [if_pos k]; have : 0 ≤ if p1 U then (U.sd l / l) ^ 2 else 0 := by split_ifs <;> linarith
      have : 0 ≤ if p3 U then (U.sd l / l) ^ 2 else 0 := by split_ifs <;> linarith
      linarith
    · rw [if_pos k]; have : 0 ≤ if p1 U then (U.sd l / l) ^ 2 else 0 := by split_ifs <;> linarith
      have : 0 ≤ if p2 U then (U.sd l / l) ^ 2 else 0 := by split_ifs <;> linarith
      linarith
  have a1 : 0 ≤ P.s R.cells ^ 2 / R.ar := by positivity
  have sq : P.s R.cells ^ 2 ≤ R.ar * P.n R.cells := by rw [← Rct.card_cells hR]; exact P.sq_le _
  have rt : √(P.n R.cells / R.ar) ^ 2 = P.n R.cells / R.ar := Real.sq_sqrt (by positivity)
  have b0 : 0 ≤ P.s R.cells * √(P.n R.cells / R.ar) := mul_nonneg (P.s_nonneg _) (Real.sqrt_nonneg _)
  have fin := pays (L := L) (a2 := P.s R.cells ^ 2 / R.ar) (b := P.s R.cells * √(P.n R.cells / R.ar)) (n := P.n R.cells) (Q := Q) (ν := ν) (f := f) (β := κ * β / 12) hL hn.le b0 a1
    (by rw [mul_pow, rt]; exact le_of_eq (by ring)) (by
      refine abs_le_of_sq_le_sq' ?_ hn.le |>.2
      rw [mul_pow, rt, mul_div_assoc', div_le_iff₀ hA]
      nlinarith) (by positivity) (by nlinarith) Q0 ν0 f0 (by
      rcases le_or_gt (β / 3) (∑ U ∈ V.filter p1, (U.sd l / l) ^ 2) with h | h
      · left
        have := mul_le_mul_of_nonneg_left h (mul_nonneg κ0.le a1)
        linarith
      rcases le_or_gt (β / 3) (∑ U ∈ V.filter p2, (U.sd l / l) ^ 2) with h' | h'
      · right; left
        have := mul_le_mul_of_nonneg_left h' (mul_nonneg κ0.le zero_le_one)
        linarith
      · right; right
        have := mul_le_mul_of_nonneg_left (show β / 3 ≤ ∑ U ∈ V.filter p3, (U.sd l / l) ^ 2 by linarith) (mul_nonneg κ0.le hn.le)
        linarith)
  rw [hQ, hν, hf, hκ] at fin
  refine le_trans (le_of_eq (by ring)) fin

end PlanarLayout
