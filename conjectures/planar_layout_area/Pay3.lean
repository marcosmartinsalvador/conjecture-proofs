import conjectures.planar_layout_area.Pay2

/-! One bad square pays its share. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l η : ℝ} {F : Finset Rct} {U : Dq}

/-- a set of tasks with too much weight -/
theorem dens {ι : Type*} {F : Finset ι} {A s : ι → ℝ} {ρ q A0 : ℝ} (hA : ∀ i ∈ F, 0 < A i) (hρ : 0 ≤ ρ) (hq : 0 ≤ q) (hA0 : 0 < A0) (h1 : ∑ i ∈ F, A i ≤ 11 / 10 * q * A0) (h2 : 2 * (ρ * A0) * q ≤ ∑ i ∈ F, s i) :
    1 / 2 * q * (ρ ^ 2 * A0) ≤ ∑ i ∈ F, A i * (s i / A i - ρ) ^ 2 := by
  -- (x-ρ)^2 ≥ 2 t (x - ρ) - t^2 with t = 9/11 ρ
  have key : ∀ i ∈ F, 18 / 11 * ρ * s i - (18 / 11 * ρ ^ 2 + 81 / 121 * ρ ^ 2) * A i ≤ A i * (s i / A i - ρ) ^ 2 := by
    intro i hi
    have a0 := hA i hi
    have e : s i = A i * (s i / A i) := by field_simp
    obtain ⟨x, hx⟩ : ∃ x, x = s i / A i := ⟨_, rfl⟩
    rw [← hx] at e ⊢
    rw [e]
    nlinarith [mul_nonneg a0.le (sq_nonneg (x - ρ - 9 / 11 * ρ))]
  have h3 := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  have h4 : 18 / 11 * ρ * (2 * (ρ * A0) * q) ≤ 18 / 11 * ρ * ∑ i ∈ F, s i := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : (18 / 11 * ρ ^ 2 + 81 / 121 * ρ ^ 2) * ∑ i ∈ F, A i ≤ (18 / 11 * ρ ^ 2 + 81 / 121 * ρ ^ 2) * (11 / 10 * q * A0) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h6 : 0 ≤ q * (ρ ^ 2 * A0) := by positivity
  nlinarith

/-- small squares: either finished tasks or uneven tasks -/
theorem fin_pay {ι : Type*} {F : Finset ι} {α r : ι → ℝ} {q : ℝ} {p : ι → Prop} (h0 : ∀ i ∈ F, 0 ≤ α i) (hr : ∀ i ∈ F, 0 ≤ r i) (hq : 0 ≤ q) (h1 : 3 / 4 * q ≤ ∑ i ∈ F, α i) (h2 : ∀ i ∈ F, ¬ p i → 16 ≤ r i ^ 2) :
    1 / 16 * q ≤ 1 / 2 * ∑ i ∈ F, α i * (1 - r i) ^ 2 ∨ 1 / 16 * q ≤ ∑ i ∈ F.filter p, α i * r i ^ 2 := by
  by_contra hh
  push_neg at hh
  obtain ⟨h3, h4⟩ := hh
  have e1 := Finset.sum_filter_add_sum_filter_not F p (fun i => α i * (1 - r i) ^ 2)
  have e2 := Finset.sum_filter_add_sum_filter_not F p α
  have a1 : ∑ i ∈ F.filter (fun i => ¬ p i), α i * 9 ≤ ∑ i ∈ F.filter (fun i => ¬ p i), α i * (1 - r i) ^ 2 := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi, hp⟩ := Finset.mem_filter.1 hi
    refine mul_le_mul_of_nonneg_left ?_ (h0 i hi)
    have b1 := h2 i hi hp
    have b2 := hr i hi
    have : 4 ≤ r i := by nlinarith
    nlinarith
  have a2 : ∑ i ∈ F.filter p, (1 / 2 * α i - 2 * (α i * r i ^ 2)) ≤ ∑ i ∈ F.filter p, α i * (1 - r i) ^ 2 := by
    refine Finset.sum_le_sum fun i hi => ?_
    obtain ⟨hi, hp⟩ := Finset.mem_filter.1 hi
    have b1 := h0 i hi
    have b2 : 0 ≤ α i * (3 * (r i - 1 / 3) ^ 2 + 1 / 6) := by positivity
    nlinarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at a2
  rw [← Finset.sum_mul] at a1
  have a3 : 0 ≤ ∑ i ∈ F.filter (fun i => ¬ p i), α i := Finset.sum_nonneg fun i hi => h0 i (Finset.mem_filter.1 hi).1
  linarith

/-- a bad square: too heavy, too uneven, or finished -/
def Bd (P : Pic G C0) (R : Rct) (l cf L δ : ℝ) (U : Dq) : Prop :=
  2 * P.s R.cells * (U.sd l / l) ^ 2 ≤ P.s (nc R l U) ∨ δ * (U.sd l / l) ^ 2 * P.n R.cells ≤ |P.n (nc R l U) - (U.sd l / l) ^ 2 * P.n R.cells| ∨ P.n R.cells * (U.sd l / l) ^ 2 ≤ cf * L

theorem small_num {η δ : ℝ} (h0 : 0 ≤ η) (hd : 100 * η ≤ δ) (h1 : δ ≤ 1) : (1 + η) ^ 2 * (1 + 2 * η) ^ 2 ≤ 1 + δ / 10 ∧ 1 - δ / 4 ≤ (1 - 4 * η) ^ 2 * (1 - 2 * η) ^ 2 ∧ 3 / 4 ≤ (1 - 2 * η) ^ 2 := by
  have e1 : η ≤ 1 / 100 := by linarith
  have e2 : η ^ 2 ≤ 1 / 100 * η := by nlinarith
  have e3 : 0 ≤ η ^ 2 := by positivity
  have e4 : η ^ 3 ≤ 1 / 100 * η ^ 2 := by nlinarith
  have e5 : 0 ≤ η ^ 3 := by positivity
  have e6 : η ^ 4 ≤ 1 / 100 * η ^ 3 := by nlinarith
  have e7 : 0 ≤ η ^ 4 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have : (1 + η) ^ 2 * (1 + 2 * η) ^ 2 = 1 + 6 * η + 13 * η ^ 2 + 12 * η ^ 3 + 4 * η ^ 4 := by ring
    rw [this]; linarith
  · have : (1 - 4 * η) ^ 2 * (1 - 2 * η) ^ 2 = 1 - 12 * η + 52 * η ^ 2 - 96 * η ^ 3 + 64 * η ^ 4 := by ring
    rw [this]; linarith
  · nlinarith

/-- the relative density of a task -/
def rd (P : Pic G C0) (R S : Rct) : ℝ := √(P.n S.cells / S.ar) / √(P.n R.cells / R.ar)

theorem rd_nonneg {S : Rct} : 0 ≤ rd P R S := by unfold rd; positivity
theorem rd_sq {S : Rct} (hS : 0 < S.ar) (hR : 0 < R.ar) (hn : 0 < P.n R.cells) : S.ar / R.ar * rd P R S ^ 2 = P.n S.cells / P.n R.cells := by
  unfold rd
  rw [div_pow, Real.sq_sqrt (div_nonneg (P.n_nonneg _) hS.le), Real.sq_sqrt (by positivity)]
  field_simp

theorem Sml.ar_le (D : Sml R l η F U) (hR : R.Ok) (hl : 0 < l) (hF : Part R.cells F) {S : Rct} (hS : S ∈ mt R l F U) : S.ar ≤ η ^ 2 * (U.sd l / l) ^ 2 * R.ar := by
  have w1 := D.w S hS
  have w2 := D.h S hS
  obtain ⟨p1, p2⟩ := Rct.side_pos (hF.ne S (mt_sub hS))
  have w3 : (S.wd * l) * (S.ht * l) ≤ (η * U.sd l * R.wd) * (η * U.sd l * R.ht) := mul_le_mul w1 w2 (by positivity) ((by positivity : 0 ≤ S.wd * l).trans w1)
  have e : η ^ 2 * (U.sd l / l) ^ 2 * R.ar = (η * U.sd l * R.wd) * (η * U.sd l * R.ht) / l ^ 2 := by
    rw [div_pow]; unfold Rct.ar; ring
  rw [e, le_div_iff₀ (by positivity)]
  unfold Rct.ar; linarith

theorem Sml.big {cf L c5 : ℝ} (D : Sml R l η F U) (hR : R.Ok) (hl : 0 < l) (hF : Part R.cells F) (hn : 0 < P.n R.cells) (hc : 16 * cf * η ^ 2 ≤ c5) (hL : 0 < L) (h : P.n R.cells * (U.sd l / l) ^ 2 ≤ cf * L) :
    ∀ S ∈ mt R l F U, ¬ P.n S.cells ≤ c5 * L → 16 ≤ rd P R S ^ 2 := by
  intro S hS h1
  have hA : 0 < R.ar := by linarith [hR.ar_pos]
  have a0 : 0 < S.ar := by linarith [Rct.ar_pos' (hF.ne S (mt_sub hS))]
  have e1 := rd_sq (P := P) a0 hA hn
  have e2 : S.ar / R.ar ≤ η ^ 2 * (U.sd l / l) ^ 2 := by
    rw [div_le_iff₀ hA]; exact D.ar_le hR hl hF hS
  have e3 : 16 * (η ^ 2 * (U.sd l / l) ^ 2) ≤ P.n S.cells / P.n R.cells := by
    rw [le_div_iff₀ hn]
    have b1 : 16 * η ^ 2 * (P.n R.cells * (U.sd l / l) ^ 2) ≤ 16 * η ^ 2 * (cf * L) := mul_le_mul_of_nonneg_left h (by positivity)
    have b2 : 16 * cf * η ^ 2 * L ≤ c5 * L := mul_le_mul_of_nonneg_right hc hL.le
    linarith [not_le.1 h1]
  have a1 : 0 < S.ar / R.ar := div_pos a0 hA
  by_contra h4
  have h6 : S.ar / R.ar * rd P R S ^ 2 < S.ar / R.ar * 16 := mul_lt_mul_of_pos_left (not_le.1 h4) a1
  linarith

/-- **One bad square pays.** -/
theorem one {cf L δ c5 : ℝ} (D : Sml R l η F U) (hR : R.Ok) (hl : 0 < l) (hF : Part R.cells F) (hn : 0 < P.n R.cells) (h0 : 0 ≤ η) (d0 : 0 < δ) (d1 : δ ≤ 1) (hd : 100 * η ≤ δ) (hc : 16 * cf * η ^ 2 ≤ c5) (hL : 0 < L) (hB : Bd P R l cf L δ U) :
    δ ^ 2 / 400 * (U.sd l / l) ^ 2 * (P.s R.cells ^ 2 / R.ar) ≤ ∑ S ∈ mt R l F U, S.ar * (P.s S.cells / S.ar - P.s R.cells / R.ar) ^ 2 ∨
    δ ^ 2 / 400 * (U.sd l / l) ^ 2 ≤ 1 / 2 * ∑ S ∈ mt R l F U, S.ar / R.ar * (1 - rd P R S) ^ 2 ∨
    δ ^ 2 / 400 * (U.sd l / l) ^ 2 * P.n R.cells ≤ ∑ S ∈ (mt R l F U).filter (fun S => P.n S.cells ≤ c5 * L), P.n S.cells := by
  have hA : 0 < R.ar := by linarith [hR.ar_pos]
  have hs := sd_pos hl U
  obtain ⟨n1, n2, n3⟩ := small_num h0 hd d1
  have u1 := D.up hR hl hF h0
  have u2 := D.lo hR hl hF (by linarith)
  have u3 := D.li hR hl hF h0 (by linarith)
  obtain ⟨q, hq⟩ : ∃ q, q = (U.sd l / l) ^ 2 := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  unfold Bd at hB
  rw [← hq] at u1 u2 u3 hB ⊢
  have d2 : δ ^ 2 ≤ 1 := by nlinarith
  have hS : ∀ S ∈ mt R l F U, 0 < S.ar := fun S hS => by linarith [Rct.ar_pos' (hF.ne S (mt_sub hS))]
  have v1 : ∑ S ∈ mt R l F U, S.ar ≤ (1 + δ / 10) * q * R.ar := u1.trans (by gcongr)
  have v2 : 3 / 4 * q * R.ar ≤ ∑ S ∈ mt R l F U, S.ar := le_trans (by gcongr) u2
  have v3 : (1 - δ / 4) * q * R.ar ≤ ∑ S ∈ ii R l F U, S.ar := le_trans (by gcongr) u3
  rcases hB with h | h | h
  · left
    have h1 : P.s (nc R l U) ≤ ∑ S ∈ mt R l F U, P.s S.cells := mt_sum hF fun x => P.w0 x
    have h2 := dens (F := mt R l F U) (A := Rct.ar) (s := fun S => P.s S.cells) (ρ := P.s R.cells / R.ar) (q := q) (A0 := R.ar) hS (div_nonneg (P.s_nonneg _) hA.le) q0.le hA
      (v1.trans (by have : 0 < q * R.ar := by positivity
                    nlinarith)) (by rw [div_mul_cancel₀ _ hA.ne']; exact h.trans h1)
    refine le_trans ?_ h2
    have e : (P.s R.cells / R.ar) ^ 2 * R.ar = P.s R.cells ^ 2 / R.ar := by field_simp
    rw [e]
    have : 0 ≤ q * (P.s R.cells ^ 2 / R.ar) := by positivity
    nlinarith
  · right; left
    have sub := ii_sub (l := l) (U := U) hF
    have nn : ∀ F' ⊆ mt R l F U, δ / 2 * q ≤ |∑ S ∈ F', S.ar / R.ar * (1 - rd P R S ^ 2)| → δ ^ 2 / 400 * q ≤ 1 / 2 * ∑ S ∈ mt R l F U, S.ar / R.ar * (1 - rd P R S) ^ 2 := by
      intro F' hF' h3
      have h4 := dev (F := F') (A := fun S => S.ar / R.ar) (r := fun S => rd P R S) (q := q) (δ := δ) (x := 0) (fun S hS' => (div_pos (hS S (hF' hS')) hA).le) (fun S _ => rd_nonneg) d0 d1 q0.le ?_ h3
      · have h5 : ∑ S ∈ F', S.ar / R.ar * (1 - rd P R S) ^ 2 ≤ ∑ S ∈ mt R l F U, S.ar / R.ar * (1 - rd P R S) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hF' fun S hS' _ => mul_nonneg (div_pos (hS S hS') hA).le (sq_nonneg _)
        have : 0 ≤ δ ^ 2 * q := by positivity
        linarith
      · rw [← Finset.sum_div, div_le_iff₀ hA]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hF' fun S hS' _ => (hS S hS').le).trans (v1.trans ?_)
        have : 0 < q * R.ar := by positivity
        nlinarith
    have ex : ∀ F' ⊆ mt R l F U, ∑ S ∈ F', S.ar / R.ar * (1 - rd P R S ^ 2) = (∑ S ∈ F', S.ar) / R.ar - (∑ S ∈ F', P.n S.cells) / P.n R.cells := by
      intro F' hF'
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S hS' => by rw [← rd_sq (hS S (hF' hS')) hA hn]; ring
    have dq : 0 < δ * q := by positivity
    rcases le_abs.1 h with h' | h'
    · refine nn _ (Finset.Subset.refl _) ?_
      have h1 : P.n (nc R l U) ≤ ∑ S ∈ mt R l F U, P.n S.cells := mt_sum hF fun x => P.m_nonneg x
      have h2 : (1 + δ) * q ≤ (∑ S ∈ mt R l F U, P.n S.cells) / P.n R.cells := by rw [le_div_iff₀ hn]; linarith
      have h3 : (∑ S ∈ mt R l F U, S.ar) / R.ar ≤ (1 + δ / 10) * q := by rw [div_le_iff₀ hA]; exact v1
      rw [ex _ (Finset.Subset.refl _)]
      refine le_abs.2 (Or.inr ?_)
      linarith
    · refine nn _ sub ?_
      have h1 : ∑ S ∈ ii R l F U, P.n S.cells ≤ P.n (nc R l U) := ii_sum hF fun x => P.m_nonneg x
      have h2 : (∑ S ∈ ii R l F U, P.n S.cells) / P.n R.cells ≤ (1 - δ) * q := by rw [div_le_iff₀ hn]; linarith
      have h3 : (1 - δ / 4) * q ≤ (∑ S ∈ ii R l F U, S.ar) / R.ar := by rw [le_div_iff₀ hA]; exact v3
      rw [ex _ sub]
      refine le_abs.2 (Or.inl ?_)
      linarith
  · right
    have big := D.big hR hl hF hn hc hL (by rw [← hq]; exact h)
    have h1 := fin_pay (F := mt R l F U) (α := fun S => S.ar / R.ar) (r := fun S => rd P R S) (q := q) (p := fun S => P.n S.cells ≤ c5 * L) (fun S hS' => (div_pos (hS S hS') hA).le) (fun S _ => rd_nonneg) q0.le
      (by rw [← Finset.sum_div, le_div_iff₀ hA]; exact v2) big
    have dq : δ ^ 2 / 400 * q ≤ 1 / 16 * q := by nlinarith
    refine h1.imp (fun h2 => dq.trans h2) fun h2 => ?_
    have e : ∑ S ∈ (mt R l F U).filter (fun S => P.n S.cells ≤ c5 * L), S.ar / R.ar * rd P R S ^ 2 = (∑ S ∈ (mt R l F U).filter (fun S => P.n S.cells ≤ c5 * L), P.n S.cells) / P.n R.cells := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun S hS' => rd_sq (hS S (Finset.mem_filter.1 hS').1) hA hn
    rw [e, le_div_iff₀ hn] at h2
    exact (mul_le_mul_of_nonneg_right dq hn.le).trans h2

end PlanarLayout
