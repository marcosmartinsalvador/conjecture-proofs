import Mathlib

/-!
Three points `(t, t² + h)` in a thin strip along a parabola: `0 ≤ h ≤ δ`. The point `c` is far from
`a` and `b`. The number `G` below is the slope of `ca` minus the slope of `cb`.
-/

namespace AngRes

/-- The slope from `(tc, tc² + hc)` to `(t, t² + h)`, minus `tc`. -/
noncomputable def phi (t h tc hc : ℝ) : ℝ := t + (h - hc) / (t - tc)

/-- The difference of the slopes from `c` to `a` and to `b`. -/
noncomputable def G (ta ha tb hb tc hc : ℝ) : ℝ := phi ta ha tc hc - phi tb hb tc hc

section Far

variable {δ g : ℝ}

theorem abs_ge_ne {x : ℝ} (hg : 0 < g) (h : g ≤ |x|) : x ≠ 0 := by
  rintro rfl; rw [abs_zero] at h; linarith

/-- `phi` moves almost like `t`. -/
theorem phi_sub (hg : 0 < g) (hδ : 2 * δ ≤ g ^ 2) {t t' h tc hc : ℝ} (hh : |h - hc| ≤ δ)
    (h1 : g ≤ |t - tc|) (h2 : g ≤ |t' - tc|) :
    |phi t h tc hc - phi t' h tc hc - (t - t')| ≤ |t - t'| / 2 := by
  have n1 := abs_ge_ne hg h1
  have n2 := abs_ge_ne hg h2
  have e : phi t h tc hc - phi t' h tc hc - (t - t')
      = -((h - hc) * (t - t')) / ((t - tc) * (t' - tc)) := by
    unfold phi; field_simp; ring
  have h3 : g ^ 2 ≤ |t - tc| * |t' - tc| := by
    rw [sq]; exact mul_le_mul h1 h2 hg.le (abs_nonneg _)
  rw [e, abs_div, abs_neg, abs_mul, abs_mul, div_le_iff₀ (by positivity)]
  have h4 : |h - hc| * |t - t'| ≤ δ * |t - t'| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  have h5 : |t - t'| * (2 * δ) ≤ |t - t'| * (|t - tc| * |t' - tc|) :=
    mul_le_mul_of_nonneg_left (hδ.trans h3) (abs_nonneg _)
  linarith

theorem phi_lower (hg : 0 < g) (hδ : 2 * δ ≤ g ^ 2) {t t' h tc hc : ℝ} (hh : |h - hc| ≤ δ)
    (h1 : g ≤ |t - tc|) (h2 : g ≤ |t' - tc|) :
    |t - t'| ≤ 2 * |phi t h tc hc - phi t' h tc hc| := by
  have h3 := phi_sub hg hδ hh h1 h2
  have h4 := abs_sub_abs_le_abs_sub (t - t') (phi t h tc hc - phi t' h tc hc)
  rw [abs_sub_comm (t - t') _] at h4
  linarith

theorem phi_upper (hg : 0 < g) (hδ : 2 * δ ≤ g ^ 2) {t t' h tc hc : ℝ} (hh : |h - hc| ≤ δ)
    (h1 : g ≤ |t - tc|) (h2 : g ≤ |t' - tc|) :
    |phi t h tc hc - phi t' h tc hc| ≤ 3 / 2 * |t - t'| := by
  have h3 := phi_sub hg hδ hh h1 h2
  have h4 := abs_sub_abs_le_abs_sub (phi t h tc hc - phi t' h tc hc) (t - t')
  linarith

variable {ta ha tb hb tc hc : ℝ}

/-- If the slopes are close, so are `a` and `b`. -/
theorem close (hg : 0 < g) (hδ : 2 * δ ≤ g ^ 2) (hh : |hb - hc| ≤ δ)
    (h1 : g ≤ |ta - tc|) (h2 : g ≤ |tb - tc|) :
    |ta - tb| ≤ 2 * |G ta ha tb hb tc hc| + 2 * |ha - hb| / g := by
  have n1 := abs_ge_ne hg h1
  have h3 := phi_lower hg hδ hh h1 h2
  have e : phi ta hb tc hc - phi tb hb tc hc = G ta ha tb hb tc hc - (ha - hb) / (ta - tc) := by
    unfold G phi; field_simp; ring
  rw [e] at h3
  have h4 := abs_sub (G ta ha tb hb tc hc) ((ha - hb) / (ta - tc))
  have h5 : |(ha - hb) / (ta - tc)| ≤ |ha - hb| / g := by
    rw [abs_div]; exact div_le_div_of_nonneg_left (abs_nonneg _) hg h1
  have h6 : 2 * |ha - hb| / g = 2 * (|ha - hb| / g) := by ring
  rw [h6]; linarith

/-- How `G` changes when `c` moves sideways. -/
theorem move_eq {tc' : ℝ} (n1 : ta - tc ≠ 0) (n2 : tb - tc ≠ 0) (n3 : ta - tc' ≠ 0)
    (n4 : tb - tc' ≠ 0) :
    (G ta ha tb hb tc hc - G ta ha tb hb tc' hc) * ((ta - tc) * (ta - tc')) =
      (tc - tc') * ((ha - hb) - (hb - hc) * (ta - tb) *
        (1 / (tb - tc') + 1 / (tb - tc) + (ta - tb) / ((tb - tc) * (tb - tc')))) := by
  unfold G phi; field_simp; ring

theorem move_err (hg : 0 < g) {tc' : ℝ} (hh : |hb - hc| ≤ δ)
    (h2 : g ≤ |tb - tc|) (h4 : g ≤ |tb - tc'|) (he : |ta - tb| ≤ g) :
    |(hb - hc) * (ta - tb) *
        (1 / (tb - tc') + 1 / (tb - tc) + (ta - tb) / ((tb - tc) * (tb - tc')))|
      ≤ 3 * δ * |ta - tb| / g := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hh
  have a1 : |1 / (tb - tc')| ≤ 1 / g := by
    rw [abs_div, abs_one]; exact one_div_le_one_div_of_le hg h4
  have a2 : |1 / (tb - tc)| ≤ 1 / g := by
    rw [abs_div, abs_one]; exact one_div_le_one_div_of_le hg h2
  have a3 : |(ta - tb) / ((tb - tc) * (tb - tc'))| ≤ 1 / g := by
    rw [abs_div, abs_mul]
    have : g * g ≤ |tb - tc| * |tb - tc'| := mul_le_mul h2 h4 hg.le (abs_nonneg _)
    calc |ta - tb| / (|tb - tc| * |tb - tc'|) ≤ g / (g * g) :=
          div_le_div₀ hg.le he (by positivity) this
      _ = 1 / g := by field_simp
  have a4 := abs_add_le (1 / (tb - tc') + 1 / (tb - tc)) ((ta - tb) / ((tb - tc) * (tb - tc')))
  have a5 := abs_add_le (1 / (tb - tc')) (1 / (tb - tc))
  have a6 : |1 / (tb - tc') + 1 / (tb - tc) + (ta - tb) / ((tb - tc) * (tb - tc'))| ≤ 3 / g := by
    have : 3 / g = 1 / g + 1 / g + 1 / g := by ring
    rw [this]; linarith
  rw [abs_mul, abs_mul]
  calc _ ≤ δ * |ta - tb| * (3 / g) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) a6 (abs_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- Moving `c` sideways changes `G` at a rate of at least half the height difference. -/
theorem move_lower (hg : 0 < g) (hg1 : g ≤ 1) (hδ : 24 * δ ≤ g ^ 2) {tc' : ℝ}
    (hh : |hb - hc| ≤ δ) (hab : |ha - hb| ≤ δ)
    (h1 : g ≤ |ta - tc|) (h2 : g ≤ |tb - tc|) (h3 : g ≤ |ta - tc'|) (h4 : g ≤ |tb - tc'|)
    (k1 : |ta - tc| ≤ 1) (k3 : |ta - tc'| ≤ 1)
    (hG : |G ta ha tb hb tc hc| ≤ |ha - hb|) :
    |tc - tc'| * |ha - hb| ≤ 2 * |G ta ha tb hb tc hc - G ta ha tb hb tc' hc| := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hh
  have hH := abs_nonneg (ha - hb)
  have c1 := close (ha := ha) hg (by linarith) hh h1 h2
  have c2 : |ta - tb| ≤ 4 * |ha - hb| / g := by
    have : |ha - hb| ≤ |ha - hb| / g := by
      rw [le_div_iff₀ hg]; nlinarith
    have e : 4 * |ha - hb| / g = 2 * (|ha - hb| / g) + 2 * |ha - hb| / g := by ring
    rw [e]; linarith
  have he : |ta - tb| ≤ g := by
    refine c2.trans ?_
    rw [div_le_iff₀ hg, ← sq]; linarith
  have c3 := move_err (ta := ta) hg hh h2 h4 he
  have c4 : 3 * δ * |ta - tb| / g ≤ |ha - hb| / 2 := by
    rw [div_le_iff₀ hg]
    have : 3 * δ * |ta - tb| ≤ 3 * δ * (4 * |ha - hb| / g) :=
      mul_le_mul_of_nonneg_left c2 (by positivity)
    refine this.trans ?_
    have e : 3 * δ * (4 * |ha - hb| / g) = 12 * δ * |ha - hb| / g := by ring
    rw [e, div_le_iff₀ hg]
    nlinarith
  have e := move_eq (ha := ha) (hb := hb) (hc := hc) (abs_ge_ne hg h1) (abs_ge_ne hg h2)
    (abs_ge_ne hg h3) (abs_ge_ne hg h4)
  have e' := congrArg abs e
  rw [abs_mul, abs_mul, abs_mul] at e'
  have c5 := abs_sub_abs_le_abs_sub (ha - hb) ((hb - hc) * (ta - tb) *
        (1 / (tb - tc') + 1 / (tb - tc) + (ta - tb) / ((tb - tc) * (tb - tc'))))
  have c6 : |tc - tc'| * (|ha - hb| / 2) ≤ |tc - tc'| * |(ha - hb) - (hb - hc) * (ta - tb) *
        (1 / (tb - tc') + 1 / (tb - tc) + (ta - tb) / ((tb - tc) * (tb - tc')))| :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  rw [← e'] at c6
  have c7 : |ta - tc| * |ta - tc'| ≤ 1 := by
    nlinarith [abs_nonneg (ta - tc), abs_nonneg (ta - tc')]
  have c8 : |G ta ha tb hb tc hc - G ta ha tb hb tc' hc| * (|ta - tc| * |ta - tc'|) ≤
      |G ta ha tb hb tc hc - G ta ha tb hb tc' hc| * 1 :=
    mul_le_mul_of_nonneg_left c7 (abs_nonneg _)
  linarith

/-- Moving `c` sideways changes `G` very little when `a` and `b` are close. -/
theorem move_upper (hg : 0 < g) {tc' : ℝ}
    (hh : |hb - hc| ≤ δ) (hab : |ha - hb| ≤ δ)
    (h1 : g ≤ |ta - tc|) (h2 : g ≤ |tb - tc|) (h3 : g ≤ |ta - tc'|) (h4 : g ≤ |tb - tc'|)
    (he : |ta - tb| ≤ g) :
    |G ta ha tb hb tc hc - G ta ha tb hb tc' hc| ≤ 4 * δ * |tc - tc'| / g ^ 2 := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hh
  have c3 := move_err (ta := ta) hg hh h2 h4 he
  have c4 : 3 * δ * |ta - tb| / g ≤ 3 * δ := by
    rw [div_le_iff₀ hg]; exact mul_le_mul_of_nonneg_left he (by positivity)
  have e := move_eq (ha := ha) (hb := hb) (hc := hc) (abs_ge_ne hg h1) (abs_ge_ne hg h2)
    (abs_ge_ne hg h3) (abs_ge_ne hg h4)
  have e' := congrArg abs e
  rw [abs_mul, abs_mul, abs_mul] at e'
  have c5 := abs_sub (ha - hb) ((hb - hc) * (ta - tb) *
        (1 / (tb - tc') + 1 / (tb - tc) + (ta - tb) / ((tb - tc) * (tb - tc'))))
  have c6 : |tc - tc'| * |(ha - hb) - (hb - hc) * (ta - tb) *
        (1 / (tb - tc') + 1 / (tb - tc) + (ta - tb) / ((tb - tc) * (tb - tc')))| ≤
      |tc - tc'| * (4 * δ) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  rw [← e'] at c6
  have c7 : g ^ 2 ≤ |ta - tc| * |ta - tc'| := by
    rw [sq]; exact mul_le_mul h1 h3 hg.le (abs_nonneg _)
  have c8 := mul_le_mul_of_nonneg_left c7
    (abs_nonneg (G ta ha tb hb tc hc - G ta ha tb hb tc' hc))
  rw [le_div_iff₀ (by positivity)]
  linarith

end Far

/-- Twice the signed area of the triangle. -/
def area (ta ha tb hb tc hc : ℝ) : ℝ :=
  (tb - ta) * (tc - ta) * (tc - tb) + (tb - ta) * (hc - ha) - (tc - ta) * (hb - ha)

/-- An upper bound for the distance of two points of the strip. -/
def len (ta ha tb hb : ℝ) : ℝ := |ta - tb| + |(ta ^ 2 + ha) - (tb ^ 2 + hb)|

/-- The triangle is not flat, and all three of its angles are at least `θ` (see `Angle.lean`). -/
def Good (θ ta ha tb hb tc hc : ℝ) : Prop :=
  area ta ha tb hb tc hc ≠ 0 ∧
  θ * (len ta ha tb hb * len ta ha tc hc) ≤ |area ta ha tb hb tc hc| ∧
  θ * (len ta ha tb hb * len tb hb tc hc) ≤ |area ta ha tb hb tc hc| ∧
  θ * (len ta ha tc hc * len tb hb tc hc) ≤ |area ta ha tb hb tc hc|

theorem len_nonneg (ta ha tb hb : ℝ) : 0 ≤ len ta ha tb hb := by unfold len; positivity

theorem len_le {ta ha tb hb δ : ℝ} (h1 : |ta + tb| ≤ 2) (h2 : |ha - hb| ≤ δ) :
    len ta ha tb hb ≤ 3 * |ta - tb| + δ := by
  unfold len
  have e : (ta ^ 2 + ha) - (tb ^ 2 + hb) = (ta - tb) * (ta + tb) + (ha - hb) := by ring
  have h3 := abs_add_le ((ta - tb) * (ta + tb)) (ha - hb)
  rw [abs_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (ta - tb))
  rw [e]; linarith

theorem area_eq {ta ha tb hb tc hc : ℝ} (n1 : ta - tc ≠ 0) (n2 : tb - tc ≠ 0) :
    |area ta ha tb hb tc hc| = |ta - tc| * |tb - tc| * |G ta ha tb hb tc hc| := by
  have e : area ta ha tb hb tc hc = -((ta - tc) * (tb - tc) * G ta ha tb hb tc hc) := by
    unfold area G phi; field_simp; ring
  rw [e, abs_neg, abs_mul, abs_mul]

/-- One far point: the triangle is good as soon as the two slopes from it differ by `16 θ`. -/
theorem far_good {δ g θ ta ha tb hb tc hc : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hδ : 24 * δ ≤ g ^ 2) (hθ : 0 < θ) (hθg : 48 * θ ≤ g)
    (s1 : |ta + tb| ≤ 2) (s2 : |ta + tc| ≤ 2) (s3 : |tb + tc| ≤ 2)
    (d1 : |ha - hb| ≤ δ) (d2 : |ha - hc| ≤ δ) (d3 : |hb - hc| ≤ δ)
    (h1 : g ≤ |ta - tc|) (h2 : g ≤ |tb - tc|) (hG : 16 * θ ≤ |G ta ha tb hb tc hc|) :
    Good θ ta ha tb hb tc hc := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans d1
  have hδg : δ ≤ g := by nlinarith
  have n1 := abs_ge_ne hg h1
  have n2 := abs_ge_ne hg h2
  have hA : 0 < |ta - tc| := abs_pos.2 n1
  have hB : 0 < |tb - tc| := abs_pos.2 n2
  have hGpos : 0 < |G ta ha tb hb tc hc| := by linarith
  have ea := area_eq (ha := ha) (hb := hb) (hc := hc) n1 n2
  have l1 := len_le s1 d1
  have l2 : len ta ha tc hc ≤ 4 * |ta - tc| := by linarith [len_le s2 d2]
  have l3 : len tb hb tc hc ≤ 4 * |tb - tc| := by linarith [len_le s3 d3]
  -- the short side
  have key : 4 * θ * len ta ha tb hb ≤ g * |G ta ha tb hb tc hc| := by
    have c1 := close (ha := ha) hg (by linarith) d3 h1 h2
    have c2 : 2 * |ha - hb| / g ≤ 2 * δ / g := by
      apply div_le_div_of_nonneg_right _ hg.le; linarith
    rcases le_total (6 * δ) (g * |ta - tb|) with h | h
    · have c3 : 2 * δ / g ≤ |ta - tb| / 3 := by
        rw [div_le_iff₀ hg]; linarith
      have c4 : |ta - tb| ≤ 3 * |G ta ha tb hb tc hc| := by linarith
      have c5 : δ ≤ |ta - tb| := by
        by_contra hcon
        push Not at hcon
        nlinarith [abs_nonneg (ta - tb)]
      have c6 : len ta ha tb hb ≤ 4 * |ta - tb| := by linarith
      calc 4 * θ * len ta ha tb hb ≤ 4 * θ * (4 * |ta - tb|) :=
            mul_le_mul_of_nonneg_left c6 (by positivity)
        _ ≤ 4 * θ * (4 * (3 * |G ta ha tb hb tc hc|)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity); linarith
        _ = 48 * θ * |G ta ha tb hb tc hc| := by ring
        _ ≤ g * |G ta ha tb hb tc hc| := mul_le_mul_of_nonneg_right hθg hGpos.le
    · have c3 : g * len ta ha tb hb ≤ 19 * δ := by
        have : g * len ta ha tb hb ≤ g * (3 * |ta - tb| + δ) := mul_le_mul_of_nonneg_left l1 hg.le
        nlinarith
      have c4 : g * (4 * θ * len ta ha tb hb) ≤ g * (g * |G ta ha tb hb tc hc|) := by
        calc g * (4 * θ * len ta ha tb hb) = 4 * θ * (g * len ta ha tb hb) := by ring
          _ ≤ 4 * θ * (19 * δ) := mul_le_mul_of_nonneg_left c3 (by positivity)
          _ ≤ g ^ 2 * (16 * θ) := by nlinarith
          _ ≤ g ^ 2 * |G ta ha tb hb tc hc| := mul_le_mul_of_nonneg_left hG (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_left c4 hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← abs_pos, ea]; positivity
  · rw [ea]
    calc θ * (len ta ha tb hb * len ta ha tc hc)
        ≤ θ * (len ta ha tb hb * (4 * |ta - tc|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l2 (len_nonneg _ _ _ _)) hθ.le
      _ = |ta - tc| * (4 * θ * len ta ha tb hb) := by ring
      _ ≤ |ta - tc| * (g * |G ta ha tb hb tc hc|) := mul_le_mul_of_nonneg_left key hA.le
      _ ≤ |ta - tc| * (|tb - tc| * |G ta ha tb hb tc hc|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hGpos.le) hA.le
      _ = _ := by ring
  · rw [ea]
    calc θ * (len ta ha tb hb * len tb hb tc hc)
        ≤ θ * (len ta ha tb hb * (4 * |tb - tc|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l3 (len_nonneg _ _ _ _)) hθ.le
      _ = |tb - tc| * (4 * θ * len ta ha tb hb) := by ring
      _ ≤ |tb - tc| * (g * |G ta ha tb hb tc hc|) := mul_le_mul_of_nonneg_left key hB.le
      _ ≤ |tb - tc| * (|ta - tc| * |G ta ha tb hb tc hc|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hGpos.le) hB.le
      _ = _ := by ring
  · rw [ea]
    calc θ * (len ta ha tc hc * len tb hb tc hc)
        ≤ θ * ((4 * |ta - tc|) * (4 * |tb - tc|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul l2 l3 (len_nonneg _ _ _ _) (by positivity)) hθ.le
      _ = |ta - tc| * |tb - tc| * (16 * θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)

/-- Three near points: if the area is not tiny at the start, the triangle stays good while each
point moves sideways by at most `ρ`. Here `T` bounds the three horizontal distances. -/
theorem near_good {δ ρ θ T ta ha tb hb tc hc ta' tb' tc' : ℝ} (hρ : 0 < ρ) (hδ1 : δ ≤ 1)
    (hθ : 0 < θ) (hθρ : 72 * θ ≤ ρ) (hT : ρ ≤ T)
    (t1 : |tb - ta| ≤ T) (t2 : |tc - ta| ≤ T) (t3 : |tc - tb| ≤ T)
    (s1 : |ta' + tb'| ≤ 2) (s2 : |ta' + tc'| ≤ 2) (s3 : |tb' + tc'| ≤ 2)
    (d1 : |ha - hb| ≤ δ) (d2 : |ha - hc| ≤ δ) (d3 : |hb - hc| ≤ δ)
    (m1 : |(tb' - ta') - (tb - ta)| ≤ ρ) (m2 : |(tc' - ta') - (tc - ta)| ≤ ρ)
    (m3 : |(tc' - tb') - (tc - tb)| ≤ ρ)
    (hD : 8 * ρ * T ^ 2 + 3 * ρ * δ ≤ |area ta ha tb hb tc hc|) :
    Good θ ta' ha tb' hb tc' hc := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans d1
  have hT0 : 0 < T := hρ.trans_le hT
  -- the area hardly changes
  have hch : |area ta' ha tb' hb tc' hc - area ta ha tb hb tc hc| ≤ 7 * ρ * T ^ 2 + 2 * ρ * δ := by
    set x := tb - ta
    set z := tc - ta
    set y := tc - tb
    set x' := tb' - ta'
    set z' := tc' - ta'
    set y' := tc' - tb'
    have e : area ta' ha tb' hb tc' hc - area ta ha tb hb tc hc =
        ((x' - x) * (z' * y') + x * ((z' - z) * y') + x * (z * (y' - y)))
        + ((x' - x) * (hc - ha) - (z' - z) * (hb - ha)) := by
      simp only [area, x, y, z, x', y', z']; ring
    have hy' : |y'| ≤ 2 * T := by
      have : y' = y + (y' - y) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    have hz' : |z'| ≤ 2 * T := by
      have : z' = z + (z' - z) := by ring
      rw [this]; exact (abs_add_le _ _).trans (by linarith)
    have b1 : |(x' - x) * (z' * y')| ≤ ρ * ((2 * T) * (2 * T)) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul m1 (mul_le_mul hz' hy' (abs_nonneg _) (by positivity)) (by positivity) hρ.le
    have b2 : |x * ((z' - z) * y')| ≤ T * (ρ * (2 * T)) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul t1 (mul_le_mul m2 hy' (abs_nonneg _) hρ.le) (by positivity) hT0.le
    have b3 : |x * (z * (y' - y))| ≤ T * (T * ρ) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul t1 (mul_le_mul t2 m3 (abs_nonneg _) hT0.le) (by positivity) hT0.le
    have b4 : |(x' - x) * (hc - ha)| ≤ ρ * δ := by
      rw [abs_mul, abs_sub_comm hc ha]
      exact mul_le_mul m1 d2 (abs_nonneg _) hρ.le
    have b5 : |(z' - z) * (hb - ha)| ≤ ρ * δ := by
      rw [abs_mul, abs_sub_comm hb ha]
      exact mul_le_mul m2 d1 (abs_nonneg _) hρ.le
    rw [e]
    have a1 := abs_add_le ((x' - x) * (z' * y') + x * ((z' - z) * y') + x * (z * (y' - y)))
      ((x' - x) * (hc - ha) - (z' - z) * (hb - ha))
    have a2 := abs_add_le ((x' - x) * (z' * y') + x * ((z' - z) * y')) (x * (z * (y' - y)))
    have a3 := abs_add_le ((x' - x) * (z' * y')) (x * ((z' - z) * y'))
    have a4 := abs_sub ((x' - x) * (hc - ha)) ((z' - z) * (hb - ha))
    nlinarith
  have hD' : ρ * T ^ 2 + ρ * δ ≤ |area ta' ha tb' hb tc' hc| := by
    have := abs_sub_abs_le_abs_sub (area ta ha tb hb tc hc) (area ta' ha tb' hb tc' hc)
    rw [abs_sub_comm] at hch
    linarith
  have hpos : 0 < ρ * T ^ 2 + ρ * δ := by positivity
  have L : ∀ {u hu v hv : ℝ}, |u + v| ≤ 2 → |hu - hv| ≤ δ → |u - v| ≤ 2 * T →
      len u hu v hv ≤ 6 * T + δ := by
    intro u hu v hv a1 a2 a3
    linarith [len_le a1 a2]
  have big : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x ≤ 6 * T + δ → y ≤ 6 * T + δ →
      θ * (x * y) ≤ |area ta' ha tb' hb tc' hc| := by
    intro x y hx hy hx' hy'
    refine le_trans ?_ hD'
    have a1 : x * y ≤ (6 * T + δ) * (6 * T + δ) := mul_le_mul hx' hy' hy (by positivity)
    have a2 : (6 * T + δ) * (6 * T + δ) ≤ 72 * T ^ 2 + 72 * δ := by
      nlinarith [sq_nonneg (6 * T - δ)]
    calc θ * (x * y) ≤ θ * (72 * T ^ 2 + 72 * δ) := mul_le_mul_of_nonneg_left (a1.trans a2) hθ.le
      _ = 72 * θ * (T ^ 2 + δ) := by ring
      _ ≤ ρ * (T ^ 2 + δ) := mul_le_mul_of_nonneg_right hθρ (by positivity)
      _ = _ := by ring
  have u1 : |ta' - tb'| ≤ 2 * T := by
    have e : ta' - tb' = -((tb - ta) + ((tb' - ta') - (tb - ta))) := by ring
    rw [e, abs_neg]; exact (abs_add_le _ _).trans (by linarith)
  have u2 : |ta' - tc'| ≤ 2 * T := by
    have e : ta' - tc' = -((tc - ta) + ((tc' - ta') - (tc - ta))) := by ring
    rw [e, abs_neg]; exact (abs_add_le _ _).trans (by linarith)
  have u3 : |tb' - tc'| ≤ 2 * T := by
    have e : tb' - tc' = -((tc - tb) + ((tc' - tb') - (tc - tb))) := by ring
    rw [e, abs_neg]; exact (abs_add_le _ _).trans (by linarith)
  have l1 := L s1 d1 u1
  have l2 := L s2 d2 u2
  have l3 := L s3 d3 u3
  refine ⟨?_, big (len_nonneg _ _ _ _) (len_nonneg _ _ _ _) l1 l2,
    big (len_nonneg _ _ _ _) (len_nonneg _ _ _ _) l1 l3,
    big (len_nonneg _ _ _ _) (len_nonneg _ _ _ _) l2 l3⟩
  rw [← abs_pos]; exact hpos.trans_le hD'

end AngRes
