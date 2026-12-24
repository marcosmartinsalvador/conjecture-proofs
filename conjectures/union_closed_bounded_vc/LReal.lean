import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Inequalities for one cell split into a half of mass `a` and a half of mass `b`. -/

namespace UCL.Loss
open Real

/-- mass of the cell times the root of the share of the smaller half -/
noncomputable def gg (a b : ℝ) : ℝ := √(min a b * (a + b))

/-- root of the share of the smaller half -/
noncomputable def sg (a b : ℝ) : ℝ := √(min a b / (a + b))

/-- the cost of going into the half of mass `a` -/
noncomputable def dd (a b : ℝ) : ℝ := 3 * b / gg a b

lemma gg_comm (a b : ℝ) : gg a b = gg b a := by unfold gg; rw [min_comm, add_comm]
lemma sg_comm (a b : ℝ) : sg a b = sg b a := by unfold sg; rw [min_comm, add_comm]
lemma gg_nonneg (a b : ℝ) : 0 ≤ gg a b := sqrt_nonneg _
lemma sg_nonneg (a b : ℝ) : 0 ≤ sg a b := sqrt_nonneg _

variable {a b : ℝ}

lemma dd_nonneg (hb : 0 ≤ b) : 0 ≤ dd a b := by
  have := gg_nonneg a b
  unfold dd; positivity

lemma gg_sq (ha : 0 ≤ a) (hb : 0 ≤ b) : gg a b ^ 2 = min a b * (a + b) :=
  sq_sqrt (mul_nonneg (le_min ha hb) (by linarith))

lemma gg_pos (ha : 0 < a) (hb : 0 < b) : 0 < gg a b := by
  unfold gg; have := lt_min ha hb; positivity

lemma sg_le_one (ha : 0 ≤ a) (hb : 0 ≤ b) : sg a b ≤ 1 := by
  unfold sg
  refine sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
  rw [one_pow]
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · rw [← h]; simp
  · rw [div_le_one h]
    have := min_le_left a b
    linarith

lemma gg_eq (ha : 0 ≤ a) (hb : 0 ≤ b) : gg a b = (a + b) * sg a b := by
  unfold gg sg
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h | h
  · rw [← h]; simp
  · have : min a b * (a + b) = (a + b) ^ 2 * (min a b / (a + b)) := by field_simp
    rw [this, sqrt_mul (by positivity), sqrt_sq h.le]

lemma sg_smul {r : ℝ} (hr : 0 < r) : sg (r * a) (r * b) = sg a b := by
  unfold sg
  rw [← mul_min_of_nonneg _ _ hr.le, ← mul_add, mul_div_mul_left _ _ hr.ne']

lemma sg_pos (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < sg a b) : 0 < a ∧ 0 < b := by
  constructor
  · rcases eq_or_lt_of_le ha with rfl | h'
    · simp [sg, hb] at h
    · exact h'
  · rcases eq_or_lt_of_le hb with rfl | h'
    · simp [sg, ha] at h
    · exact h'

/-- taking mass `p` out of the first half lowers `gg` by at most `p` times the cost -/
lemma gg_drop {p : ℝ} (hb : 0 ≤ b) (hp : 0 ≤ p) (hpa : p ≤ a) :
    gg a b - gg (a - p) b ≤ p * dd a b := by
  have ha : 0 ≤ a := hp.trans hpa
  have h1 := gg_nonneg a b
  have h2 := gg_nonneg (a - p) b
  have h3 : 0 ≤ p * dd a b := mul_nonneg hp (dd_nonneg hb)
  rcases eq_or_lt_of_le h1 with h | h
  · linarith
  rcases le_total (gg a b) (gg (a - p) b) with h4 | h4
  · linarith
  have e1 := gg_sq ha hb
  have e2 := gg_sq (sub_nonneg.2 hpa) hb
  have key : gg a b ^ 2 - gg (a - p) b ^ 2 ≤ 3 * p * b := by
    rw [e1, e2]
    have hq : 0 ≤ a - p := sub_nonneg.2 hpa
    rcases le_total a b with h5 | h5
    · rw [min_eq_left h5, min_eq_left (by linarith)]
      nlinarith [mul_nonneg hp hp, mul_nonneg hp (sub_nonneg.2 h5)]
    · rw [min_eq_right h5]
      rcases le_total (a - p) b with h6 | h6
      · rw [min_eq_left h6]
        nlinarith [mul_nonneg hb (sub_nonneg.2 h5), mul_nonneg hq (sub_nonneg.2 h6),
          mul_nonneg hb (sub_nonneg.2 h6), sq_nonneg (a - p - b)]
      · rw [min_eq_right h6]; nlinarith [mul_nonneg hp hb]
  have : p * dd a b = 3 * p * b / gg a b := by unfold dd; ring
  rw [this, le_div_iff₀ h]
  nlinarith [mul_nonneg h2 (sub_nonneg.2 h4)]

/-- the mean cost of a split -/
lemma dd_avg (ha : 0 ≤ a) (hb : 0 ≤ b) : a * dd a b + b * dd b a ≤ 6 * gg a b := by
  rcases eq_or_lt_of_le (gg_nonneg a b) with h | h
  · unfold dd; rw [gg_comm b a, ← h]; simp
  have e := gg_sq ha hb
  have : a * dd a b + b * dd b a = 6 * (a * b) / gg a b := by
    unfold dd; rw [gg_comm b a]; field_simp; ring
  rw [this, div_le_iff₀ h, mul_assoc, ← sq, e]
  rcases le_total a b with h5 | h5
  · rw [min_eq_left h5]; nlinarith [mul_nonneg ha ha]
  · rw [min_eq_right h5]; nlinarith [mul_nonneg hb hb]

/-- the mean square cost of a split -/
lemma dd_sq_avg (ha : 0 ≤ a) (hb : 0 ≤ b) : a * dd a b ^ 2 + b * dd b a ^ 2 ≤ 9 * (a + b) := by
  rcases eq_or_lt_of_le (gg_nonneg a b) with h | h
  · unfold dd; rw [gg_comm b a, ← h]; simp; positivity
  have e := gg_sq ha hb
  have : a * dd a b ^ 2 + b * dd b a ^ 2 = 9 * (a * b * (a + b)) / gg a b ^ 2 := by
    unfold dd; rw [gg_comm b a]; field_simp; ring
  rw [this, div_le_iff₀ (by positivity), e]
  have h1 : a * b ≤ (a + b) * min a b := by
    rcases le_total a b with h5 | h5
    · rw [min_eq_left h5]; nlinarith [mul_nonneg ha ha]
    · rw [min_eq_right h5]; nlinarith [mul_nonneg hb hb]
  nlinarith [mul_le_mul_of_nonneg_right h1 (add_nonneg ha hb)]

/-- going into either half of a cell that is split well enough costs little -/
lemma cost_le {c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c / 4 < sg a b) :
    c * dd a b ≤ 12 := by
  have hs : 0 < sg a b := lt_of_le_of_lt (by positivity) h
  obtain ⟨ha', hb'⟩ := sg_pos ha hb hs
  have h1 : dd a b ≤ 3 / sg a b := by
    unfold dd
    rw [gg_eq ha hb, div_le_div_iff₀ (by positivity) hs]
    nlinarith [mul_pos ha' hs]
  calc c * dd a b ≤ c * (3 / sg a b) := by gcongr
    _ = 3 * c / sg a b := by ring
    _ ≤ 12 := by rw [div_le_iff₀ hs]; linarith

lemma continuous_gg : Continuous fun x : ℝ × ℝ => gg x.1 x.2 := by
  unfold gg; fun_prop

end UCL.Loss
