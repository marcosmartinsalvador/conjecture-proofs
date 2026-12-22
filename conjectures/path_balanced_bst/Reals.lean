import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Inequalities between real numbers used in the proof. -/

namespace PathBalance

noncomputable section

/-- Logarithm to base 2. -/
def lg (x : ℝ) : ℝ := Real.logb 2 x

lemma lg_one : lg 1 = 0 := by simp [lg]

lemma lg_two : lg 2 = 1 := by simp [lg]

lemma lg_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : lg a ≤ lg b :=
  Real.logb_le_logb_of_le (by norm_num) ha h

lemma lg_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ lg a := Real.logb_nonneg (by norm_num) ha

lemma lg_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : lg (a * b) = lg a + lg b :=
  Real.logb_mul ha.ne' hb.ne'

lemma lg_pow (n : ℕ) : lg (2 ^ n) = n := by
  simp [lg, Real.logb_pow]

lemma lg_le {u : ℝ} (hu : 1 ≤ u) : lg u ≤ 3 / 2 * (u - 1) := by
  have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  unfold lg Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma lg_le_self {u : ℝ} (hu : 1 ≤ u) : lg u ≤ u := by
  have h1 : Real.log u ≤ u / 2 := by
    have := Real.log_le_sub_one_of_pos (x := u / 2) (by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    linarith
  have h2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  unfold lg Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma lg_sqrt {u : ℝ} (hu : 0 ≤ u) : lg u = 2 * lg (√u) := by
  unfold lg Real.logb
  rw [Real.log_sqrt hu]; ring

lemma lg_le_sqrt {u : ℝ} (hu : 1 ≤ u) : lg u ≤ 3 * √u - 3 := by
  rw [lg_sqrt (by linarith)]
  have : 1 ≤ √u := by rw [Real.one_le_sqrt]; exact hu
  linarith [lg_le this]

lemma lg_one_add {V : ℝ} (hV : 0 ≤ V) : lg (1 + V) ≤ 3 * √V := by
  have h0 := Real.sqrt_nonneg V
  have h1 : lg (1 + V) ≤ lg ((1 + √V) ^ 2) :=
    lg_mono (by linarith) (by nlinarith [Real.sq_sqrt hV])
  have h2 : lg ((1 + √V) ^ 2) = 2 * lg (1 + √V) := by
    unfold lg; rw [Real.logb_pow]; norm_num
  have := lg_le (u := 1 + √V) (by linarith)
  linarith

/-- The exponents before and after one match of the tournament. -/
lemma match_ineq {F1 F2 l1 l2 l : ℝ} (h1 : l1 ≤ l) (h2 : l2 ≤ l) :
    √(max F1 F2 - l) + √(l - min l1 l2 + (max F1 F2 - l)) ≤
      √(F1 - l1) + √(F2 - l2) + √|F1 - F2| := by
  have sub : ∀ {a b c : ℝ}, a ≤ b + c → 0 ≤ c → √a ≤ √b + √c := by
    intro a b c h hc
    rcases le_total 0 b with hb | hb
    · refine (Real.sqrt_le_sqrt h).trans ?_
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sqrt_nonneg b, Real.sqrt_nonneg c]
    · have : √a ≤ √c := Real.sqrt_le_sqrt (by linarith)
      linarith [Real.sqrt_nonneg b]
  rcases le_total F1 F2 with hF | hF <;> rcases le_total l1 l2 with hl | hl
  · rw [max_eq_right hF, min_eq_left hl, abs_of_nonpos (by linarith)]
    have a1 : √(F2 - l) ≤ √(F2 - l2) := Real.sqrt_le_sqrt (by linarith)
    have a2 : √(l - l1 + (F2 - l)) ≤ √(F1 - l1) + √(-(F1 - F2)) := sub (by linarith) (by linarith)
    linarith
  · rw [max_eq_right hF, min_eq_right hl, abs_of_nonpos (by linarith)]
    have a1 : √(F2 - l) ≤ √(F1 - l1) + √(-(F1 - F2)) := sub (by linarith) (by linarith)
    have a2 : √(l - l2 + (F2 - l)) ≤ √(F2 - l2) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · rw [max_eq_left hF, min_eq_left hl, abs_of_nonneg (by linarith)]
    have a1 : √(F1 - l) ≤ √(F2 - l2) + √(F1 - F2) := sub (by linarith) (by linarith)
    have a2 : √(l - l1 + (F1 - l)) ≤ √(F1 - l1) := Real.sqrt_le_sqrt (by linarith)
    linarith
  · rw [max_eq_left hF, min_eq_right hl, abs_of_nonneg (by linarith)]
    have a1 : √(F1 - l) ≤ √(F1 - l1) := Real.sqrt_le_sqrt (by linarith)
    have a2 : √(l - l2 + (F1 - l)) ≤ √(F2 - l2) + √(F1 - F2) := sub (by linarith) (by linarith)
    linarith

/-- If the light side is not much lighter than the whole, the match saves a lot. -/
lemma bad_ineq {E n : ℝ} (hE : 0 ≤ E) (hn : 0 ≤ n) (h : n ≤ 16 * E) :
    √E ≤ 9 * (√(n + E) - √n) := by
  have a0 := Real.sqrt_nonneg n
  have b0 := Real.sqrt_nonneg E
  have a2 := Real.sq_sqrt hn
  have b2 := Real.sq_sqrt hE
  have hab : √n ≤ 4 * √E := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have : √n + √E / 9 ≤ √(n + E) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  linarith

/-- The new label. -/
def newLab (E n : ℝ) : ℝ := max 1 (min E (n / 16))

lemma newLab_ge_one (E n : ℝ) : 1 ≤ newLab E n := le_max_left _ _

lemma newLab_le (E n : ℝ) : newLab E n ≤ max 1 (n / 16) :=
  max_le_max le_rfl (min_le_right _ _)

lemma newLab_le' (E n : ℝ) : newLab E n ≤ max 1 E :=
  max_le_max le_rfl (min_le_left _ _)

lemma newLab_loss {E n d : ℝ} (hE : 0 ≤ E) (hn : 0 ≤ n) (hd : √(n + E) - √n ≤ d) :
    lg (max 1 E) ≤ lg (newLab E n) + 27 * d ∧ √(max 1 E) - √(newLab E n) ≤ 9 * d := by
  have hd0 : 0 ≤ d := le_trans (by linarith [Real.sqrt_le_sqrt (show n ≤ n + E by linarith)]) hd
  rcases le_total (16 * E) n with h | h
  · have : newLab E n = max 1 E := by unfold newLab; rw [min_eq_left (by linarith)]
    rw [this]; constructor <;> linarith
  · rcases le_total E 1 with h1 | h1
    · have : max 1 E = 1 := max_eq_left h1
      have h3 : newLab E n = 1 := le_antisymm (by rw [← this]; exact newLab_le' _ _) (newLab_ge_one _ _)
      rw [this, h3]; constructor <;> linarith
    · have h2 := bad_ineq hE hn h
      have h3 := lg_nonneg (newLab_ge_one E n)
      have h4 : 0 ≤ √(newLab E n) := Real.sqrt_nonneg _
      rw [max_eq_right h1]
      have h5 := lg_le_sqrt h1
      constructor <;> linarith

/-- How the label compares with an old one, when some node nearby has a light exponent. -/
lemma label_deficient {z V : ℝ} (hz : 1 ≤ z) (h : √z ≤ V) : lg z + 4 ≤ 10 * √V := by
  have h1 : 1 ≤ √z := by rw [Real.one_le_sqrt]; exact hz
  have h2 : lg z ≤ 2 * lg V := by
    rw [lg_sqrt (by linarith)]
    linarith [lg_mono (by linarith) h]
  have h3 := lg_le_sqrt (h1.trans h)
  have h4 : 1 ≤ √V := by rw [Real.one_le_sqrt]; exact h1.trans h
  linarith

/-- How the label compares with an old one, in the main case. -/
lemma label_main {z V E : ℝ} {h : ℕ} (hz : 1 ≤ z) (hV : 0 ≤ V)
    (hE : 16 * (max 1 (√z - V)) ^ 2 - h ≤ E) :
    lg z + 4 - h ≤ lg (max 1 E) + 10 * √V := by
  set y := max 1 (√z - V) with hy
  have y1 : 1 ≤ y := le_max_left _ _
  have y2 : √z ≤ y * (1 + V) := by
    have : √z - V ≤ y := le_max_right _ _
    nlinarith
  have hp : (h : ℝ) + 1 ≤ 2 ^ h := by
    have := @one_add_mul_le_pow ℝ _ _ _ 1 (by norm_num) h
    norm_num at this; linarith
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have a1 : 16 * y ^ 2 ≤ max 1 E * 2 ^ h := by
    rcases le_total (16 * y ^ 2 - h) 1 with c | c
    · have : (1 : ℝ) ≤ max 1 E := le_max_left _ _
      nlinarith
    · have : 16 * y ^ 2 - h ≤ max 1 E := hE.trans (le_max_right _ _)
      have : (16 * y ^ 2 - h) * 2 ^ h ≤ max 1 E * 2 ^ h := by gcongr
      nlinarith
  have a2 : lg (16 * y ^ 2) = 4 + 2 * lg y := by
    rw [lg_mul (by norm_num) (by positivity)]
    have : lg (16 : ℝ) = 4 := by
      have := lg_pow 4; norm_num at this; exact this
    rw [this]; unfold lg; rw [Real.logb_pow]; norm_num
  have a3 : lg (max 1 E * 2 ^ h) = lg (max 1 E) + h := by
    rw [lg_mul (by positivity) (by positivity), lg_pow]
  have a4 := lg_mono (by positivity) a1
  have a5 : lg z ≤ 2 * (lg y + lg (1 + V)) := by
    rw [lg_sqrt (by linarith), ← lg_mul (by linarith) (by linarith)]
    have : 1 ≤ √z := by rw [Real.one_le_sqrt]; exact hz
    linarith [lg_mono (by linarith) y2]
  have a6 := lg_one_add hV
  linarith [Real.sqrt_nonneg V]

/-- Splitting a square root between a term that grows with the height and one that shrinks. -/
lemma sqrt_split {a q t : ℝ} (hq : 0 ≤ q) (ht : 0 < t) : a * √q ≤ t + a ^ 2 / 4 * q / t := by
  rw [← sub_nonneg]
  have : t + a ^ 2 / 4 * q / t - a * √q = (t - a / 2 * √q) ^ 2 / t := by
    field_simp
    nlinarith [Real.sq_sqrt hq]
  rw [this]; positivity

end

end PathBalance
