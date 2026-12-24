import conjectures.planar_layout_area.Area

/-! A curve with one kink in the middle, constant outside its range. -/

noncomputable section

namespace PlanarLayout

open Reg

/-- position in the range, between 0 and 1 -/
def tau (a b y : ℝ) : ℝ := max 0 (min 1 ((y - a) / (b - a)))

def hat (t : ℝ) : ℝ := min (2 * t) (2 - 2 * t)

/-- from the value `A` at `a` to the value `B` at `b`, with a kink `k` in the middle -/
def bend (a b A B k y : ℝ) : ℝ := A + (B - A) * tau a b y + k * hat (tau a b y)

theorem tau_mem (a b y : ℝ) : 0 ≤ tau a b y ∧ tau a b y ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem hat_mem {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) : 0 ≤ hat t ∧ hat t ≤ 1 := by
  unfold hat
  refine ⟨le_min (by linarith) (by linarith), ?_⟩
  rcases le_total t (1 / 2) with h1 | h1
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

variable {a b A B k y : ℝ}

theorem tau_of_le (hab : a < b) (h : y ≤ a) : tau a b y = 0 := by
  unfold tau
  rw [max_eq_left]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem tau_of_ge (hab : a < b) (h : b ≤ y) : tau a b y = 1 := by
  unfold tau
  have : 1 ≤ (y - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [min_eq_left this]; norm_num

theorem tau_of_mem (hab : a < b) (h1 : a ≤ y) (h2 : y ≤ b) : tau a b y = (y - a) / (b - a) := by
  unfold tau
  have h3 : (y - a) / (b - a) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h4 : 0 ≤ (y - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  rw [min_eq_right h3, max_eq_right h4]

theorem bend_of_le (hab : a < b) (h : y ≤ a) : bend a b A B k y = A := by
  unfold bend; rw [tau_of_le hab h]; simp [hat]

theorem bend_of_ge (hab : a < b) (h : b ≤ y) : bend a b A B k y = B := by
  unfold bend; rw [tau_of_ge hab h]; simp [hat]

theorem tau_lip (hab : a < b) (u v : ℝ) : |tau a b u - tau a b v| ≤ |u - v| / (b - a) := by
  have h0 : 0 < b - a := by linarith
  unfold tau
  calc |max 0 (min 1 ((u - a) / (b - a))) - max 0 (min 1 ((v - a) / (b - a)))| ≤ |min 1 ((u - a) / (b - a)) - min 1 ((v - a) / (b - a))| := by
        rw [max_comm, max_comm (0 : ℝ)]; exact abs_max_sub_max_le_abs _ _ _
    _ ≤ max |(1 : ℝ) - 1| |(u - a) / (b - a) - (v - a) / (b - a)| := abs_min_sub_min_le_max _ _ _ _
    _ = |(u - v) / (b - a)| := by simp [← sub_div]
    _ = _ := by rw [abs_div, abs_of_pos h0]

theorem hat_lip (s t : ℝ) : |hat s - hat t| ≤ 2 * |s - t| := by
  unfold hat
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [← mul_sub, abs_mul]; norm_num
  · rw [show 2 - 2 * s - (2 - 2 * t) = 2 * (t - s) by ring, abs_mul, abs_sub_comm]; norm_num

theorem bend_flat {lam : ℝ} (hab : a < b) (h : |B - A| + 2 * |k| ≤ lam * (b - a)) : Flat lam (bend a b A B k) := by
  intro u v
  have h0 : 0 < b - a := by linarith
  have h1 := tau_lip hab u v
  have h2 := hat_lip (tau a b u) (tau a b v)
  have e : bend a b A B k u - bend a b A B k v = (B - A) * (tau a b u - tau a b v) + k * (hat (tau a b u) - hat (tau a b v)) := by unfold bend; ring
  rw [e]
  calc _ ≤ |B - A| * |tau a b u - tau a b v| + |k| * |hat (tau a b u) - hat (tau a b v)| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ |B - A| * |tau a b u - tau a b v| + |k| * (2 * |tau a b u - tau a b v|) := by gcongr
    _ = (|B - A| + 2 * |k|) * |tau a b u - tau a b v| := by ring
    _ ≤ (lam * (b - a)) * (|u - v| / (b - a)) := by gcongr; exact (add_nonneg (abs_nonneg _) (by positivity)).trans h
    _ = lam * |u - v| := by field_simp

theorem bend_mem {lo hi : ℝ} (h1 : lo + |k| ≤ A) (h2 : lo + |k| ≤ B) (h3 : A + |k| ≤ hi) (h4 : B + |k| ≤ hi) : lo ≤ bend a b A B k y ∧ bend a b A B k y ≤ hi := by
  have t := tau_mem a b y
  have h := hat_mem t
  unfold bend
  set s := tau a b y
  have k0 := abs_nonneg k
  have k1 : -|k| ≤ k * hat s ∧ k * hat s ≤ |k| := by
    have : |k * hat s| ≤ |k| := by rw [abs_mul, abs_of_nonneg h.1]; exact mul_le_of_le_one_right k0 h.2
    exact abs_le.1 this
  have e : A + (B - A) * s = A * (1 - s) + B * s := by ring
  rw [e]
  constructor
  · nlinarith [k1.1, mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 - s by linarith), mul_le_mul_of_nonneg_right h2 t.1]
  · nlinarith [k1.2, mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 - s by linarith), mul_le_mul_of_nonneg_right h4 t.1]

theorem bend_continuous : Continuous (bend a b A B k) := by
  unfold bend tau hat; fun_prop

/-- the lower half of a kinked curve -/
theorem bend_lower (hab : a < b) (h : y ≤ (a + b) / 2) : bend a ((a + b) / 2) A ((A + B) / 2 + k) 0 y = bend a b A B k y := by
  rcases le_total y a with h1 | h1
  · rw [bend_of_le (by linarith) h1, bend_of_le hab h1]
  · unfold bend
    rw [tau_of_mem (by linarith) h1 h, tau_of_mem hab h1 (by linarith)]
    have h0 : b - a ≠ 0 := by linarith
    have h2 : (y - a) / (b - a) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have e : (y - a) / ((a + b) / 2 - a) = 2 * ((y - a) / (b - a)) := by
      rw [show (a + b) / 2 - a = (b - a) / 2 by ring]; field_simp
    rw [e]
    have : hat ((y - a) / (b - a)) = 2 * ((y - a) / (b - a)) := by unfold hat; rw [min_eq_left]; linarith
    rw [this]; ring

/-- the upper half of a kinked curve -/
theorem bend_upper (hab : a < b) (h : (a + b) / 2 ≤ y) : bend ((a + b) / 2) b ((A + B) / 2 + k) B 0 y = bend a b A B k y := by
  rcases le_total b y with h1 | h1
  · rw [bend_of_ge (by linarith) h1, bend_of_ge hab h1]
  · unfold bend
    rw [tau_of_mem (by linarith) h h1, tau_of_mem hab (by linarith) h1]
    have h0 : b - a ≠ 0 := by linarith
    have h2 : 1 / 2 ≤ (y - a) / (b - a) := by rw [le_div_iff₀ (by linarith)]; linarith
    have e : (y - (a + b) / 2) / (b - (a + b) / 2) = 2 * ((y - a) / (b - a)) - 1 := by
      rw [show b - (a + b) / 2 = (b - a) / 2 by ring]; field_simp; ring
    rw [e]
    have : hat ((y - a) / (b - a)) = 2 - 2 * ((y - a) / (b - a)) := by unfold hat; rw [min_eq_right]; linarith
    rw [this]; ring

open MeasureTheory intervalIntegral in
/-- the integral of a kinked curve -/
theorem bend_integral {c d : ℝ} (hab : a < b) (hc : c ≤ a) (hd : b ≤ d) : ∫ y in c..d, bend a b A B k y = A * (a - c) + (b - a) * (A + B + k) / 2 + B * (d - b) := by
  have I : ∀ u v, IntervalIntegrable (bend a b A B k) volume u v := fun u v => bend_continuous.intervalIntegrable _ _
  have h0 : b - a ≠ 0 := by linarith
  have e1 : ∫ y in c..a, bend a b A B k y = A * (a - c) := by
    rw [integral_congr (g := fun _ => A) fun y hy => ?_]
    · simp [mul_comm]
    · rw [Set.uIcc_of_le hc] at hy; exact bend_of_le hab hy.2
  have e4 : ∫ y in b..d, bend a b A B k y = B * (d - b) := by
    rw [integral_congr (g := fun _ => B) fun y hy => ?_]
    · simp [mul_comm]
    · rw [Set.uIcc_of_le hd] at hy; exact bend_of_ge hab hy.1
  have lin : ∀ p q u v : ℝ, ∫ y in u..v, (p + q * y) = p * (v - u) + q * ((v ^ 2 - u ^ 2) / 2) := by
    intro p q u v
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul, integral_id]
    simp; ring
  have e2 : ∫ y in a..(a + b) / 2, bend a b A B k y = (b - a) / 2 * (A + ((A + B) / 2 + k)) / 2 := by
    rw [integral_congr (g := fun y => (A - (B - A + 2 * k) / (b - a) * a) + (B - A + 2 * k) / (b - a) * y) fun y hy => ?_, lin]
    · field_simp; ring
    · rw [Set.uIcc_of_le (by linarith)] at hy
      rw [← bend_lower hab hy.2]
      unfold bend
      rw [tau_of_mem (by linarith) hy.1 hy.2, show (a + b) / 2 - a = (b - a) / 2 by ring]; field_simp; ring
  have e3 : ∫ y in (a + b) / 2..b, bend a b A B k y = (b - a) / 2 * (((A + B) / 2 + k) + B) / 2 := by
    rw [integral_congr (g := fun y => (B - (B - A - 2 * k) / (b - a) * b) + (B - A - 2 * k) / (b - a) * y) fun y hy => ?_, lin]
    · field_simp; ring
    · rw [Set.uIcc_of_le (by linarith)] at hy
      rw [← bend_upper hab hy.1]
      unfold bend
      rw [tau_of_mem (by linarith) hy.1 hy.2, show b - (a + b) / 2 = (b - a) / 2 by ring]; field_simp; ring
  rw [← integral_add_adjacent_intervals (I c a) (I a d), ← integral_add_adjacent_intervals (I a ((a + b) / 2)) (I _ d), ← integral_add_adjacent_intervals (I ((a + b) / 2) b) (I _ d), e1, e2, e3, e4]
  ring

end PlanarLayout
