import conjectures.union_closed_bounded_vc.LMax

/-! For weights with the largest `∑ cc²`: cells that were cheap to reach are split like the whole set, so
finitely many cheap cells have a common question that splits all of them. -/

namespace UCL.Loss
open Finset Real

variable {ι : Type} [Fintype ι]

/-- the cost of reaching the cell of `x` at time `k` -/
noncomputable def PP (X : ι → ℕ → Bool) (w : ι → ℝ) (k : ℕ) (x : ι) : ℝ :=
  ∑ i ∈ range k, cc X w i * D X w i x

/-- `w` has total weight 1 and the largest `∑_{i < n} cc²` for its total weight -/
structure Best (X : ι → ℕ → Bool) (n : ℕ) (w : ι → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1
  best : ∀ v : ι → ℝ, (∀ x, 0 ≤ v x) → KK X n v ≤ KK X n w * (∑ x, v x) ^ 2

variable {X : ι → ℕ → Bool} {w : ι → ℝ} {i j k t n e : ℕ} {x y z : ι}

lemma PP_nonneg (hw : ∀ x, 0 ≤ w x) : 0 ≤ PP X w k x :=
  sum_nonneg fun _ _ => mul_nonneg (cc_nonneg hw) (D_nonneg hw)

lemma PP_succ : PP X w (k + 1) x = PP X w k x + cc X w k * D X w k x := sum_range_succ _ _

lemma PP_congr (h : y ∈ cl X k x) : PP X w k y = PP X w k x :=
  sum_congr rfl fun i hi => by rw [D_congr (cl_anti (mem_range.1 hi) h)]

namespace Best
variable (B : Best X n w)
include B

/-- a cell looks like the whole set, up to twice its cost -/
lemma close (ht : t ≤ n) (hx : 0 < w x) :
    ∑ i ∈ Ico t n, ((∑ y ∈ cl X t x, w y * s X w i y) - ms X w t x * cc X w i) ^ 2 ≤
      ms X w t x ^ 2 * (2 * PP X w t x) := by
  have hw := B.nonneg
  set p := ms X w t x with hp
  have hp0 : 0 < p := ms_pos hw hx
  set Φ := KK X n w with hΦ
  have hp1 : p ≤ 1 := by
    rw [← B.total]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hw _
  have hin := B.best _ (ins_nonneg (X := X) (t := t) (x := x) hw)
  have hout := B.best _ (out_nonneg (X := X) (t := t) (x := x) hw)
  rw [sum_ins] at hin
  rw [sum_out, B.total] at hout
  set b : ℕ → ℝ := fun i => ∑ y ∈ cl X t x, w y * s X w i y with hb
  -- the part outside the cell
  have hcross : ∑ i ∈ range n, cc X w i * cc X (out X w t x) i ≤ Φ * (1 - p) := by
    have h1 : 0 ≤ ∑ i ∈ range n, ((1 - p) * cc X w i - cc X (out X w t x) i) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have h2 : ∑ i ∈ range n, ((1 - p) * cc X w i - cc X (out X w t x) i) ^ 2 =
        (1 - p) ^ 2 * Φ + KK X n (out X w t x) -
          2 * (1 - p) * ∑ i ∈ range n, cc X w i * cc X (out X w t x) i := by
      rw [hΦ]; unfold KK
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rcases eq_or_lt_of_le hp1 with h3 | h3
    · have h4 : KK X n (out X w t x) ≤ 0 := by
        have : (1 - p) ^ 2 = 0 := by rw [h3]; ring
        rw [this, mul_zero] at hout; exact hout
      have h5 : ∀ i ∈ range n, cc X (out X w t x) i ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
          (le_antisymm h4 (sum_nonneg fun _ _ => sq_nonneg _))
      rw [sum_eq_zero fun i hi => by rw [pow_eq_zero_iff two_ne_zero |>.1 (h5 i hi), mul_zero], h3]
      simp
    · rw [h2] at h1
      have h4 : 0 < 1 - p := by linarith
      by_contra h5
      push Not at h5
      nlinarith [mul_pos h4 (sub_pos.2 h5)]
  have hsplit : range n = range t ∪ Ico t n := by
    ext j; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (range t) (Ico t n) := by
    rw [disjoint_left]; intro j; simp only [mem_range, mem_Ico]; omega
  -- the linear inequality
  have hlin : Φ * p ≤ p * PP X w t x + ∑ i ∈ Ico t n, cc X w i * b i := by
    have h1 : Φ * p ≤ ∑ i ∈ range n, cc X w i * (cc X w i - cc X (out X w t x) i) := by
      have : ∑ i ∈ range n, cc X w i * (cc X w i - cc X (out X w t x) i) =
          Φ - ∑ i ∈ range n, cc X w i * cc X (out X w t x) i := by
        rw [hΦ]; unfold KK; rw [← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      rw [this]; linarith
    refine h1.trans ?_
    rw [hsplit, sum_union hdisj]
    refine add_le_add ?_ (le_of_eq ?_)
    · unfold PP; rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      calc _ ≤ cc X w i * (ms X w t x * D X w i x) :=
            mul_le_mul_of_nonneg_left (cc_drop hw (mem_range.1 hi)) (cc_nonneg hw)
        _ = _ := by rw [hp]; ring
    · refine sum_congr rfl fun i hi => ?_
      have hi := (mem_Ico.1 hi).1
      rw [cc_split (x := x) hi, add_sub_cancel_right, cc_ins hi]
  have hbsq : ∑ i ∈ Ico t n, b i ^ 2 ≤ Φ * p ^ 2 := by
    refine le_trans ?_ hin
    unfold KK
    rw [hsplit, sum_union hdisj]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))
    exact sum_congr rfl fun i hi => by rw [cc_ins (mem_Ico.1 hi).1]
  have hcsq : ∑ i ∈ Ico t n, cc X w i ^ 2 ≤ Φ := by
    rw [hΦ]; unfold KK
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
    rw [hsplit]; exact subset_union_right
  have e : ∑ i ∈ Ico t n, (b i - p * cc X w i) ^ 2 = ∑ i ∈ Ico t n, b i ^ 2 +
      p ^ 2 * ∑ i ∈ Ico t n, cc X w i ^ 2 - 2 * p * ∑ i ∈ Ico t n, cc X w i * b i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hlin hp0.le, mul_le_mul_of_nonneg_left hcsq (sq_nonneg p)]

/-- the same in a window, as a bound for the future sum -/
lemma future (hte : t ≤ e) (hen : e ≤ n) (hx : 0 < w x) :
    ∑ i ∈ Ico t e, cc X w i * ∑ y ∈ cl X t x, w y * s X w i y ≤
      ms X w t x * (7 * (∑ i ∈ Ico t e, cc X w i ^ 2) + PP X w t x / 12) := by
  have hw := B.nonneg
  have h := B.close (hte.trans hen) hx
  set p := ms X w t x with hp
  have hp0 : 0 < p := ms_pos hw hx
  set b : ℕ → ℝ := fun i => ∑ y ∈ cl X t x, w y * s X w i y with hb
  have h1 : ∑ i ∈ Ico t e, (b i - p * cc X w i) ^ 2 ≤ p ^ 2 * (2 * PP X w t x) :=
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hen) fun _ _ _ => sq_nonneg _).trans h
  have h2 : ∀ i, p * (cc X w i * b i) ≤
      7 * (p ^ 2 * cc X w i ^ 2) + (b i - p * cc X w i) ^ 2 / 24 := fun i => by
    nlinarith [sq_nonneg ((b i - p * cc X w i) - 12 * (p * cc X w i))]
  have h3 : p * ∑ i ∈ Ico t e, cc X w i * b i ≤
      7 * (p ^ 2 * ∑ i ∈ Ico t e, cc X w i ^ 2) + (∑ i ∈ Ico t e, (b i - p * cc X w i) ^ 2) / 24 := by
    rw [mul_sum, mul_sum, mul_sum, sum_div, ← sum_add_distrib]
    exact sum_le_sum fun i _ => h2 i
  have h4 : p * ∑ i ∈ Ico t e, cc X w i * b i ≤
      p * (p * (7 * (∑ i ∈ Ico t e, cc X w i ^ 2) + PP X w t x / 12)) := by
    nlinarith
  exact le_of_mul_le_mul_left h4 hp0

end Best
end UCL.Loss
