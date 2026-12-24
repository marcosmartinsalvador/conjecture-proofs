import conjectures.union_closed_bounded_vc.LRound

/-! A common question that splits finitely many cheap cells, each at a small cost. -/

namespace UCL.Loss
open Finset Real

variable {ι : Type} [Fintype ι] {X : ι → ℕ → Bool} {w : ι → ℝ} {i j k t n e : ℕ} {x y z : ι}

/-- summation by parts -/
lemma parts (hte : t ≤ e) (y : ι) :
    ∑ i ∈ Ico t e, cc X w i * s X w i y * PP X w i y =
      PP X w t y * ∑ i ∈ Ico t e, cc X w i * s X w i y +
      ∑ i ∈ Ico t e, cc X w i * D X w i y * ∑ j ∈ Ico (i + 1) e, cc X w j * s X w j y := by
  induction e, hte using Nat.le_induction with
  | base => simp
  | succ e hte ih =>
    have h1 : ∑ i ∈ Ico t e, cc X w i * D X w i y * ∑ j ∈ Ico (i + 1) (e + 1), cc X w j * s X w j y =
        ∑ i ∈ Ico t e, cc X w i * D X w i y * ∑ j ∈ Ico (i + 1) e, cc X w j * s X w j y +
        (∑ i ∈ Ico t e, cc X w i * D X w i y) * (cc X w e * s X w e y) := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_Ico_succ_top (by have := (mem_Ico.1 hi).2; omega)]; ring
    have h2 : PP X w e y = PP X w t y + ∑ i ∈ Ico t e, cc X w i * D X w i y :=
      (sum_range_add_sum_Ico _ hte).symm
    rw [sum_Ico_succ_top hte, sum_Ico_succ_top hte, sum_Ico_succ_top hte, h1, ih, h2]
    simp only [Ico_self, sum_empty]
    ring

lemma tower_one {g h : ι → ℝ} (hgh : ∀ x, ∑ y ∈ cl X k x, g y ≤ ∑ y ∈ cl X k x, h y)
    (htk : t ≤ k) (x : ι) : ∑ y ∈ cl X t x, g y ≤ ∑ y ∈ cl X t x, h y := by
  have := tower (f := fun _ => 1) (fun _ => zero_le_one) (fun _ _ _ => rfl) hgh htk x
  simpa using this

namespace Best
variable (B : Best X n w)
include B

lemma future_mean (hte : t ≤ e) (hen : e ≤ n) (hkt : k ≤ t) (x : ι) :
    ∑ y ∈ cl X t x, w y * ∑ i ∈ Ico t e, cc X w i * s X w i y ≤
      ∑ y ∈ cl X t x, w y * (7 * (∑ i ∈ Ico k e, cc X w i ^ 2) + PP X w t y / 12) := by
  have hw := B.nonneg
  by_cases h : ∃ z ∈ cl X t x, 0 < w z
  · obtain ⟨z, hz, hz'⟩ := h
    have h1 := B.future hte hen hz'
    rw [cl_congr hz, ms_congr hz, PP_congr hz] at h1
    have e1 : ∑ y ∈ cl X t x, w y * ∑ i ∈ Ico t e, cc X w i * s X w i y =
        ∑ i ∈ Ico t e, cc X w i * ∑ y ∈ cl X t x, w y * s X w i y := by
      simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    have e2 : ∑ y ∈ cl X t x, w y * (7 * (∑ i ∈ Ico k e, cc X w i ^ 2) + PP X w t y / 12) =
        ms X w t x * (7 * (∑ i ∈ Ico k e, cc X w i ^ 2) + PP X w t x / 12) := by
      rw [ms, sum_mul]; exact sum_congr rfl fun y hy => by rw [PP_congr hy]
    rw [e1, e2]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (ms_nonneg hw))
    have : ∑ i ∈ Ico t e, cc X w i ^ 2 ≤ ∑ i ∈ Ico k e, cc X w i ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hkt) fun _ _ _ => sq_nonneg _
    linarith
  · push Not at h
    have h0 : ∀ y ∈ cl X t x, w y = 0 := fun y hy => le_antisymm (h y hy) (hw y)
    rw [sum_eq_zero fun y hy => by rw [h0 y hy, zero_mul],
      sum_eq_zero fun y hy => by rw [h0 y hy, zero_mul]]

/-- on average the loss made at dear cells is small -/
lemma second_moment (hte : t ≤ e) (hen : e ≤ n) {R : ℝ} (hR : ∑ i ∈ Ico t e, cc X w i ^ 2 = R)
    (hR1 : 1 ≤ R) (hP : PP X w t x ≤ R) :
    ∑ y ∈ cl X t x, w y * ∑ i ∈ Ico t e, cc X w i * s X w i y * PP X w i y ≤
      ms X w t x * (620 * R ^ 2) := by
  have hw := B.nonneg
  set C := cl X t x with hC
  set p := ms X w t x with hp
  have hp0 : 0 ≤ p := ms_nonneg hw
  set S := ∑ y ∈ C, w y * ∑ i ∈ Ico t e, cc X w i * s X w i y * PP X w i y with hS
  set F := ∑ y ∈ C, w y * ∑ i ∈ Ico t e, cc X w i * s X w i y with hF
  have hPP : ∀ y ∈ C, PP X w t y = PP X w t x := fun y hy => PP_congr hy
  have hF1 : F ≤ p * (7 * R + R / 12) := by
    refine (B.future_mean hte hen le_rfl x).trans ?_
    rw [hR, hp, ms, sum_mul]
    refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (hw y)
    rw [hPP y hy]; linarith
  have hF2 : F = ∑ i ∈ Ico t e, cc X w i * ∑ y ∈ C, w y * s X w i y := by
    rw [hF]; simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hS2 : S = ∑ i ∈ Ico t e, cc X w i * ∑ y ∈ C, PP X w i y * (w y * s X w i y) := by
    rw [hS]; simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hF0 : 0 ≤ F := sum_nonneg fun y _ => mul_nonneg (hw y)
    (sum_nonneg fun i _ => mul_nonneg (cc_nonneg hw) s_nonneg)
  -- one question
  have step : ∀ i ∈ Ico t e, ∑ y ∈ C, D X w i y * (w y * ∑ j ∈ Ico (i + 1) e, cc X w j * s X w j y) ≤
      42 * R * (∑ y ∈ C, w y * s X w i y) + 1 / 2 * (∑ y ∈ C, PP X w i y * (w y * s X w i y)) +
        3 / 4 * cc X w i * p := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
    have h1 := tower (f := D X w i) (k := i + 1) (t := t) (fun _ => D_nonneg hw)
      (fun _ _ hy => D_congr hy)
      (fun x => B.future_mean (k := t) (Nat.succ_le_of_lt hi2) hen (by omega) x) (by omega) x
    rw [hR] at h1
    refine h1.trans ?_
    have a1 : ∑ y ∈ C, w y * D X w i y ≤ ∑ y ∈ C, w y * (6 * s X w i y) :=
      tower_one (fun x => sum_D hw x) hi1 x
    have a2 : ∑ y ∈ C, w y * D X w i y ^ 2 ≤ ∑ y ∈ C, w y * 9 :=
      tower_one (fun x => sum_D_sq hw x) hi1 x
    have a3 : ∑ y ∈ C, PP X w i y * (w y * D X w i y) ≤ ∑ y ∈ C, PP X w i y * (w y * (6 * s X w i y)) :=
      tower (fun _ => PP_nonneg hw) (fun _ _ hy => PP_congr hy) (fun x => sum_D hw x) hi1 x
    have b1 : ∑ y ∈ C, w y * (6 * s X w i y) = 6 * ∑ y ∈ C, w y * s X w i y := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have b2 : ∑ y ∈ C, w y * 9 = 9 * p := by rw [hp, ms, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have b3 : ∑ y ∈ C, PP X w i y * (w y * (6 * s X w i y)) =
        6 * ∑ y ∈ C, PP X w i y * (w y * s X w i y) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have e : ∑ y ∈ C, D X w i y * (w y * (7 * R + PP X w (i + 1) y / 12)) =
        7 * R * ∑ y ∈ C, w y * D X w i y + 1 / 12 * ∑ y ∈ C, PP X w i y * (w y * D X w i y) +
          1 / 12 * cc X w i * ∑ y ∈ C, w y * D X w i y ^ 2 := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun y _ => by rw [PP_succ]; ring
    rw [e]
    rw [b1] at a1; rw [b2] at a2; rw [b3] at a3
    have c0 : 0 ≤ cc X w i := cc_nonneg hw
    have t1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 7 * R by linarith)
    have t2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 1 / 12 * cc X w i by positivity)
    linarith
  have total : S ≤ PP X w t x * F + (42 * R * F + 1 / 2 * S + 3 / 4 * p * R) := by
    have e1 : S = PP X w t x * F + ∑ i ∈ Ico t e, cc X w i *
        ∑ y ∈ C, D X w i y * (w y * ∑ j ∈ Ico (i + 1) e, cc X w j * s X w j y) := by
      have : ∀ y ∈ C, w y * ∑ i ∈ Ico t e, cc X w i * s X w i y * PP X w i y =
          PP X w t x * (w y * ∑ i ∈ Ico t e, cc X w i * s X w i y) +
          ∑ i ∈ Ico t e, cc X w i * (D X w i y * (w y * ∑ j ∈ Ico (i + 1) e, cc X w j * s X w j y)) := by
        intro y hy
        have e4 : w y * ∑ i ∈ Ico t e, cc X w i * D X w i y * ∑ j ∈ Ico (i + 1) e, cc X w j * s X w j y =
            ∑ i ∈ Ico t e, cc X w i * (D X w i y * (w y * ∑ j ∈ Ico (i + 1) e, cc X w j * s X w j y)) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [parts hte, hPP y hy, mul_add, e4]
        congr 1
        ring
      rw [hS, sum_congr rfl this, sum_add_distrib, ← mul_sum, sum_comm]
      congr 1
      exact sum_congr rfl fun _ _ => by rw [mul_sum]
    have e2 : ∑ i ∈ Ico t e, cc X w i *
        ∑ y ∈ C, D X w i y * (w y * ∑ j ∈ Ico (i + 1) e, cc X w j * s X w j y) ≤
        42 * R * F + 1 / 2 * S + 3 / 4 * p * R := by
      have e3 : 3 / 4 * p * R = ∑ i ∈ Ico t e, 3 / 4 * p * cc X w i ^ 2 := by rw [← mul_sum, hR]
      rw [hF2, hS2, e3, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      refine (mul_le_mul_of_nonneg_left (step i hi) (cc_nonneg hw)).trans (le_of_eq (by ring))
    linarith
  have h1 : PP X w t x * F ≤ R * F := mul_le_mul_of_nonneg_right hP hF0
  have h2 : R * F ≤ R * (p * (7 * R + R / 12)) := mul_le_mul_of_nonneg_left hF1 (by linarith)
  have h3 : p * R ≤ p * R ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hp0
  nlinarith [mul_nonneg hp0 (sq_nonneg R)]

/-- finitely many cheap cells have a common question that splits all of them, still cheaply -/
lemma common {κ : Type} (J : Finset κ) (xs : κ → ι) (hJ : J.Nonempty) (hte : t ≤ e) (hen : e ≤ n)
    {R P : ℝ} (hR : ∑ i ∈ Ico t e, cc X w i ^ 2 = R) (hP1 : 1 ≤ P)
    (hx : ∀ m ∈ J, 0 < w (xs m)) (hPm : ∀ m ∈ J, PP X w t (xs m) ≤ P)
    (hRP : 32 * (J.card : ℝ) ^ 2 * P ≤ R) :
    ∃ i ∈ Ico t e, ∀ m ∈ J, ∃ y ∈ cl X t (xs m), 0 < w y ∧ cc X w i / 4 < s X w i y ∧
      PP X w i y ≤ 2480 * J.card * R := by
  classical
  have hw := B.nonneg
  set M : ℝ := (J.card : ℝ) with hM
  have hM1 : 1 ≤ M := by rw [hM]; exact_mod_cast hJ.card_pos
  have hPR : P ≤ R := by nlinarith [mul_le_mul hM1 hM1 zero_le_one (by linarith)]
  have hR1 : 1 ≤ R := hP1.trans hPR
  set H := 2480 * M * R with hH
  have hH0 : 0 < H := by positivity
  by_contra hcon
  push Not at hcon
  -- each question is bad for some cell
  let bad : κ → ℕ → Prop := fun m i => ∀ y ∈ cl X t (xs m), 0 < w y → cc X w i / 4 < s X w i y →
    H < PP X w i y
  have hbad : ∀ i ∈ Ico t e, ∃ m ∈ J, bad m i := hcon
  have key : ∀ m ∈ J, 3 / 4 * ∑ i ∈ (Ico t e).filter (bad m), cc X w i ^ 2 ≤ 9 / 16 * R / M := by
    intro m hm
    set x := xs m
    have hx' := hx m hm
    set p := ms X w t x with hp
    have hp0 : 0 < p := ms_pos hw hx'
    have h1 := B.close (hte.trans hen) hx'
    have h2 := B.second_moment (x := x) hte hen hR hR1 ((hPm m hm).trans hPR)
    set b : ℕ → ℝ := fun i => ∑ y ∈ cl X t x, w y * s X w i y with hb
    set q : ℕ → ℝ := fun i => ∑ y ∈ cl X t x, w y * (cc X w i * s X w i y * PP X w i y) with hq
    have h2' : ∑ i ∈ Ico t e, q i ≤ p * (620 * R ^ 2) := by
      refine le_trans (le_of_eq ?_) h2
      rw [hq, sum_comm]; exact sum_congr rfl fun _ _ => by rw [mul_sum]
    have hq0 : ∀ i, 0 ≤ q i := fun i => sum_nonneg fun y _ => mul_nonneg (hw y)
      (mul_nonneg (mul_nonneg (cc_nonneg hw) s_nonneg) (PP_nonneg hw))
    have h1' : ∑ i ∈ Ico t e, (b i - p * cc X w i) ^ 2 ≤ p ^ 2 * (2 * P) :=
      ((sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hen) fun _ _ _ => sq_nonneg _).trans
        h1).trans (by have := hPm m hm; gcongr)
    -- one bad question
    have h3 : ∀ i, bad m i → cc X w i * b i ≤ p * (cc X w i ^ 2 / 4) + q i / H := by
      intro i hi
      have : p * (cc X w i ^ 2 / 4) + q i / H = ∑ y ∈ cl X t x, w y *
          (cc X w i ^ 2 / 4 + cc X w i * s X w i y * PP X w i y / H) := by
        rw [hp, ms, sum_mul, hq, sum_div, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [this, hb, mul_sum]
      refine sum_le_sum fun y hy => ?_
      rcases eq_or_lt_of_le (hw y) with h0 | h0
      · rw [← h0]; simp
      · have c0 : 0 ≤ cc X w i := cc_nonneg hw
        have s0 : 0 ≤ s X w i y := s_nonneg
        have P0 : 0 ≤ PP X w i y := PP_nonneg hw
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ h0.le
        by_cases h4 : cc X w i / 4 < s X w i y
        · have h5 := hi y hy h0 h4
          have h6 : cc X w i * s X w i y ≤ cc X w i * s X w i y * PP X w i y / H := by
            rw [le_div_iff₀ hH0]
            exact mul_le_mul_of_nonneg_left h5.le (mul_nonneg c0 s0)
          have : 0 ≤ cc X w i ^ 2 / 4 := by positivity
          linarith
        · push Not at h4
          have h6 : 0 ≤ cc X w i * s X w i y * PP X w i y / H := by positivity
          nlinarith
    have h4 : ∀ i, bad m i → p ^ 2 * (3 / 4 * cc X w i ^ 2) ≤
        p ^ 2 * cc X w i ^ 2 / (4 * M) + M * (b i - p * cc X w i) ^ 2 + p * (q i / H) := by
      intro i hi
      have a1 := mul_le_mul_of_nonneg_left (h3 i hi) hp0.le
      have a2 : p * cc X w i * (p * cc X w i - b i) ≤
          p ^ 2 * cc X w i ^ 2 / (4 * M) + M * (b i - p * cc X w i) ^ 2 := by
        have : p ^ 2 * cc X w i ^ 2 / (4 * M) + M * (b i - p * cc X w i) ^ 2 -
            p * cc X w i * (p * cc X w i - b i) =
            (p * cc X w i - 2 * M * (p * cc X w i - b i)) ^ 2 / (4 * M) := by
          field_simp; ring
        have h5 : 0 ≤ (p * cc X w i - 2 * M * (p * cc X w i - b i)) ^ 2 / (4 * M) := by positivity
        linarith
      nlinarith
    have h5 : p ^ 2 * (3 / 4 * ∑ i ∈ (Ico t e).filter (bad m), cc X w i ^ 2) ≤
        p ^ 2 * R / (4 * M) + M * (p ^ 2 * (2 * P)) + p * (p * (620 * R ^ 2) / H) := by
      calc _ = ∑ i ∈ (Ico t e).filter (bad m), p ^ 2 * (3 / 4 * cc X w i ^ 2) := by
            rw [mul_sum, mul_sum]
        _ ≤ ∑ i ∈ (Ico t e).filter (bad m), (p ^ 2 * cc X w i ^ 2 / (4 * M) +
              M * (b i - p * cc X w i) ^ 2 + p * (q i / H)) :=
            sum_le_sum fun i hi => h4 i (mem_filter.1 hi).2
        _ ≤ ∑ i ∈ Ico t e, (p ^ 2 * cc X w i ^ 2 / (4 * M) +
              M * (b i - p * cc X w i) ^ 2 + p * (q i / H)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by
              have := hq0 i; positivity
        _ = p ^ 2 * (∑ i ∈ Ico t e, cc X w i ^ 2) / (4 * M) +
              M * ∑ i ∈ Ico t e, (b i - p * cc X w i) ^ 2 + p * ((∑ i ∈ Ico t e, q i) / H) := by
            rw [mul_sum, mul_sum, sum_div, sum_div, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        _ ≤ _ := by rw [hR]; gcongr
    have h6 : p ^ 2 * R / (4 * M) + M * (p ^ 2 * (2 * P)) + p * (p * (620 * R ^ 2) / H) ≤
        p ^ 2 * (9 / 16 * R / M) := by
      have a1 : p * (p * (620 * R ^ 2) / H) = p ^ 2 * (R / (4 * M)) := by
        rw [hH]; field_simp; norm_num
      have a2 : M * (p ^ 2 * (2 * P)) ≤ p ^ 2 * (R / (16 * M)) := by
        have : 2 * M * P ≤ R / (16 * M) := by rw [le_div_iff₀ (by positivity)]; nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg p)]
      rw [a1]
      have : p ^ 2 * (9 / 16 * R / M) = p ^ 2 * R / (4 * M) + p ^ 2 * (R / (16 * M)) +
          p ^ 2 * (R / (4 * M)) := by field_simp; ring
      linarith
    exact le_of_mul_le_mul_left (h5.trans h6) (by positivity)
  have h7 : R ≤ ∑ m ∈ J, ∑ i ∈ (Ico t e).filter (bad m), cc X w i ^ 2 := by
    rw [← hR]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨m, hm, hb⟩ := hbad i hi
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun m => if bad m i then cc X w i ^ 2 else 0)
      (fun m _ => by split_ifs; exacts [sq_nonneg _, le_rfl]) hm)
    simp [hb]
  have h8 : 3 / 4 * ∑ m ∈ J, ∑ i ∈ (Ico t e).filter (bad m), cc X w i ^ 2 ≤ 9 / 16 * R := by
    rw [mul_sum]
    refine (sum_le_sum key).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, ← hM]; field_simp
  linarith

end Best
end UCL.Loss
