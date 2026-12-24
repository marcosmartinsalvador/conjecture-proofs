import conjectures.planar_layout_area.Fine

/-! The potential, and how much it falls when a rectangle is cut. -/

noncomputable section

namespace PlanarLayout

open Classical

/-- the main part of the potential of a rectangle with area `A`, sum of weights `s` and size `n` -/
def pf2 (L A s n : ℝ) : ℝ := √L * (n - s ^ 2 / A) + s * √(n / A)

/-- the potential -/
def pf (L A s n : ℝ) : ℝ := pf2 L A s n + 8 * n * Real.logb 2 (1 + n) / √L

variable {ι : Type*}

theorem pf2_ge {L A s n : ℝ} (hL : 1 ≤ L) (hA : 1 ≤ A) (hs : 0 ≤ s) (h : s ^ 2 ≤ A * n) : 0 ≤ n ∧ n ≤ pf2 L A s n := by
  have A0 : 0 < A := by linarith
  have n0 : 0 ≤ n := by by_contra hh; nlinarith [mul_pos A0 (neg_pos.2 (not_le.1 hh)), sq_nonneg s]
  have h1 : s ^ 2 / A ≤ n := by rw [div_le_iff₀ A0]; linarith
  have h2 : s / A ≤ √(n / A) := Real.le_sqrt_of_sq_le (by rw [div_pow, div_le_div_iff₀ (by positivity) A0]; nlinarith)
  have h3 : s ^ 2 / A ≤ s * √(n / A) := by
    calc s ^ 2 / A = s * (s / A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hs
  have h5 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have h6 : 1 * (n - s ^ 2 / A) ≤ √L * (n - s ^ 2 / A) := mul_le_mul_of_nonneg_right h5 (by linarith)
  refine ⟨n0, ?_⟩
  unfold pf2; linarith

/-- the main part is at most `2 √L n` -/
theorem pf2_le {L A s n : ℝ} (hL : 1 ≤ L) (hA : 1 ≤ A) (hs : 0 ≤ s) (h : s ^ 2 ≤ A * n) : pf2 L A s n ≤ 2 * √L * n := by
  have A0 : 0 < A := by linarith
  have n0 := (pf2_ge hL hA hs h).1
  have r1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have h1 : 0 ≤ s ^ 2 / A := by positivity
  have h2 : s * √(n / A) ≤ n := by
    refine abs_le_of_sq_le_sq' ?_ n0 |>.2
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ A0]
    nlinarith
  have h4 : √L * (n - s ^ 2 / A) ≤ √L * n := by gcongr; linarith
  have h5 : n ≤ √L * n := by nlinarith
  unfold pf2; linarith

theorem pf_ge {L A s n : ℝ} (hL : 1 ≤ L) (hA : 1 ≤ A) (hs : 0 ≤ s) (h : s ^ 2 ≤ A * n) : n ≤ pf L A s n := by
  obtain ⟨n0, h1⟩ := pf2_ge hL hA hs h
  have h4 : 0 ≤ 8 * n * Real.logb 2 (1 + n) / √L := by have := Real.logb_nonneg (b := 2) (by norm_num) (by linarith : 1 ≤ 1 + n); positivity
  unfold pf; linarith

/-- the logarithm falls when the size falls -/
theorem lgd {n n' : ℝ} (h0 : 0 ≤ n') (h8 : 8 ≤ n) (h : n' ≤ 2 / 3 * n) : Real.logb 2 (1 + n') ≤ Real.logb 2 (1 + n) - 1 / 2 := by
  have l2 : Real.logb 2 (7071 / 10000 * (1 + n)) = Real.logb 2 (7071 / 10000) + Real.logb 2 (1 + n) := Real.logb_mul (by norm_num) (by linarith)
  have l1 : Real.logb 2 (1 + n') ≤ Real.logb 2 (7071 / 10000 * (1 + n)) := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have l3 : Real.logb 2 (7071 / 10000) ≤ -(1 / 2) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, le_inv_comm₀ (by norm_num) (by positivity)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  linarith

/-- the fall of the main part, with a small error -/
theorem pf2_drop {F : Finset ι} {A' s' n' : ι → ℝ} {L A s n : ℝ} (hL : 1 ≤ L) (hA : 1 ≤ A) (hs : 0 ≤ s) (hn : 0 < n) (h1 : ∀ i ∈ F, 1 ≤ A' i) (h2 : ∀ i ∈ F, 0 ≤ s' i) (h3 : ∀ i ∈ F, s' i ^ 2 ≤ A' i * n' i)
    (e1 : ∑ i ∈ F, A' i = A) (e2 : ∑ i ∈ F, s' i = s) (e3 : ∑ i ∈ F, n' i = n) :
    ∑ i ∈ F, pf2 L (A' i) (s' i) (n' i) + (√L / 2 * ∑ i ∈ F, A' i * (s' i / A' i - s / A) ^ 2 + s * √(n / A) * (1 / 2 * ∑ i ∈ F, A' i / A * (1 - √(n' i / A' i) / √(n / A)) ^ 2)) ≤ pf2 L A s n + n / (2 * √L) := by
  have A0 : 0 < A := by linarith
  have sL : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have sL0 : 0 < √L := by linarith
  have a0 : ∀ i ∈ F, 0 < A' i := fun i hi => by linarith [h1 i hi]
  have n0 : ∀ i ∈ F, 0 ≤ n' i := by
    intro i hi; by_contra hh; nlinarith [mul_pos (a0 i hi) (neg_pos.2 (not_le.1 hh)), sq_nonneg (s' i), h3 i hi]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i ∈ F, A' i * (s' i / A' i - s / A) ^ 2 := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; exact Finset.sum_nonneg fun i hi => mul_nonneg (a0 i hi).le (sq_nonneg _)
  have q1 : ∑ i ∈ F, s' i ^ 2 / A' i = s ^ 2 / A + Q := by
    have : ∀ i ∈ F, A' i * (s' i / A' i - s / A) ^ 2 = s' i ^ 2 / A' i - 2 * (s / A) * s' i + (s / A) ^ 2 * A' i := by
      intro i hi; have := (a0 i hi).ne'; field_simp; ring
    rw [hQ, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2]
    field_simp; ring
  obtain ⟨r, hr⟩ : ∃ r, r = √(n / A) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 (by positivity)
  have r2 : r ^ 2 * A = n := by rw [hr, Real.sq_sqrt (by positivity)]; field_simp
  let r' : ι → ℝ := fun i => √(n' i / A' i)
  have r'2 : ∀ i ∈ F, A' i * r' i ^ 2 = n' i := by
    intro i hi
    change A' i * √(n' i / A' i) ^ 2 = _
    rw [Real.sq_sqrt (div_nonneg (n0 i hi) (a0 i hi).le)]; have := (a0 i hi).ne'; field_simp
  obtain ⟨ν, hν⟩ : ∃ ν, ν = 1 / 2 * ∑ i ∈ F, A' i / A * (1 - r' i / r) ^ 2 := ⟨_, rfl⟩
  have q2 : ∑ i ∈ F, A' i * r' i = r * A * (1 - ν) := by
    have : ∀ i ∈ F, A' i / A * (1 - r' i / r) ^ 2 = 1 / A * A' i - 2 / (A * r) * (A' i * r' i) + 1 / (A * r ^ 2) * n' i := by
      intro i hi; rw [← r'2 i hi]; field_simp; ring
    rw [hν, Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, e1, e3, ← r2]
    field_simp; ring
  have q3 : ∑ i ∈ F, s' i * r' i ≤ s * r * (1 - ν) + (√L / 2 * Q + n / (2 * √L)) := by
    have e : ∀ i ∈ F, s' i * r' i = s / A * (A' i * r' i) + (√(A' i) * (s' i / A' i - s / A)) * (√(A' i) * r' i) := by
      intro i hi
      have h := Real.mul_self_sqrt (a0 i hi).le
      calc s' i * r' i = s / A * (A' i * r' i) + A' i * ((s' i / A' i - s / A) * r' i) := by have := (a0 i hi).ne'; field_simp; ring
        _ = s / A * (A' i * r' i) + (√(A' i) * √(A' i)) * ((s' i / A' i - s / A) * r' i) := by rw [h]
        _ = _ := by ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, q2]
    have b1 : s / A * (r * A * (1 - ν)) = s * r * (1 - ν) := by field_simp
    rw [b1]
    refine add_le_add le_rfl ?_
    have b2 : ∀ i ∈ F, (√(A' i) * (s' i / A' i - s / A)) * (√(A' i) * r' i) ≤ √L / 2 * (A' i * (s' i / A' i - s / A) ^ 2) + 1 / (2 * √L) * n' i := by
      intro i hi
      have h := Real.mul_self_sqrt (a0 i hi).le
      rw [← r'2 i hi]
      have h5 : 0 ≤ (√L * (√(A' i) * (s' i / A' i - s / A)) - √(A' i) * r' i) ^ 2 / (2 * √L) := by positivity
      have h6 : (√L * (√(A' i) * (s' i / A' i - s / A)) - √(A' i) * r' i) ^ 2 / (2 * √L) = √L / 2 * ((√(A' i) * √(A' i)) * (s' i / A' i - s / A) ^ 2) + 1 / (2 * √L) * ((√(A' i) * √(A' i)) * r' i ^ 2) - (√(A' i) * (s' i / A' i - s / A)) * (√(A' i) * r' i) := by
        field_simp; ring
      rw [h6, h] at h5; linarith
    refine (Finset.sum_le_sum b2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e3, hQ]; ring
  have tot : ∑ i ∈ F, pf2 L (A' i) (s' i) (n' i) = √L * (n - (s ^ 2 / A + Q)) + ∑ i ∈ F, s' i * r' i := by
    unfold pf2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, e3, q1]
  have hνe : (1 / 2 * ∑ i ∈ F, A' i / A * (1 - √(n' i / A' i) / √(n / A)) ^ 2) = ν := by rw [hν, hr]
  rw [tot, hνe, ← hQ, ← hr]
  unfold pf2
  rw [← hr]
  have e6 : √L * (n - (s ^ 2 / A + Q)) = √L * (n - s ^ 2 / A) - 2 * (√L / 2 * Q) := by ring
  rw [e6]
  have e7 : s * r * (1 - ν) = s * r - s * r * ν := by ring
  rw [e7] at q3
  linarith

/-- **The fall of the potential.** -/
theorem pf_drop {F : Finset ι} {A' s' n' : ι → ℝ} {L A s n : ℝ} (hL : 1 ≤ L) (hA : 1 ≤ A) (hs : 0 ≤ s) (hn : 8 ≤ n) (h1 : ∀ i ∈ F, 1 ≤ A' i) (h2 : ∀ i ∈ F, 0 ≤ s' i) (h3 : ∀ i ∈ F, s' i ^ 2 ≤ A' i * n' i)
    (e1 : ∑ i ∈ F, A' i = A) (e2 : ∑ i ∈ F, s' i = s) (e3 : ∑ i ∈ F, n' i = n) (h4 : ∀ i ∈ F, n' i ≤ 2 / 3 * n) :
    ∑ i ∈ F, pf L (A' i) (s' i) (n' i) + (√L / 2 * ∑ i ∈ F, A' i * (s' i / A' i - s / A) ^ 2 + s * √(n / A) * (1 / 2 * ∑ i ∈ F, A' i / A * (1 - √(n' i / A' i) / √(n / A)) ^ 2) + n / (2 * √L)) ≤ pf L A s n := by
  have sL : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have sL0 : 0 < √L := by linarith
  have d := pf2_drop hL hA hs (by linarith) h1 h2 h3 e1 e2 e3
  have q4 : ∑ i ∈ F, 8 * n' i * Real.logb 2 (1 + n' i) / √L ≤ 8 * n * Real.logb 2 (1 + n) / √L - 4 * (n / √L) := by
    have : ∀ i ∈ F, 8 * n' i * Real.logb 2 (1 + n' i) / √L ≤ (8 * (Real.logb 2 (1 + n) - 1 / 2) / √L) * n' i := by
      intro i hi
      have k := (pf2_ge hL (h1 i hi) (h2 i hi) (h3 i hi)).1
      calc 8 * n' i * Real.logb 2 (1 + n' i) / √L ≤ 8 * n' i * (Real.logb 2 (1 + n) - 1 / 2) / √L := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lgd k hn (h4 i hi)) (by linarith)) sL0.le
        _ = _ := by ring
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, e3]; ring
  have e5 : n / (2 * √L) = 1 / 2 * (n / √L) := by field_simp
  have x0 : 0 ≤ n / √L := by positivity
  unfold pf
  rw [Finset.sum_add_distrib]
  rw [e5] at d ⊢
  linarith

/-- the potential that is used: small parts are finished -/
def pt (c5 L A s n : ℝ) : ℝ := if n ≤ c5 * L then 0 else pf L A s n

theorem pt_nonneg {c5 L A s n : ℝ} (hL : 1 ≤ L) (hA : 1 ≤ A) (hs : 0 ≤ s) (h : s ^ 2 ≤ A * n) (hn : 0 ≤ n) : 0 ≤ pt c5 L A s n := by
  unfold pt; split_ifs
  · exact le_rfl
  · exact hn.trans (pf_ge hL hA hs h)

/-- the fall, with the finished parts -/
theorem pt_drop {F : Finset ι} {A' s' n' : ι → ℝ} {c5 L A s n : ℝ} (hL : 1 ≤ L) (hA : 1 ≤ A) (hs : 0 ≤ s) (hc : 0 ≤ c5) (hn : c5 * L < n) (h8 : 8 ≤ n) (h1 : ∀ i ∈ F, 1 ≤ A' i) (h2 : ∀ i ∈ F, 0 ≤ s' i) (h3 : ∀ i ∈ F, s' i ^ 2 ≤ A' i * n' i)
    (e1 : ∑ i ∈ F, A' i = A) (e2 : ∑ i ∈ F, s' i = s) (e3 : ∑ i ∈ F, n' i = n) (h4 : ∀ i ∈ F, n' i ≤ 2 / 3 * n) :
    ∑ i ∈ F, pt c5 L (A' i) (s' i) (n' i) + (√L / 2 * ∑ i ∈ F, A' i * (s' i / A' i - s / A) ^ 2 + s * √(n / A) * (1 / 2 * ∑ i ∈ F, A' i / A * (1 - √(n' i / A' i) / √(n / A)) ^ 2) + n / (2 * √L)
      + ∑ i ∈ F.filter (fun i => n' i ≤ c5 * L), n' i) ≤ pt c5 L A s n := by
  have n0 : 0 < n := lt_of_le_of_lt (by positivity) hn
  have := pf_drop hL hA hs h8 h1 h2 h3 e1 e2 e3 h4
  have e : pt c5 L A s n = pf L A s n := if_neg (not_le.2 hn)
  rw [e]
  have k : ∑ i ∈ F, pt c5 L (A' i) (s' i) (n' i) + ∑ i ∈ F.filter (fun i => n' i ≤ c5 * L), n' i ≤ ∑ i ∈ F, pf L (A' i) (s' i) (n' i) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    unfold pt
    split_ifs
    · rw [zero_add]; exact pf_ge hL (h1 i hi) (h2 i hi) (h3 i hi)
    · rw [add_zero]
  linarith

/-- the fall pays if one of the three reasons holds -/
theorem pays {L a2 b n Q ν f β : ℝ} (hL : 1 ≤ L) (hn : 0 ≤ n) (hb : 0 ≤ b) (a0 : 0 ≤ a2) (ha : b ^ 2 ≤ a2 * n) (hbn : b ≤ n) (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hQ : 0 ≤ Q) (hν : 0 ≤ ν) (hf : 0 ≤ f)
    (h : β * a2 ≤ Q ∨ β ≤ ν ∨ β * n ≤ f) : β / 4 * (b + n / √L) ≤ √L / 2 * Q + b * ν + n / (2 * √L) + f := by
  have sL : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have sL0 : 0 < √L := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = n / √L := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have e : n / (2 * √L) = x / 2 := by rw [hx]; field_simp
  have xn : x ≤ n := by rw [hx]; exact div_le_self hn sL
  rw [← hx, e]
  have p1 : 0 ≤ √L / 2 * Q := by positivity
  have p2 : 0 ≤ b * ν := mul_nonneg hb hν
  have p3 : β * x ≤ 1 * x := mul_le_mul_of_nonneg_right hβ' x0
  have p4 : β * b ≤ 1 * b := mul_le_mul_of_nonneg_right hβ' hb
  rcases h with h | h | h
  · have k1 : b ≤ (√L * a2 + x) / 2 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have : a2 * n = (√L * a2) * x := by rw [hx]; field_simp
      nlinarith [sq_nonneg (√L * a2 - x)]
    have k2 : √L / 2 * (β * a2) ≤ √L / 2 * Q := mul_le_mul_of_nonneg_left h (by positivity)
    have k3 : β * b ≤ β * ((√L * a2 + x) / 2) := mul_le_mul_of_nonneg_left k1 hβ
    have k4 : 0 ≤ β * (√L * a2) := by positivity
    nlinarith
  · have k1 : b * β ≤ b * ν := mul_le_mul_of_nonneg_left h hb
    have k4 : 0 ≤ β * b := by positivity
    nlinarith
  · have k1 : β * b ≤ β * n := mul_le_mul_of_nonneg_left hbn hβ
    have k4 : 0 ≤ β * b := by positivity
    nlinarith

end PlanarLayout
