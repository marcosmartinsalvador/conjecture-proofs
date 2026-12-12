import conjectures.queue_by_stack.Bridge3
import conjectures.queue_by_stack.Cald3

/-!
# Calderón's estimate on step functions, part 2: real values

For real step functions `v`, `u` on the cells of `e`, with `a = jumpR v`, `b = jumpR u`,
`X = ∑ cellWidth · v⁴`, `Y = ∑ cellWidth · u⁴`:

* `∑ⱼ cellWidth e j · (tcell e a b j)² ≤ 174 π² (X + Y)` (`Bridge3.sum_width_tcell_sq_le`,
  `Cald3.tfun_sq_integral_le`, `Bridge1.integral_stepR_pow`);
* replacing `(v, u)` by `(t v, u / t)` leaves `tcell` unchanged, so the left side is at most
  `174 π² (t⁴ X + Y / t⁴)` for every `t > 0`, hence at most `348 π² √(X Y)`;
* by `Bridge3.sum_eq_sum_tcell` and the Cauchy–Schwarz inequality (cells of width `0` do not
  contribute, since `B` does not change across them),
  `|∑ₖ ∑ₗ a k b l (B k - B l) log |e k - e l|| ≤ √(∑ (ΔB)² / width) · √(∑ width · tcell²)`.

Since `√348 · π < 60`, the constant `60` works.
-/

namespace QueueByStack.Analysis

open Complex

noncomputable section

namespace Bridge4

theorem sum_width_tcell_sq_le_add {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e)
    (u v : Fin N → ℝ) :
    ∑ j : Fin N, cellWidth e j * tcell e (jumpR v) (jumpR u) j ^ 2 ≤
      174 * Real.pi ^ 2 *
        ((∑ j, cellWidth e j * v j ^ 4) + ∑ j, cellWidth e j * u j ^ 4) := by
  calc ∑ j : Fin N, cellWidth e j * tcell e (jumpR v) (jumpR u) j ^ 2
      ≤ ∫ x : ℝ, tfun e (jumpR v) (jumpR u) x ^ 2 :=
        Bridge3.sum_width_tcell_sq_le e he _ _
    _ ≤ 174 * Real.pi ^ 2 *
          ((∫ x : ℝ, stepR e (jumpR v) x ^ 4) + ∫ x : ℝ, stepR e (jumpR u) x ^ 4) :=
        Cald3.tfun_sq_integral_le e _ _ (Bridge1.sum_jumpR v) (Bridge1.sum_jumpR u)
    _ = _ := by
        rw [Bridge1.integral_stepR_pow e he v 4 (by norm_num),
          Bridge1.integral_stepR_pow e he u 4 (by norm_num)]

private theorem tcell_scale {N : ℕ} (e a b : Fin (N + 1) → ℝ) (s : ℝ) (hs : s ≠ 0)
    (j : Fin N) :
    tcell e (fun k => s * a k) (fun k => s⁻¹ * b k) j = tcell e a b j := by
  unfold tcell
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  field_simp

private theorem real_amgm {L K X Y : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : ∀ r : ℝ, 0 < r → L ≤ K * (r * X + Y / r)) :
    L ≤ 2 * K * Real.sqrt (X * Y) := by
  rcases hX.eq_or_lt with hX0 | hXp
  · subst hX0
    simp only [zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hL
    rw [not_le] at hL
    have hKY : 0 ≤ K * Y := mul_nonneg hK hY
    have hr : 0 < (K * Y + 1) / L := by positivity
    have := h _ hr
    rw [mul_zero, zero_add, div_div_eq_mul_div] at this
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at this
    nlinarith
  rcases hY.eq_or_lt with hY0 | hYp
  · subst hY0
    simp only [mul_zero, Real.sqrt_zero]
    by_contra hL
    rw [not_le] at hL
    have hKX : 0 ≤ K * X := mul_nonneg hK hX
    have hr : 0 < L / (K * X + 1) := by positivity
    have := h _ hr
    rw [zero_div, add_zero] at this
    have h2 : K * (L / (K * X + 1) * X) = L * (K * X) / (K * X + 1) := by ring
    rw [h2, le_div_iff₀ (by positivity)] at this
    nlinarith
  have hsX := Real.sqrt_pos.mpr hXp
  have hsY := Real.sqrt_pos.mpr hYp
  have hr : 0 < Real.sqrt Y / Real.sqrt X := div_pos hsY hsX
  have := h _ hr
  have hX2 : X = Real.sqrt X ^ 2 := (Real.sq_sqrt hX).symm
  have hY2 : Y = Real.sqrt Y ^ 2 := (Real.sq_sqrt hY).symm
  have key : ∀ a b : ℝ, 0 < a → 0 < b → b / a * a ^ 2 + b ^ 2 / (b / a) = 2 * (a * b) := by
    intro a b ha hb
    field_simp
    ring
  have e1 : Real.sqrt Y / Real.sqrt X * X + Y / (Real.sqrt Y / Real.sqrt X) =
      2 * (Real.sqrt X * Real.sqrt Y) := by
    have := key _ _ hsX hsY
    rwa [← hX2, ← hY2] at this
  rw [e1] at this
  rw [Real.sqrt_mul hX]
  linarith

theorem sum_width_tcell_sq_le_sqrt {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e)
    (u v : Fin N → ℝ) :
    ∑ j : Fin N, cellWidth e j * tcell e (jumpR v) (jumpR u) j ^ 2 ≤
      348 * Real.pi ^ 2 *
        Real.sqrt ((∑ j, cellWidth e j * v j ^ 4) * ∑ j, cellWidth e j * u j ^ 4) := by
  have hw := Bridge1.cellWidth_nonneg he
  have hX : 0 ≤ ∑ j, cellWidth e j * v j ^ 4 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  have hY : 0 ≤ ∑ j, cellWidth e j * u j ^ 4 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  have hK : (0 : ℝ) ≤ 174 * Real.pi ^ 2 := by positivity
  have h348 : (348 : ℝ) * Real.pi ^ 2 = 2 * (174 * Real.pi ^ 2) := by ring
  rw [h348]
  refine real_amgm hK hX hY fun r hr => ?_
  set s := Real.sqrt (Real.sqrt r) with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hr)
  have hs4 : s ^ 4 = r := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this, hs_def, Real.sq_sqrt (Real.sqrt_nonneg r), Real.sq_sqrt hr.le]
  have hmain := sum_width_tcell_sq_le_add e he (fun j => s⁻¹ * u j) (fun j => s * v j)
  have hT : ∀ j : Fin N, tcell e (jumpR fun j => s * v j) (jumpR fun j => s⁻¹ * u j) j =
      tcell e (jumpR v) (jumpR u) j := by
    intro j
    have h1 : (jumpR fun j => s * v j) = fun k => s * jumpR v k :=
      funext fun k => Bridge1.jumpR_const_mul s v k
    have h2 : (jumpR fun j => s⁻¹ * u j) = fun k => s⁻¹ * jumpR u k :=
      funext fun k => Bridge1.jumpR_const_mul s⁻¹ u k
    rw [h1, h2]
    exact tcell_scale e _ _ s hs.ne' j
  simp only [hT] at hmain
  have hsv : ∑ j, cellWidth e j * (s * v j) ^ 4 = r * ∑ j, cellWidth e j * v j ^ 4 := by
    rw [Finset.mul_sum, ← hs4]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsu : ∑ j, cellWidth e j * (s⁻¹ * u j) ^ 4 = (∑ j, cellWidth e j * u j ^ 4) / r := by
    rw [Finset.sum_div, ← hs4]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [hsv, hsu] at hmain
  exact hmain

private theorem sq_div_sqrt (x w : ℝ) (hw : 0 ≤ w) :
    (x / Real.sqrt w) ^ 2 = x ^ 2 / w := by
  rw [div_pow, Real.sq_sqrt hw]

private theorem rpow_quarter_sq (X : ℝ) (hX : 0 ≤ X) :
    (X ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt X := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hX]
  norm_num

private theorem pi_sq_bound : 348 * Real.pi ^ 2 ≤ 3600 := by
  have h1 := Real.pi_lt_d2
  have h0 := Real.pi_pos
  nlinarith

theorem calderon_real {N : ℕ} (e : Fin (N + 1) → ℝ) (he : Monotone e) (u v : Fin N → ℝ)
    (B : Fin (N + 1) → ℝ) (hB : ∀ j : Fin N, cellWidth e j = 0 → B j.succ = B j.castSucc) :
    |∑ k, ∑ l, jumpR v k * jumpR u l * ((B k - B l) * Real.log |e k - e l|)| ≤
      60 * (∑ j, cellWidth e j * v j ^ 4) ^ (1 / 4 : ℝ) *
          (∑ j, cellWidth e j * u j ^ 4) ^ (1 / 4 : ℝ) *
        Real.sqrt (∑ j : Fin N, (B j.succ - B j.castSucc) ^ 2 / cellWidth e j) := by
  have hw := Bridge1.cellWidth_nonneg he
  set X := ∑ j, cellWidth e j * v j ^ 4 with hX_def
  set Y := ∑ j, cellWidth e j * u j ^ 4 with hY_def
  have hX : 0 ≤ X := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by positivity)
  set t := tcell e (jumpR v) (jumpR u) with ht
  set S := ∑ j : Fin N, (B j.succ - B j.castSucc) ^ 2 / cellWidth e j with hS_def
  set T := ∑ j : Fin N, cellWidth e j * t j ^ 2 with hT_def
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j)
  rw [Bridge3.sum_eq_sum_tcell e (jumpR v) (jumpR u) B]
  -- split each term
  have hsplit : ∀ j : Fin N, (B j.succ - B j.castSucc) * t j =
      ((B j.succ - B j.castSucc) / Real.sqrt (cellWidth e j)) *
        (Real.sqrt (cellWidth e j) * t j) := by
    intro j
    rcases (hw j).eq_or_lt with h0 | hp
    · rw [hB j h0.symm]
      simp
    · have : Real.sqrt (cellWidth e j) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
      field_simp
  rw [Finset.sum_congr rfl fun j _ => hsplit j]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j => (B j.succ - B j.castSucc) / Real.sqrt (cellWidth e j))
    (fun j => Real.sqrt (cellWidth e j) * t j)
  have hf : ∑ j, ((B j.succ - B j.castSucc) / Real.sqrt (cellWidth e j)) ^ 2 = S :=
    Finset.sum_congr rfl fun j _ => sq_div_sqrt _ _ (hw j)
  have hg : ∑ j, (Real.sqrt (cellWidth e j) * t j) ^ 2 = T :=
    Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hw j)]
  rw [hf, hg] at hCS
  have h1 := Real.abs_le_sqrt hCS
  rw [Real.sqrt_mul hS] at h1
  -- bound √T
  have hT1 : T ≤ 348 * Real.pi ^ 2 * Real.sqrt (X * Y) := sum_width_tcell_sq_le_sqrt e he u v
  have hT2 : T ≤ (60 * X ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ)) ^ 2 := by
    have e2 : (60 * X ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ)) ^ 2 = 3600 * Real.sqrt (X * Y) := by
      rw [mul_pow, mul_pow, rpow_quarter_sq X hX, rpow_quarter_sq Y hY, Real.sqrt_mul hX]
      ring
    rw [e2]
    exact hT1.trans (mul_le_mul_of_nonneg_right pi_sq_bound (Real.sqrt_nonneg _))
  have hP : 0 ≤ 60 * X ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by positivity
  have hT3 : Real.sqrt T ≤ 60 * X ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
    calc Real.sqrt T ≤ Real.sqrt ((60 * X ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt hT2
      _ = _ := Real.sqrt_sq hP
  calc _ ≤ Real.sqrt S * Real.sqrt T := h1
    _ ≤ Real.sqrt S * (60 * X ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hT3 (Real.sqrt_nonneg _)
    _ = _ := by ring

end Bridge4

end

end QueueByStack.Analysis
