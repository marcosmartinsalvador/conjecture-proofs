import conjectures.hibbard_deletion_coin.Four
import conjectures.hibbard_deletion_coin.Count

/-! What a cell contributes when the old stamp is bounded by the walker `V` of the pair. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The walkers `V`, the key and the next key. -/
def g3 : Fin 3 → Fin 4 := ![1, 2, 3]

/-- The cell `z`, with `V` as the bound. -/
noncomputable def farF4 (l : ℝ) (z : ℤ) (c : Fin n → Fin M) (s : Fin 4 → Walker) : ℝ :=
  farF l z c (s ∘ g3)

/-- The square of the way of `V`. -/
noncomputable def wv (r : ℝ) (s : Fin 4 → Walker) : ℝ := (((s 1).rest : ℝ) / M - r) ^ 2

/-- The square of the way of the key. -/
noncomputable def wa (r : ℝ) (s : Fin 4 → Walker) : ℝ := (((s 2).rest : ℝ) / M - r) ^ 2

lemma cube_le_ex {d : ℝ} (h : 0 ≤ d) : d ^ 3 ≤ 3072 * ex d := by
  have h1 := Real.pow_div_factorial_le_exp (1 / 8 * d) (by positivity) 3
  unfold ex
  have h2 : (1 / 8 * d) ^ 3 / (Nat.factorial 3 : ℝ) = d ^ 3 / 3072 := by
    norm_num [Nat.factorial]; ring
  rw [h2, div_le_iff₀ (by norm_num)] at h1
  linarith

lemma far_alg {t y D κ P Q x : ℝ} (ht : 1 ≤ t) (hy : t ≤ y) (hD : 0 ≤ D) (hx : D ^ 3 ≤ 3072 * x)
    (hP : 0 ≤ P) (hκ : κ ≤ 2 * P + 3 * y ^ 2) (hκ0 : 0 ≤ κ) (hyQ : y ^ 2 ≤ 9 * Q)
    {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u * (3 / y * (8 * y + 16 + 2 * D)) * κ ≤
      78 * (u * (2 * P + 27 * Q)) + 18432 * (2 * (P * x) / t ^ 2 + 3 * x) := by
  have t0 : 0 < t := by linarith
  have y0 : 0 < y := by linarith
  have hx0 : 0 ≤ x := by have : 0 ≤ D ^ 3 := by positivity
                         linarith
  have h1 : 3 / y * (8 * y + 16 + 2 * D) ≤ 78 + 6 * (D / y) ^ 3 := by
    have e : 3 / y * (8 * y + 16 + 2 * D) = 24 + 48 / y + 6 * (D / y) := by field_simp; ring
    rw [e]
    have h2 : 48 / y ≤ 48 := div_le_self (by norm_num) (by linarith)
    have h3 : 0 ≤ D / y := by positivity
    have h4 : D / y ≤ 1 + (D / y) ^ 3 := by
      generalize D / y = q at h3
      nlinarith [mul_nonneg h3 (sq_nonneg (q - 1)), sq_nonneg (q - 1)]
    linarith
  have h5 : (D / y) ^ 3 * κ ≤ 3072 * (2 * (P * x) / t ^ 2 + 3 * x) := by
    have h6 : (D / y) ^ 3 * κ ≤ D ^ 3 / y ^ 3 * (2 * P + 3 * y ^ 2) := by
      rw [div_pow]; gcongr
    have h7 : D ^ 3 / y ^ 3 * (2 * P + 3 * y ^ 2) = D ^ 3 * (2 * P / y ^ 3 + 3 / y) := by
      field_simp
    have h8 : 2 * P / y ^ 3 ≤ 2 * P / t ^ 2 := by
      gcongr
      calc t ^ 2 ≤ y ^ 2 := by gcongr
        _ ≤ y ^ 3 := by nlinarith [sq_nonneg y]
    have h9 : 3 / y ≤ 3 := div_le_self (by norm_num) (by linarith)
    rw [h7] at h6
    refine h6.trans ?_
    calc _ ≤ 3072 * x * (2 * P / t ^ 2 + 3) := by gcongr
      _ = _ := by ring
  have h10 : u * κ ≤ u * (2 * P + 27 * Q) := by gcongr; linarith
  have h11 : 0 ≤ (D / y) ^ 3 * κ := by positivity
  calc _ ≤ u * (78 + 6 * (D / y) ^ 3) * κ := by gcongr
    _ = 78 * (u * κ) + 6 * (u * ((D / y) ^ 3 * κ)) := by ring
    _ ≤ 78 * (u * (2 * P + 27 * Q)) + 6 * (1 * (3072 * (2 * (P * x) / t ^ 2 + 3 * x))) := by
        gcongr
    _ = _ := by ring

lemma cav_far4 (hnM : n ≤ M) {t : ℝ} (ht : 1 ≤ t) (z : ℤ) (k0 : ℝ)
    {A : Fin n → Finset (Fin M)} {s : Fin 4 → Walker} (h : Ok A s) :
    cav A (fun c => farF4 t z c s) ≤ 1 / ((k0 - z / M) ^ 2 + t ^ 2) *
      (78 * (u4 n s * (2 * wa (M := M) k0 s + 27 * wv (M := M) (z / M) s)) +
        18432 * (2 * (wa (M := M) k0 s * ex (DD A s)) / t ^ 2 + 3 * ex (DD A s))) := by
  have hM := M_pos' (M := M)
  have hD := DD_nonneg A s
  have hu := u4_nonneg (n := n) s
  have he := ex_pos (DD A s)
  have w0 : 0 ≤ wv (M := M) (z / M) s := sq_nonneg _
  have w1 : 0 ≤ wa (M := M) k0 s := sq_nonneg _
  have hden : 0 < (k0 - z / M) ^ 2 + t ^ 2 := by positivity
  unfold farF4 farF
  rw [cav_const_mul]
  have e0 : uu n (s ∘ g3) = u4 n s := rfl
  have e1 : (s ∘ g3) 1 = s 2 := rfl
  have e2 : (s ∘ g3) 0 = s 1 := rfl
  rw [e0, e1, e2]
  split_ifs with hc
  swap
  · rw [cav_const h.ne, mul_zero]; positivity
  obtain ⟨h1, h2⟩ := hc
  set v : ℝ := ((s 2).rest : ℝ) with hv
  set y : ℝ := (v - z) / M with hy
  have hy1 : t ≤ y := by rw [hy, le_div_iff₀ hM]; exact h1
  have hy0 : 0 < y := by linarith
  have e1 : v - z = y * M := by rw [hy]; field_simp
  rw [cav_const_mul]
  have h3 := cav_num hnM h.ne (s 2).rest (h := 4 * (v - z)) (by rw [e1]; positivity)
  have h4 := sum_cj_le A s
  simp only [Fintype.card_fin] at h4
  push_cast at h4
  have h5 : cav A (fun c => num c (s 2).rest (4 * (v - z))) ≤ 8 * y + 16 + 2 * DD A s := by
    refine h3.trans ?_
    have : 2 * (4 * (v - z)) / M = 8 * y := by rw [e1]; field_simp; norm_num
    rw [this]; linarith
  have h6 : 3 * M / (v - z) = 3 / y := by rw [e1]; field_simp
  rw [h6]
  have h9 : y ^ 2 ≤ 9 * wv (M := M) (z / M) s := by
    have h10 : y / 3 ≤ |((s 1).rest : ℝ) / M - z / M| := by
      rw [← sub_div, abs_div, abs_of_pos hM, le_div_iff₀ hM]
      calc y / 3 * M = (v - z) / 3 := by rw [e1]; ring
        _ ≤ _ := h2
    have h11 : (y / 3) ^ 2 ≤ |((s 1).rest : ℝ) / M - z / M| ^ 2 := by gcongr
    rw [sq_abs] at h11
    unfold wv
    linarith
  have h13 : (k0 - z / M) ^ 2 + t ^ 2 ≤ 2 * wa (M := M) k0 s + 3 * y ^ 2 := by
    have h12 : k0 - z / M = -(v / M - k0) + y := by rw [hy]; ring
    have h14 : t ^ 2 ≤ y ^ 2 := by gcongr
    have e2 : wa (M := M) k0 s = (v / M - k0) ^ 2 := rfl
    rw [h12, e2]; nlinarith [sq_nonneg (v / M - k0 + y)]
  have h15 := far_alg ht hy1 hD (cube_le_ex hD) w1 h13 hden.le h9 hu (u4_le s)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hden]
  refine le_trans ?_ h15
  gcongr

end Coin
