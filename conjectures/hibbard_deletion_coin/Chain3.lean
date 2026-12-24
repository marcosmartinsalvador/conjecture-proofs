import conjectures.hibbard_deletion_coin.Chain2

/-! The square of the way of `V` in `w` updates, also when it stops at the end of the line. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- The factor of what is known in the bounds for `V`. -/
noncomputable def qV : ℝ := 1 / 34

/-- The compensation in the potential. -/
noncomputable def aV : ℝ := 10 ^ 9 * (1 + 1 / (1 / 68))

lemma aV_pos : 0 < aV := by unfold aV; norm_num

lemma two_add_sq {d : ℝ} (hd : 0 ≤ d) : (2 + d) ^ 2 ≤ 4 * 69 ^ 2 * Real.exp (qV * d) := by
  have h1 := pow_le_fx (θ := qV) (by unfold qV; norm_num) hd 1
  unfold qV at *
  norm_num at h1
  have h2 : (2 + d) ^ 2 ≤ 4 * (1 + d) ^ 2 := by nlinarith
  refine h2.trans ?_
  calc 4 * (1 + d) ^ 2 ≤ 4 * (4761 * Real.exp (1 / 34 * d)) := by linarith
    _ = _ := by ring

lemma pot_ge {x X W K R z : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R) (h : |X - x| ≤ K) :
    (x - z) ^ 2 ≤ 2 * (max (X + W - z) 0 ^ 2 + (max (z - (X + -W)) 0 ^ 2 + R)) + 2 * K ^ 2 := by
  rw [abs_le] at h
  have h1 := le_max_left (X + W - z) 0
  have h2 := le_max_right (X + W - z) 0
  have h3 := le_max_left (z - (X + -W)) 0
  have h4 := le_max_right (z - (X + -W)) 0
  generalize max (X + W - z) 0 = p at *
  generalize max (z - (X + -W)) 0 = q at *
  rcases le_total z x with hz | hz
  · have h5 : x - z ≤ p + K := by linarith [h.1]
    have h6 : (x - z) ^ 2 ≤ (p + K) ^ 2 := pow_le_pow_left₀ (by linarith) h5 2
    nlinarith [sq_nonneg (p - K), sq_nonneg q]
  · have h5 : z - x ≤ q + K := by linarith [h.2]
    have h6 : (z - x) ^ 2 ≤ (q + K) ^ 2 := pow_le_pow_left₀ (by linarith) h5 2
    nlinarith [sq_nonneg (q - K), sq_nonneg p]

lemma pot_le {x X W K R z : ℝ} (hW : 0 ≤ W) (h : |X - x| ≤ K) :
    max (X + W - z) 0 ^ 2 + (max (z - (X + -W)) 0 ^ 2 + R) ≤
      4 * (x - z) ^ 2 + 8 * K ^ 2 + 8 * W ^ 2 + R := by
  have hK : 0 ≤ K := (abs_nonneg _).trans h
  rw [abs_le] at h
  have h1 : max (X + W - z) 0 ≤ |x - z| + (K + W) :=
    max_le (by linarith [h.2, le_abs_self (x - z)]) (by positivity)
  have h2 : max (z - (X + -W)) 0 ≤ |x - z| + (K + W) :=
    max_le (by linarith [h.1, neg_abs_le (x - z)]) (by positivity)
  have h3 := pow_le_pow_left₀ (le_max_right (X + W - z) 0) h1 2
  have h4 := pow_le_pow_left₀ (le_max_right (z - (X + -W)) 0) h2 2
  have h5 := sq_abs (x - z)
  nlinarith [sq_nonneg (|x - z| - (K + W)), sq_nonneg (K - W)]

lemma Ph_ge (hn : 16 ≤ n) (hnM : n ≤ M) (out : ℤ → Bool) (r : ℕ) (z : ℝ) {e : Bool}
    {A : Fin n → Finset (Fin M)} {s : Fin 2 → Walker} (h : PC 0 1 e A s) :
    ((s 1).loc / M - z) ^ 2 ≤ 2 * Ph out e (1 / 68) aV z r A s + 10 ^ 17 * fx qV A s := by
  have h1 := XX_near hn hnM out r h.ok
  have hD := DD_nonneg A s
  have h2 := two_add_sq hD
  have h3 := RR_nonneg (by omega) out (1 / 68) aV r A s h
  have h4 : 0 ≤ occ out e r (fx (1 / 68)) A s :=
    occ_nonneg (by omega) out r (fun A s _ => (fx_pos _ A s).le) h
  have h5 : 0 ≤ aV * occ out e r (fx (1 / 68)) A s := mul_nonneg aV_pos.le h4
  have h6 : (1000000 * (2 + DD A s)) ^ 2 ≤ 2 * 10 ^ 16 * fx qV A s := by
    change _ ≤ _ * fx qV A s at h2
    have := fx_pos qV A s
    rw [mul_pow]; nlinarith
  have hf := fx_pos qV A s
  have h7 := pot_ge (z := z) h5 h3 h1
  unfold Ph YY
  rw [neg_mul]
  linarith

set_option maxHeartbeats 1000000 in
/-- The potential is of the right size. -/
lemma Ph_le : ∃ N : ℕ, ∃ C : ℝ, 4 * L0 + 4 ≤ N ∧ 1 ≤ C ∧ ∀ (n M : ℕ) [NeZero n] [NeZero M],
    N ≤ n → n ≤ M → ∀ (out : ℤ → Bool) (e : Bool) (r : ℕ) (z : ℝ) (A : Fin n → Finset (Fin M))
      (s : Fin 2 → Walker), PC 0 1 e A s →
        Ph out e (1 / 68) aV z r A s ≤ 4 * ((s 1).loc / M - z) ^ 2 + C * (r / n + fx qV A s) := by
  obtain ⟨N1, C1, hN1, hC1, h1⟩ := contacts (θ := 1 / 68) (by norm_num) (by norm_num)
  obtain ⟨N2, C2, hN2, hC2, h2⟩ := contacts (θ := qV) (by unfold qV; norm_num) (by unfold qV; norm_num)
  have hq : 2 * (1 / 68 : ℝ) = qV := by unfold qV; norm_num
  have hKd : 0 ≤ Kd 2 1 := Kd_nonneg 2 zero_le_one
  have hCv : 0 ≤ Cvr (1 / 68) := by unfold Cvr; positivity
  have ha := aV_pos
  refine ⟨max N1 N2, 1 + (16 * 10 ^ 16 + 16 * aV ^ 2 * (C1 ^ 2 + 1) + 4 * Cvr (1 / 68) * (1 + Kd 2 1) +
    16 * aV ^ 2 * C1 * (C1 + 1) + 8 * aV ^ 2 * Real.exp 3 * (C2 + 1)) * 2,
    hN1.trans (le_max_left _ _), by
      have := Real.exp_pos 3
      have : 0 ≤ (16 * 10 ^ 16 + 16 * aV ^ 2 * (C1 ^ 2 + 1) + 4 * Cvr (1 / 68) * (1 + Kd 2 1) +
        16 * aV ^ 2 * C1 * (C1 + 1) + 8 * aV ^ 2 * Real.exp 3 * (C2 + 1)) * 2 := by positivity
      linarith, ?_⟩
  intro n M _ _ hN hnM out e r z A s h
  have hN1' := (le_max_left _ _).trans hN
  have hN2' := (le_max_right _ _).trans hN
  have hn : 16 ≤ n := by have : 10 ^ 7 = L0 := rfl; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_neZero n
  have hn3 : 3 ≤ n := by omega
  have ht := tt_pos n r
  have ht2 := tt_sq n r
  have hW := h1 n M hN1' hnM out e r A s h
  have hW2 := h2 n M hN2' hnM out e r A s h
  have hR := RR_le hn hnM (θ := 1 / 68) (by norm_num) (by norm_num) out (a := aV)
    (B := C1 * tt n r) r (e := e) (fun r' hr' A s h => (h1 n M hN1' hnM out e r' A s h).trans (by
      have := tt_mono n hr'
      gcongr)) r le_rfl A s h
  have hS := sum_fx hn3 (tr := true) out 0 1 e (θ := 1 / 68) (R := 1) (by norm_num) (by norm_num)
    le_rfl r h.ok h.wf
  simp only [Fintype.card_fin, div_one] at hS
  change sfx out e (1 / 68) r A s ≤ _ at hS
  have hx := XX_near hn hnM out r h.ok
  have hD := DD_nonneg A s
  have h3 := two_add_sq hD
  have h4 : 0 ≤ occ out e r (fx (1 / 68)) A s :=
    occ_nonneg hn3 out r (fun A s _ => (fx_pos _ A s).le) h
  have h5 : 0 ≤ aV * occ out e r (fx (1 / 68)) A s := mul_nonneg aV_pos.le h4
  have h6 : (1000000 * (2 + DD A s)) ^ 2 ≤ 2 * 10 ^ 16 * fx qV A s := by
    change _ ≤ _ * fx qV A s at h3
    have := fx_pos qV A s
    rw [mul_pow]; nlinarith
  have h7 := pot_le (R := RR out e (1 / 68) aV r A s) (z := z) h5 hx
  unfold Ph YY
  rw [neg_mul]
  refine h7.trans ?_
  rw [hq] at hR
  have hf2 := fx_two (1 / 68) A s
  rw [hq] at hf2
  have hf1 := one_le_fx (θ := 1 / 68) (by norm_num) A s
  have hf : 1 ≤ fx qV A s := by rw [← hf2]; nlinarith
  have hff : fx (1 / 68) A s ≤ fx qV A s := by rw [← hf2]; nlinarith
  set u : ℝ := r / n with hu
  have hu0 : 0 ≤ u := by positivity
  set f := fx (1 / 68) A s
  set f2 := fx qV A s
  set t := tt n r
  set W := occ out e r (fx (1 / 68)) A s
  set W2 := occ out e r (fx qV) A s
  set S := sfx out e (1 / 68) r A s
  set R := RR out e (1 / 68) aV r A s
  have ht1 : 1 ≤ t := one_le_tt n r
  clear_value u f f2 t W W2 S R
  clear h7 hx h3 h1 h2
  have htt : t ≤ 1 + u := by nlinarith
  -- the squares of the number of contacts
  have i1 : W ^ 2 ≤ 2 * (C1 ^ 2 + 1) * (2 * (u + f2)) := by
    have : W ^ 2 ≤ (C1 * t + f) ^ 2 := pow_le_pow_left₀ h4 hW 2
    have h8 : (C1 * t + f) ^ 2 ≤ 2 * (C1 ^ 2 * t ^ 2 + f ^ 2) := by
      nlinarith [sq_nonneg (C1 * t - f)]
    rw [ht2, hf2] at h8
    nlinarith [sq_nonneg C1]
  have i2 : t * W ≤ (C1 + 1) * (2 * (u + f2)) := by
    have h8 : t * W ≤ t * (C1 * t + f) := by gcongr
    have h9 : t * f ≤ t ^ 2 + f ^ 2 := by nlinarith [sq_nonneg (t - f), sq_nonneg t, sq_nonneg f]
    rw [ht2, hf2] at h9
    have h10 : t * (C1 * t + f) = C1 * (u + 1) + t * f := by rw [← ht2]; ring
    rw [h10] at h8
    nlinarith
  have i3 : W2 ≤ (C2 + 1) * (2 * (u + f2)) := by nlinarith
  have i4 : S ≤ (1 + Kd 2 1) * (2 * (u + f2)) := by
    have k1 : 0 ≤ Kd 2 1 * u := mul_nonneg hKd hu0
    have k2 : 0 ≤ Kd 2 1 * f2 := mul_nonneg hKd (by linarith)
    linarith
  have ha2 : 0 ≤ aV ^ 2 := sq_nonneg _
  have hE := Real.exp_pos 3
  have j1 := mul_le_mul_of_nonneg_left i1 (by positivity : 0 ≤ 8 * aV ^ 2)
  have j2 := mul_le_mul_of_nonneg_left i2 (by positivity : 0 ≤ 8 * aV ^ 2 * C1)
  have j3 := mul_le_mul_of_nonneg_left i3 (by positivity : 0 ≤ 8 * aV ^ 2 * Real.exp 3)
  have j4 := mul_le_mul_of_nonneg_left i4 (by positivity : 0 ≤ 4 * Cvr (1 / 68))
  have j5 : 0 ≤ 4 * aV ^ 2 * W ^ 2 := by positivity
  have j6 : 0 ≤ 8 * aV ^ 2 * C1 * ((C1 + 1) * (2 * (u + f2))) := by positivity
  have e1 : (aV * W) ^ 2 = aV ^ 2 * W ^ 2 := by ring
  rw [e1]
  linarith

end Coin
