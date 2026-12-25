import conjectures.ethernet_backoff_stability.Send

/-! The mean change of the potential in the sending part of a step. -/

namespace EthernetBackoff

variable {n : ℕ}

theorem send_nonneg (y : State n) (i) : 0 ≤ sendProb y i := by
  unfold sendProb; split_ifs <;> positivity
theorem send_le (y : State n) (i) : sendProb y i ≤ 1 := by
  unfold sendProb; split_ifs
  · norm_num
  · exact pow_le_one₀ (by norm_num) (by norm_num)

theorem active_of_pick {y : State n} {S : Finset (Fin n)} (h : pick (sendProb y) S ≠ 0) :
    ∀ i ∈ S, (y i).1 ≠ 0 := fun i hi h0 =>
  ne_zero_of_pick h hi (by simp [sendProb, h0])

/-- gain of `2 ^ b` at station `i`, apart from the term `kept` -/
noncomputable def gain (y : State n) (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  if i ∈ S then (if S.erase i = ∅ then -2 ^ (y i).2 else 2 ^ (y i).2) else 0

theorem totB_resolve (y : State n) (S : Finset (Fin n)) (hS : ∀ i ∈ S, (y i).1 ≠ 0) :
    tot gB (resolve y S) - tot gB y = (∑ i, gain y i S) + kept y S := by
  have : ∑ i, gain y i S = ∑ i ∈ S, (if S.erase i = ∅ then -2 ^ (y i).2 else (2 : ℝ) ^ (y i).2) := by
    unfold gain; rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [this, tot_resolve]
  unfold kept
  rw [add_sub_cancel_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiff : S.erase i = ∅ ↔ S = {i} := by
    constructor
    · intro h
      rw [← Finset.insert_erase hi, h]; rfl
    · intro h; rw [h]; simp
  have h0 := hS i hi
  by_cases h : S = {i}
  · have h' : S.erase i = ∅ := hiff.2 h
    simp only [resolve, hi, ite_true, gB, h', h0, ite_false]
    rw [if_pos h]
    by_cases h2 : 2 ≤ (y i).1
    · have : (y i).1 - 1 ≠ 0 := by omega
      simp [this, h2, h]; ring
    · have : (y i).1 - 1 = 0 := by omega
      simp [this, h2]
  · have h' : ¬ S.erase i = ∅ := fun e => h (hiff.1 e)
    simp only [resolve, hi, ite_true, gB, h', h0, ite_false]
    rw [if_neg h]
    simp [h, h0]; ring

theorem EP_gain (y : State n) (i : Fin n) :
    EP (sendProb y) (gain y i) ≤ gA (y i) * (2 * EP (sendProb y) (fun S => (S.card : ℝ)) - 1) := by
  have h := EP_mem (sendProb y) i
    (fun T => if T = ∅ then -(2 : ℝ) ^ (y i).2 else 2 ^ (y i).2)
  have e : gain y i = fun S => if i ∈ S then
      (fun T => if T = ∅ then -(2 : ℝ) ^ (y i).2 else 2 ^ (y i).2) (S.erase i) else 0 := rfl
  rw [e, h]
  by_cases h0 : (y i).1 = 0
  · simp [sendProb, gA, h0]
  · have hw : sendProb y i = (1 / 2) ^ (y i).2 := by simp [sendProb, h0]
    have hp : (0 : ℝ) < 2 ^ (y i).2 := by positivity
    have hm : EP (sendProb y) (fun S => (fun T : Finset (Fin n) =>
          if T = ∅ then -(2 : ℝ) ^ (y i).2 else 2 ^ (y i).2) (S.erase i))
        ≤ EP (sendProb y) (fun S => 2 ^ (y i).2 * (2 * (S.card : ℝ) - 1)) := by
      refine EP_mono (send_nonneg y) (send_le y) fun S _ => ?_
      by_cases hT : S.erase i = ∅
      · simp only [hT, ite_true]
        have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
        nlinarith
      · simp only [hT, ite_false]
        have : 1 ≤ (S.erase i).card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT)
        have h1 : (1 : ℝ) ≤ S.card := by
          exact_mod_cast this.trans (Finset.card_le_card (Finset.erase_subset i S))
        nlinarith
    have hE : EP (sendProb y) (fun S => (2 : ℝ) ^ (y i).2 * (2 * (S.card : ℝ) - 1))
        = 2 ^ (y i).2 * (2 * EP (sendProb y) (fun S => (S.card : ℝ)) - 1) := by
      rw [EP_mul, EP_sub, EP_mul, EP_const]
    rw [hE] at hm
    calc _ ≤ sendProb y i * (2 ^ (y i).2 * (2 * EP (sendProb y) (fun S => (S.card : ℝ)) - 1)) :=
          mul_le_mul_of_nonneg_left hm (send_nonneg y i)
      _ = _ := by
          rw [hw, ← mul_assoc, ← mul_pow]; norm_num [gA, h0]

theorem EP_high (k : ℕ) (y : State n) :
    EP (sendProb y) (high k y) ≤ n * (1 / 2) ^ k := by
  have e : high k y = fun S => ∑ i, (if k ≤ (y i).2 then 1 else 0) * (if i ∈ S then (1 : ℝ) else 0) := by
    funext S; unfold high
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, EP_sum]
  calc _ ≤ ∑ _i : Fin n, ((1 : ℝ) / 2) ^ k := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [EP_mul, EP_ind]
        by_cases hk : k ≤ (y i).2
        · simp only [hk, ite_true, one_mul, sendProb]
          split_ifs
          · positivity
          · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
        · simp only [hk, ite_false, zero_mul]; positivity
    _ = n * (1 / 2) ^ k := by simp

/-- the sending part lowers the potential by `3/4` for each station with a message -/
theorem send_drift {k : ℕ} (hk : 8 * (n : ℝ) ≤ 2 ^ k) (y : State n) :
    EP (sendProb y) (fun S => W k (resolve y S)) ≤ W k y - 3 / 4 * tot gA y := by
  have hA0 := totA_nonneg y
  have h1 : EP (sendProb y) (fun S => W k (resolve y S) - W k y) ≤
      EP (sendProb y) (fun S => (∑ i, gain y i S) +
        (2 * tot gA y * high k y S - 2 * tot gA y * S.card)) := by
    refine EP_mono (send_nonneg y) (send_le y) fun S hS => ?_
    have a := active_of_pick hS
    have b := totB_resolve y S a
    have c := rest_resolve k y S a
    unfold W; linarith
  have h2 : EP (sendProb y) (fun S => ∑ i, gain y i S) ≤
      tot gA y * (2 * EP (sendProb y) (fun S => (S.card : ℝ)) - 1) := by
    rw [EP_sum]; unfold tot; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => EP_gain y i
  have h3 := EP_high k y
  have h4 : (n : ℝ) * (1 / 2) ^ k ≤ 1 / 8 := by
    rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  rw [EP_sub, EP_const, EP_add, EP_sub, EP_mul, EP_mul] at h1
  have h5 : tot gA y * EP (sendProb y) (high k y) ≤ tot gA y * (1 / 8) :=
    mul_le_mul_of_nonneg_left (h3.trans h4) hA0
  change _ ≤ EP (sendProb y) (fun S => ∑ i, gain y i S) +
    (2 * tot gA y * EP (sendProb y) (high k y) - _) at h1
  nlinarith

end EthernetBackoff
