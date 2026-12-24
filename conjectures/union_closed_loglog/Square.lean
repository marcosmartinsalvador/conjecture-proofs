import conjectures.union_closed_loglog.Family
import conjectures.union_closed_loglog.Traces

/-! The sum of the squares of the conditional entropies is `O(q log (q + 1))`. -/

namespace UCL
open Finset Real

section numbers

/-- from `M ≤ B log (M + 1)` -/
lemma le_of_le_log {M B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B) (h : M ≤ B * log (M + 1)) :
    M ≤ 2 * B * log (2 * B) := by
  have hB0 : 0 < B := by linarith
  have h1 := log_le_sub_one_of_pos (show 0 < (M + 1) / (2 * B) by positivity)
  rw [log_div (by positivity) (by positivity)] at h1
  have h2 : B * log (M + 1) ≤ B * ((M + 1) / (2 * B) - 1 + log (2 * B)) :=
    mul_le_mul_of_nonneg_left (by linarith) hB0.le
  have h3 : B * ((M + 1) / (2 * B) - 1 + log (2 * B)) = (M + 1) / 2 - B + B * log (2 * B) := by
    field_simp
  linarith

lemma sum_geo (J : ℕ) : ∑ j ∈ range J, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2) ^ J := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; ring

lemma sum_geo' (J : ℕ) : ∑ j ∈ range J, ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ (j + 1) =
    2 - (J + 2) * (1 / 2) ^ J := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_range_succ, ih]; push_cast; ring

/-- a number of `[0,1]` squared, by its size -/
lemma sq_le_levels {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (J : ℕ) :
    a ^ 2 ≤ ∑ j ∈ range J, (if (1 / 2 : ℝ) ^ (j + 1) < a then 4 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 else 0) +
      ((1 / 2) ^ J) ^ 2 := by
  induction J with
  | zero => simp only [range_zero, sum_empty, pow_zero]; nlinarith
  | succ J ih =>
    rw [sum_range_succ]
    by_cases h : (1 / 2 : ℝ) ^ (J + 1) < a
    · rw [ite_eq_left h]
      have e : 4 * ((1 / 2 : ℝ) ^ (J + 1)) ^ 2 = ((1 / 2) ^ J) ^ 2 := by ring
      have : 0 ≤ ((1 / 2 : ℝ) ^ (J + 1)) ^ 2 := by positivity
      rw [e]; linarith
    · have h2 := not_lt.1 h
      have h3 : a ^ 2 ≤ ((1 / 2 : ℝ) ^ (J + 1)) ^ 2 := pow_le_pow_left₀ h0 h2 2
      have h4 : 0 ≤ ∑ j ∈ range J, (if (1 / 2 : ℝ) ^ (j + 1) < a then 4 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 else 0) :=
        sum_nonneg fun j _ => by split_ifs <;> positivity
      rw [ite_eq_right h]; linarith

/-- numbers whose sum over any set of size `m` is at most `q log (m + 1)` -/
theorem sum_sq_le {n q : ℕ} (hq : 1 ≤ q) (a : ℕ → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1)
    (hs : ∀ S ⊆ range n, ∑ i ∈ S, a i ≤ q * log (S.card + 1)) :
    ∑ i ∈ range n, (a i) ^ 2 ≤ 34 * (q * log (q + 1)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hl2 := log_two_gt_d9
  have hlq : log 2 ≤ log (q + 1) := log_le_log (by norm_num) (by linarith)
  have hl2q : log (2 * q) ≤ 2 * log (q + 1) := by
    rw [← log_rpow (by linarith)]
    refine log_le_log (by linarith) ?_
    rw [rpow_two]; nlinarith
  set M : ℕ → Finset ℕ := fun j => (range n).filter (fun i => (1 / 2 : ℝ) ^ (j + 1) < a i) with hM
  have hMj : ∀ j, ((M j).card : ℝ) * (4 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 2) ≤
      8 * q * (log (2 * q) * (1 / 2) ^ (j + 1) + log 2 * (((j : ℝ) + 1) * (1 / 2) ^ (j + 1))) := by
    intro j
    set p : ℝ := (1 / 2 : ℝ) ^ (j + 1) with hp
    have hp0 : 0 < p := by positivity
    have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : ((M j).card : ℝ) * p ≤ q * log ((M j).card + 1) := by
      refine le_trans ?_ (hs (M j) (filter_subset _ _))
      rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun i hi => (mem_filter.1 hi).2.le
    have h3 : ((M j).card : ℝ) ≤ q / p * log ((M j).card + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp0]; exact h2
    have h4 := le_of_le_log (Nat.cast_nonneg _) (show 1 ≤ (q : ℝ) / p by
      rw [le_div_iff₀ hp0]; linarith) h3
    have h5 : log (2 * (q / p)) = log (2 * q) + (j + 1) * log 2 := by
      have : 2 * ((q : ℝ) / p) = 2 * q * 2 ^ (j + 1) := by
        rw [hp, one_div, inv_pow]; field_simp
      rw [this, log_mul (by positivity) (by positivity), log_pow]; push_cast; ring
    rw [h5] at h4
    calc _ ≤ 2 * (q / p) * (log (2 * q) + (j + 1) * log 2) * (4 * p ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have hterm : ∀ i ∈ range n, (a i) ^ 2 ≤
      ∑ j ∈ range n, (if (1 / 2 : ℝ) ^ (j + 1) < a i then 4 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 else 0) +
        ((1 / 2) ^ n) ^ 2 := fun i _ => sq_le_levels (h0 i) (h1 i) n
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, sum_comm, sum_const, card_range, nsmul_eq_mul]
  have e : ∀ j ∈ range n, ∑ i ∈ range n,
      (if (1 / 2 : ℝ) ^ (j + 1) < a i then 4 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 else 0) =
        ((M j).card : ℝ) * (4 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 2) := by
    intro j _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl e]
  have h6 : ∑ j ∈ range n, ((M j).card : ℝ) * (4 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 2) ≤
      8 * q * (log (2 * q) + log 2 * 2) := by
    refine (sum_le_sum fun j _ => hMj j).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_geo, sum_geo']
    have b1 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
    have b2 : 0 ≤ log (2 * (q : ℝ)) := log_nonneg (by linarith)
    have b3 : 0 ≤ ((n : ℝ) + 2) * (1 / 2) ^ n := by positivity
    have b4 : 0 ≤ log 2 := by linarith
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
    · nlinarith
    · exact mul_le_mul_of_nonneg_left (by linarith) b4
  have h7 : (n : ℝ) * ((1 / 2) ^ n) ^ 2 ≤ 1 := by
    have c1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have c2 : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
    have c3 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have c4 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (n : ℝ) * ((1 / 2) ^ n) ^ 2 ≤ 2 ^ n * ((1 / 2) ^ n) ^ 2 := by gcongr
      _ = 2 ^ n * (1 / 2) ^ n * (1 / 2) ^ n := by ring
      _ ≤ 1 := by rw [c2]; linarith
  have h8 : 8 * (q : ℝ) * (log (2 * q) + log 2 * 2) ≤ 32 * (q * log (q + 1)) := by
    have : 8 * (q : ℝ) * (log (2 * q) + log 2 * 2) ≤ 8 * q * (4 * log (q + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h9 : (1 : ℝ) ≤ 2 * (q * log (q + 1)) := by nlinarith
  linarith

end numbers

variable {α : Type} [DecidableEq α]

/-- the entropies of some of the elements add up to at most the logarithm of the number of traces -/
lemma sum_h_subset {A : Finset (Finset α)} {l : ℕ → α} {n : ℕ} (hA : A.Nonempty)
    (S : Finset ℕ) (hS : S ⊆ range n) :
    ∑ i ∈ S, h A l i ≤ A.card * log (A.image (fun x => x ∩ S.image l)).card := by
  set o : ℕ → Finset α → Bool := fun i x => if i ∈ S then bit l i x else true with ho
  have P : Proc A (fun i x => hist l i x) o n := by
    refine ⟨?_, ?_, ?_⟩
    · intro v _ w _; simp [hist, pre]
    · intro i _ v _ w _ hvw; exact ((hist_succ l i v w).1 hvw).1
    · intro i _ v _ w _ hvw
      simp only [ho]; rw [((hist_succ l i v w).1 hvw).2]
  have h0 : (0 : ℝ) < (A.image (fun x => x ∩ S.image l)).card := by
    exact_mod_cast (hA.image _).card_pos
  have key := P.entropy_le hA (fun x => x ∩ S.image l) (by
    intro v _ w _ hvw i _
    simp only [ho]
    split_ifs with hi
    · have h2 := Finset.ext_iff.1 hvw (l i)
      have h3 : l i ∈ S.image l := mem_image_of_mem l hi
      simp only [mem_inter, h3, and_true] at h2
      simp only [bit, h2]
    · rfl) (fun _ => ((A.image (fun x => x ∩ S.image l)).card : ℝ)) (fun _ _ => h0) (by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ h0.ne'])
  rw [sum_const, nsmul_eq_mul] at key
  refine le_trans (le_of_eq ?_) key
  rw [← sum_subset hS (f := fun i => ∑ w ∈ A, log (((cls A (hist l i) w).card : ℝ) / (ans A (hist l i) (o i) w).card))]
  · refine sum_congr rfl fun i hi => ?_
    unfold h uu
    rw [← sum_log_eq]
    refine sum_congr rfl fun w _ => ?_
    have : ans A (hist l i) (o i) w = ans A (hist l i) (bit l i) w := by
      ext v; simp only [ans, ho, mem_filter, ite_eq_left hi]
    rw [this]
  · intro i _ hi
    refine sum_eq_zero fun w hw => ?_
    have : ans A (hist l i) (o i) w = cls A (hist l i) w := by
      ext v; simp only [ans, cls, ho, mem_filter, ite_eq_right hi, and_true]
    rw [this, div_self (cls_pos hw).ne', log_one]

theorem sum_h_sq {A : Finset (Finset α)} {l : ℕ → α} {n q : ℕ} (hA : A.Nonempty) (hq : 1 ≤ q)
    (hd : A.vcDim ≤ q) :
    ∑ i ∈ range n, (h A l i / A.card) ^ 2 ≤ 34 * (q * log (q + 1)) := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  refine sum_sq_le hq _ (fun i => div_nonneg (h_nonneg i) hA0.le) (fun i => ?_) (fun S hS => ?_)
  · rw [div_le_one hA0]
    unfold h
    have : ∀ x ∈ A, binEntropy (uu A l i x) ≤ 1 := fun x _ =>
      binEntropy_le_log_two.trans (by have := log_two_lt_d9; linarith)
    calc _ ≤ ∑ x ∈ A, (1 : ℝ) := sum_le_sum this
      _ = _ := by simp
  · rw [← sum_div, div_le_iff₀ hA0, mul_comm _ (A.card : ℝ)]
    refine (sum_h_subset hA S hS).trans (mul_le_mul_of_nonneg_left ?_ hA0.le)
    have h0 : (0 : ℝ) < (A.image (fun x => x ∩ S.image l)).card := by
      exact_mod_cast (hA.image _).card_pos
    have h1 := traces_le_pow A (S.image l) hd
    have h2 : (A.image (fun x => x ∩ S.image l)).card ≤ (S.card + 1) ^ q :=
      h1.trans (Nat.pow_le_pow_left (Nat.succ_le_succ card_image_le) q)
    calc log (A.image (fun x => x ∩ S.image l)).card ≤ log (((S.card : ℝ) + 1) ^ q) :=
          log_le_log h0 (by exact_mod_cast h2)
      _ = _ := by rw [log_pow]

end UCL
