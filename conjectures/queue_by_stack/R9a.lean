import conjectures.queue_by_stack.Blueprint
import conjectures.queue_by_stack.JAlgebra

/-!
# Estimate (9), part a: one-dimensional identities

Telescoping sums of the second difference of `Phi`, sums of jumps, and the dilation
identity for the pairing. Used by `R9b.lean`, `R9c.lean`, `R9.lean`.
-/

namespace QueueByStack.Analysis

open Finset

namespace R9a

/-- Telescoping from `a` to `M`. -/
theorem tele (G : ℕ → ℝ) {a M : ℕ} (h : a ≤ M) :
    ∑ i ∈ range M, (if a ≤ i then G (i + 1) - G i else 0) = G M - G a := by
  induction M with
  | zero => have : a = 0 := by omega
            subst this; simp
  | succ M ih =>
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · subst h'
      rw [sum_range_succ]
      have : ∑ i ∈ range M, (if M + 1 ≤ i then G (i + 1) - G i else 0) = 0 :=
        sum_eq_zero fun i hi => by
          have := mem_range.1 hi
          rw [if_neg (by omega)]
      rw [this, if_neg (by omega)]; ring
    · rw [sum_range_succ, ih (by omega), if_pos (by omega)]; ring

/-- The double sum of `kappa` over the square `[a, M) × [b, M)`. -/
theorem double_kappa {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    ∑ i ∈ range M, ∑ j ∈ range M,
      (if a ≤ i ∧ b ≤ j then kappa ((i : ℤ) - (j : ℤ)) else 0) =
      (Phi ((M : ℝ) - b) - Phi ((a : ℝ) - b) + Phi ((a : ℝ) - M)) / Real.pi := by
  have inner : ∀ i : ℕ, ∑ j ∈ range M,
      (if a ≤ i ∧ b ≤ j then kappa ((i : ℤ) - (j : ℤ)) else 0) =
      if a ≤ i then
        ((Phi ((i : ℝ) + 1 - b) - Phi ((i : ℝ) - b)) -
          (Phi ((i : ℝ) + 1 - M) - Phi ((i : ℝ) - M))) / Real.pi else 0 := by
    intro i
    by_cases hi : a ≤ i
    · rw [if_pos hi]
      set H : ℕ → ℝ := fun j => -(Phi ((i : ℝ) + 1 - j) - Phi ((i : ℝ) - j)) / Real.pi
      have key := tele H hb
      have e : ∀ j ∈ range M, (if a ≤ i ∧ b ≤ j then kappa ((i : ℤ) - (j : ℤ)) else 0) =
          (if b ≤ j then H (j + 1) - H j else 0) := by
        intro j _
        by_cases hj : b ≤ j
        · rw [if_pos ⟨hi, hj⟩, if_pos hj]
          simp only [H, kappa]
          push_cast
          have e1 : (i : ℝ) + 1 - ((j : ℝ) + 1) = (i : ℝ) - j := by ring
          have e2 : (i : ℝ) - ((j : ℝ) + 1) = (i : ℝ) - j - 1 := by ring
          have e3 : (i : ℝ) + 1 - j = (i : ℝ) - j + 1 := by ring
          rw [e1, e2, e3]; ring
        · rw [if_neg (fun h => hj h.2), if_neg hj]
      rw [sum_congr rfl e, key]
      simp only [H]; ring
    · rw [if_neg hi]
      exact sum_eq_zero fun j _ => if_neg fun h => hi h.1
  rw [sum_congr rfl fun i _ => inner i]
  set G : ℕ → ℝ := fun i => (Phi ((i : ℝ) - b) - Phi ((i : ℝ) - M)) / Real.pi
  have key := tele G ha
  have e : ∀ i ∈ range M, (if a ≤ i then
        ((Phi ((i : ℝ) + 1 - b) - Phi ((i : ℝ) - b)) -
          (Phi ((i : ℝ) + 1 - M) - Phi ((i : ℝ) - M))) / Real.pi else 0) =
      (if a ≤ i then G (i + 1) - G i else 0) := by
    intro i _
    by_cases hi : a ≤ i
    · rw [if_pos hi, if_pos hi]; simp only [G]; push_cast; ring
    · rw [if_neg hi, if_neg hi]
  rw [sum_congr rfl e, key]
  simp only [G]
  have : Phi ((M : ℝ) - M) = 0 := by simp [Phi]
  rw [this]; ring

/-- The jumps of a step function sum to zero. -/
theorem sum_jump {N : ℕ} (u : Fin N → ℂ) : ∑ k, jump u k = 0 := by
  unfold jump
  rw [sum_sub_distrib, sub_eq_zero]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.coe_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl,
    Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.succ_pos, add_zero, zero_add]
  -- done

/-- Partial sums of the jumps give the values back. -/
theorem sum_jump_le {N : ℕ} (u : Fin N → ℂ) (j : Fin N) :
    ∑ l : Fin (N + 1), jump u l * (if l.val ≤ j.val then 1 else 0) = u j := by
  set w : ℕ → ℂ := fun i => if h : i < N then u ⟨i, h⟩ else 0
  have hj : ∀ l : Fin (N + 1), jump u l = w l.val - (if 0 < l.val then w (l.val - 1) else 0) := by
    intro l
    unfold jump
    simp only [w]
    congr 1
    by_cases h : 0 < l.val
    · rw [dif_pos h, if_pos h, dif_pos (by omega)]
    · rw [dif_neg h, if_neg h]
  simp only [hj]
  rw [Fin.sum_univ_eq_sum_range (fun l => (w l - (if 0 < l then w (l - 1) else 0)) *
    (if l ≤ j.val then 1 else 0)) (N + 1)]
  have h2 : ∀ n : ℕ, ∑ l ∈ range n, (w l - (if 0 < l then w (l - 1) else 0)) *
      (if l ≤ j.val then (1 : ℂ) else 0) =
        if n ≤ j.val + 1 then (if 0 < n then w (n - 1) else 0) else w j.val := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      split_ifs with ha hb hc hd he hf hg hh <;> simp_all <;> first
        | omega
        | (have : n = j.val + 1 := by omega
           subst this; simp)
        | skip
  rw [h2 (N + 1), if_neg (by omega)]
  simp [w]

/-- Dilation: `Phi (M t) = M Phi t + M t log M` for `M > 0`. -/
theorem Phi_mul {M : ℝ} (hM : 0 < M) (t : ℝ) :
    Phi (M * t) = M * Phi t + M * t * Real.log M := by
  unfold Phi
  by_cases ht : t = 0
  · subst ht; simp
  · rw [abs_mul, abs_of_pos hM, Real.log_mul hM.ne' (abs_ne_zero.2 ht)]; ring

/-- The pairing in jump form is homogeneous under dilation of the edges. -/
theorem jump_form_dilate {N : ℕ} (u v : Fin N → ℂ) (e : Fin (N + 1) → ℝ) {M : ℝ}
    (hM : 0 < M) :
    ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l * ((Phi (M * e k - M * e l) : ℝ) : ℂ) =
      (M : ℂ) * ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
        ((Phi (e k - e l) : ℝ) : ℂ) := by
  have h1 : ∀ k l, Phi (M * e k - M * e l) =
      M * Phi (e k - e l) + M * Real.log M * e k - M * Real.log M * e l := by
    intro k l
    rw [← mul_sub, Phi_mul hM]; ring
  simp only [h1]
  push_cast
  have hv := sum_jump v
  have hu := sum_jump u
  have hv' : ∑ k, (starRingEnd ℂ) (jump v k) = 0 := by rw [← map_sum, hv, map_zero]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_sum]
  have z1 : ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
      ((M : ℂ) * (Real.log M : ℂ) * (e k : ℂ)) = 0 := by
    have : ∀ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
        ((M : ℂ) * (Real.log M : ℂ) * (e k : ℂ)) =
        (starRingEnd ℂ) (jump v k) * ((M : ℂ) * (Real.log M : ℂ) * (e k : ℂ)) *
          ∑ l, jump u l := by
      intro k; rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    simp only [this, hu, mul_zero, sum_const_zero]
  have z2 : ∑ k, ∑ l, (starRingEnd ℂ) (jump v k) * jump u l *
      ((M : ℂ) * (Real.log M : ℂ) * (e l : ℂ)) = 0 := by
    rw [sum_comm]
    have : ∀ l, ∑ k, (starRingEnd ℂ) (jump v k) * jump u l *
        ((M : ℂ) * (Real.log M : ℂ) * (e l : ℂ)) =
        jump u l * ((M : ℂ) * (Real.log M : ℂ) * (e l : ℂ)) *
          ∑ k, (starRingEnd ℂ) (jump v k) := by
      intro l; rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    simp only [this, hv', mul_zero, sum_const_zero]
  rw [z1, z2]
  simp only [sub_zero, add_zero]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

end R9a

end QueueByStack.Analysis
