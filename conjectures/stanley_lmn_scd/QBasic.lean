import Mathlib

/-!
# The numbers `Q v f s`: how many `w ∈ {0,...,v}^f` have sum `s`

Defined by the recursion, for integer `s`, with values in `ℝ`.
-/

namespace StanleyLmn

open Finset

/-- number of `w ∈ {0,...,v}^f` with sum `s` -/
noncomputable def Q (v : ℕ) : ℕ → ℤ → ℝ
  | 0, s => if s = 0 then 1 else 0
  | f + 1, s => ∑ j ∈ range (v + 1), Q v f (s - j)

theorem Q_zero (v : ℕ) (s : ℤ) : Q v 0 s = if s = 0 then 1 else 0 := rfl

theorem Q_succ (v f : ℕ) (s : ℤ) : Q v (f + 1) s = ∑ j ∈ range (v + 1), Q v f (s - j) := rfl

theorem Q_nonneg (v f : ℕ) (s : ℤ) : 0 ≤ Q v f s := by
  induction f generalizing s with
  | zero => rw [Q_zero]; split_ifs <;> norm_num
  | succ f ih => rw [Q_succ]; exact sum_nonneg fun j _ => ih _

theorem Q_neg (v f : ℕ) {s : ℤ} (hs : s < 0) : Q v f s = 0 := by
  induction f generalizing s with
  | zero => rw [Q_zero, ite_eq_right hs.ne]
  | succ f ih => rw [Q_succ]; exact sum_eq_zero fun j _ => ih (by omega)

theorem Q_large (v f : ℕ) {s : ℤ} (hs : (f : ℤ) * v < s) : Q v f s = 0 := by
  induction f generalizing s with
  | zero => rw [Q_zero, ite_eq_right]; simp at hs; omega
  | succ f ih =>
    rw [Q_succ]
    refine sum_eq_zero fun j hj => ih ?_
    rw [mem_range] at hj
    push_cast at hs
    have : ((f : ℤ) + 1) * v = f * v + v := by ring
    rw [this] at hs
    omega

theorem Q_pos (v f : ℕ) {s : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ (f : ℤ) * v) : 0 < Q v f s := by
  induction f generalizing s with
  | zero => rw [Q_zero, ite_eq_left]; · norm_num
            simp at h1; omega
  | succ f ih =>
    rw [Q_succ]
    push_cast at h1
    have h2 : ((f : ℤ) + 1) * v = f * v + v := by ring
    rw [h2] at h1
    have h4 : (0 : ℤ) ≤ f * v := by positivity
    by_cases h3 : s ≤ f * v
    · refine lt_of_lt_of_le (ih h0 h3) ?_
      have := single_le_sum (f := fun j : ℕ => Q v f (s - j)) (s := range (v + 1))
        (fun j _ => Q_nonneg v f _) (mem_range.2 (Nat.succ_pos v))
      simpa using this
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = s - f * v := ⟨(s - f * v).toNat, by omega⟩
      refine lt_of_lt_of_le (ih (s := s - j) (by omega) (by omega)) ?_
      exact single_le_sum (f := fun j : ℕ => Q v f (s - j)) (s := range (v + 1))
        (fun j _ => Q_nonneg v f _) (mem_range.2 (by omega))

theorem Q_le (v f : ℕ) (s : ℤ) : Q v (f + 1) s ≤ ((v : ℝ) + 1) ^ f := by
  induction f generalizing s with
  | zero =>
    rw [Q_succ, pow_zero]
    simp only [Q_zero]
    by_cases h : ∃ j ∈ range (v + 1), s - (j : ℤ) = 0
    · obtain ⟨j, hj, h⟩ := h
      rw [sum_eq_single_of_mem j hj, ite_eq_left h]
      intro b _ hb
      rw [ite_eq_right]; omega
    · push Not at h
      rw [sum_eq_zero]
      · norm_num
      · intro j hj; rw [ite_eq_right (h j hj)]
  | succ f ih =>
    rw [Q_succ]
    calc ∑ j ∈ range (v + 1), Q v (f + 1) (s - j) ≤ ∑ j ∈ range (v + 1), ((v : ℝ) + 1) ^ f :=
          sum_le_sum fun j _ => ih _
      _ = ((v : ℝ) + 1) ^ (f + 1) := by
          rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The difference of neighbouring values. -/
theorem Q_diff (v f : ℕ) (s : ℤ) :
    Q v (f + 1) (s + 1) - Q v (f + 1) s = Q v f (s + 1) - Q v f (s - v) := by
  rw [Q_succ, Q_succ, sum_range_succ', sum_range_succ]
  have : ∀ j ∈ range v, Q v f (s + 1 - ((j + 1 : ℕ) : ℤ)) = Q v f (s - j) := by
    intro j _; congr 1; push_cast; ring
  rw [sum_congr rfl this]
  simp

theorem Q_one (v : ℕ) (s : ℤ) : Q v 1 s = if 0 ≤ s ∧ s ≤ v then 1 else 0 := by
  rw [Q_succ]
  simp only [Q_zero]
  split_ifs with h
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = s := ⟨s.toNat, by omega⟩
    rw [sum_eq_single_of_mem j (mem_range.2 (by omega)), ite_eq_left (by omega)]
    intro b _ hb
    rw [ite_eq_right]; omega
  · refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    rw [ite_eq_right]; omega

/-- symmetry -/
theorem Q_symm (v f : ℕ) (s : ℤ) : Q v f (f * v - s) = Q v f s := by
  induction f generalizing s with
  | zero => simp only [Q_zero]; congr 1; simp
  | succ f ih =>
    rw [Q_succ, Q_succ, ← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [← ih]
    congr 1
    have : ((v + 1 - 1 - j : ℕ) : ℤ) = v - j := by omega
    rw [this]; push_cast; ring

/-- The log-concavity defect of `Q (f+1)` as a sum of defects of `Q f`. -/
theorem Q_lc_sum (v f : ℕ) (s : ℤ) :
    Q v (f + 1) s * Q v (f + 1) s - Q v (f + 1) (s - 1) * Q v (f + 1) (s + 1)
      = ∑ j ∈ range (v + 1), ((Q v f (s - j) * Q v f s - Q v f (s - j - 1) * Q v f (s + 1))
          + (Q v f (s - v) * Q v f (s - j - 1) - Q v f (s - v - 1) * Q v f (s - j))) := by
  have d1 := Q_diff v f s
  have d2 := Q_diff v f (s - 1)
  rw [sub_add_cancel] at d2
  have e1 : Q v (f + 1) s * Q v (f + 1) s - Q v (f + 1) (s - 1) * Q v (f + 1) (s + 1)
      = Q v (f + 1) s * (Q v f s - Q v f (s - 1 - v))
        - Q v (f + 1) (s - 1) * (Q v f (s + 1) - Q v f (s - v)) := by
    rw [← d1, ← d2]; ring
  have e2 : Q v (f + 1) s * (Q v f s - Q v f (s - 1 - v))
        - Q v (f + 1) (s - 1) * (Q v f (s + 1) - Q v f (s - v))
      = ∑ j ∈ range (v + 1), ((Q v f (s - j) * Q v f s - Q v f (s - j - 1) * Q v f (s + 1))
        + (Q v f (s - v) * Q v f (s - j - 1) - Q v f (s - v - 1) * Q v f (s - j))) := by
    rw [Q_succ, Q_succ, sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have a1 : s - 1 - (j : ℤ) = s - j - 1 := by ring
    have a2 : s - 1 - (v : ℤ) = s - v - 1 := by ring
    rw [a1, a2]; ring
  rw [e1, e2]

/-- Two-point log-concavity. -/
theorem Q_lc (v f : ℕ) : ∀ {a s : ℤ}, a ≤ s → Q v f (a - 1) * Q v f (s + 1) ≤ Q v f a * Q v f s := by
  -- one step form implies the general form
  have key : ∀ g : ℕ, (∀ s : ℤ, Q v g (s - 1) * Q v g (s + 1) ≤ Q v g s * Q v g s) →
      ∀ {a s : ℤ}, a ≤ s → Q v g (a - 1) * Q v g (s + 1) ≤ Q v g a * Q v g s := by
    intro g hg a s has
    obtain ⟨k, hk⟩ : ∃ k : ℕ, s = a + k := ⟨(s - a).toNat, by omega⟩
    subst hk
    clear has
    induction k with
    | zero => simpa using hg a
    | succ k ih =>
      by_cases h1 : 0 ≤ a + k ∧ a + k + 1 ≤ (g : ℤ) * v
      · have p1 := Q_pos v g h1.1 (by omega)
        have p2 := Q_pos v g (s := a + k + 1) (by omega) h1.2
        have h2 := hg (a + k + 1)
        have e1 : a + (k : ℤ) + 1 - 1 = a + k := by ring
        rw [e1] at h2
        have e2 : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by push_cast; ring
        rw [e2]
        have n1 := Q_nonneg v g (a - 1)
        have n2 := Q_nonneg v g a
        have n3 := Q_nonneg v g (a + k + 1 + 1)
        -- multiply
        have h3 : (Q v g (a - 1) * Q v g (a + k + 1 + 1)) * (Q v g (a + k) * Q v g (a + k + 1))
            ≤ (Q v g a * Q v g (a + k + 1)) * (Q v g (a + k) * Q v g (a + k + 1)) := by
          calc (Q v g (a - 1) * Q v g (a + k + 1 + 1)) * (Q v g (a + k) * Q v g (a + k + 1))
              = (Q v g (a - 1) * Q v g (a + k + 1)) * (Q v g (a + k) * Q v g (a + k + 1 + 1)) := by
                ring
            _ ≤ (Q v g a * Q v g (a + k)) * (Q v g (a + k + 1) * Q v g (a + k + 1)) :=
                mul_le_mul ih h2 (mul_nonneg p1.le n3) (mul_nonneg n2 p1.le)
            _ = _ := by ring
        exact le_of_mul_le_mul_right h3 (mul_pos p1 p2)
      · have e2 : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by push_cast; ring
        rw [e2]
        have : Q v g (a - 1) * Q v g (a + k + 1 + 1) = 0 := by
          rcases not_and_or.1 h1 with h | h
          · rw [Q_neg v g (s := a - 1) (by omega), zero_mul]
          · rw [Q_large v g (s := a + k + 1 + 1) (by omega), mul_zero]
        rw [this]
        exact mul_nonneg (Q_nonneg _ _ _) (Q_nonneg _ _ _)
  suffices h : ∀ s : ℤ, Q v f (s - 1) * Q v f (s + 1) ≤ Q v f s * Q v f s from
    fun {_ _} => key f h
  induction f with
  | zero =>
    intro s
    simp only [Q_zero]
    split_ifs <;> first | omega | norm_num
  | succ f ih =>
    intro s
    have ih' : ∀ {a s : ℤ}, a ≤ s → Q v f (a - 1) * Q v f (s + 1) ≤ Q v f a * Q v f s :=
      fun {_ _} => key f ih
    have h : 0 ≤ ∑ j ∈ range (v + 1), ((Q v f (s - j) * Q v f s - Q v f (s - j - 1) * Q v f (s + 1))
          + (Q v f (s - v) * Q v f (s - j - 1) - Q v f (s - v - 1) * Q v f (s - j))) := by
      refine sum_nonneg fun j hj => add_nonneg ?_ ?_
      · rw [sub_nonneg]; exact ih' (by omega)
      · rw [sub_nonneg]
        rw [mem_range] at hj
        rcases Nat.lt_or_ge j v with h | h
        · have := ih' (a := s - v) (s := s - j - 1) (by omega)
          rwa [sub_add_cancel] at this
        · have : j = v := by omega
          subst this
          rw [mul_comm]
    have := Q_lc_sum v f s
    linarith

end StanleyLmn
