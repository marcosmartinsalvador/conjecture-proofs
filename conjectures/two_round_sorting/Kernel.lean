import Mathlib

/-!
Words in partial injective maps `s j`. `W i u x` counts the words of length `i` that lead from `u` to `x`.
-/

namespace TwoRound

open Finset

variable {n r : ℕ}

/-- The number of words of length `i` leading from `u` to `x`. -/
def W (s : Fin r → Fin n → Option (Fin n)) : ℕ → Fin n → Fin n → ℕ
  | 0, u, x => if u = x then 1 else 0
  | i + 1, u, x => ∑ j, ∑ y, if s j y = some x then W s i u y else 0

/-- Each `s j` is injective where it is defined. -/
def Inj (s : Fin r → Fin n → Option (Fin n)) : Prop :=
  ∀ j x y z, s j x = some z → s j y = some z → x = y

/-- Few steps stay inside a small set. -/
def Sparse (s : Fin r → Fin n → Option (Fin n)) (E : ℕ) : Prop :=
  ∀ V : Finset (Fin n), #V ≤ E →
    #{e : Fin r × Fin n | e.2 ∈ V ∧ ∃ z ∈ V, s e.1 e.2 = some z} ≤ 6 * #V

lemma W_col {s : Fin r → Fin n → Option (Fin n)} (hs : Inj s) (i : ℕ) (x : Fin n) :
    ∑ u, W s i u x ≤ r ^ i := by
  induction i generalizing x with
  | zero => simp [W]
  | succ i ih =>
    simp only [W]
    rw [sum_comm]
    calc ∑ j, ∑ u, ∑ y, (if s j y = some x then W s i u y else 0)
        ≤ ∑ _j : Fin r, r ^ i := by
          refine sum_le_sum fun j _ => ?_
          rw [sum_comm]
          by_cases h : ∃ y, s j y = some x
          · obtain ⟨y, hy⟩ := h
            rw [sum_eq_single y]
            · simpa [hy] using ih y
            · intro z _ hz
              have : s j z ≠ some x := fun h' => hz (hs j z y x h' hy)
              simp [this]
            · simp
          · push Not at h
            simp [h]
      _ = r ^ (i + 1) := by simp [pow_succ, mul_comm]

lemma W_row (s : Fin r → Fin n → Option (Fin n)) (i : ℕ) (u : Fin n) :
    ∑ x, W s i u x ≤ r ^ i := by
  induction i with
  | zero => simp [W]
  | succ i ih =>
    simp only [W]
    rw [sum_comm]
    calc ∑ j, ∑ x, ∑ y, (if s j y = some x then W s i u y else 0)
        ≤ ∑ _j : Fin r, r ^ i := by
          refine sum_le_sum fun j _ => ?_
          rw [sum_comm]
          refine le_trans (sum_le_sum fun y _ => ?_) ih
          rcases h : s j y with _ | z
          · simp
          · simp
      _ = r ^ (i + 1) := by simp [pow_succ, mul_comm]

/-- How far a step goes; `n` if there is no step. -/
def gap (s : Fin r → Fin n → Option (Fin n)) (j : Fin r) (y : Fin n) : ℤ :=
  match s j y with
  | some x => |(x : ℤ) - y|
  | none => n

/-- An upper bound for the total length of all words from `u`. -/
def A (s : Fin r → Fin n → Option (Fin n)) : ℕ → Fin n → ℤ
  | 0, _ => 0
  | i + 1, u => r * A s i u + ∑ y, (W s i u y : ℤ) * ∑ j, gap s j y

lemma A_bound (s : Fin r → Fin n → Option (Fin n)) (i : ℕ) (u : Fin n) :
    ∑ x, (W s i u x : ℤ) * |(x : ℤ) - u| + n * ((r : ℤ) ^ i - ∑ x, (W s i u x : ℤ)) ≤ A s i u := by
  induction i with
  | zero => simp [W, A]
  | succ i ih =>
    have h1 : ∀ F : Fin n → ℤ, ∑ x, (W s (i + 1) u x : ℤ) * F x =
        ∑ y, (W s i u y : ℤ) * ∑ j, (match s j y with | some x => F x | none => 0) := by
      intro F
      simp only [W, Nat.cast_sum, sum_mul, mul_sum]
      rw [sum_comm, sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin r)))]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rcases h : s j y with _ | z
      · simp
      · simp [ite_mul]
    have h2 := h1 (fun x => |(x : ℤ) - u|)
    have h3 := h1 (fun _ => 1)
    simp only [mul_one] at h3
    rw [h2, h3]
    have h4 : ∀ y, (W s i u y : ℤ) * ∑ j, (match s j y with | some x => |(x : ℤ) - u| | none => 0)
        - n * ((W s i u y : ℤ) * ∑ j, (match s j y with | some _ => (1 : ℤ) | none => 0))
        ≤ (W s i u y : ℤ) * (r * |(y : ℤ) - u| - n * r) + (W s i u y : ℤ) * ∑ j, gap s j y := by
      intro y
      have h5 : ∑ j, (match s j y with | some x => |(x : ℤ) - u| | none => 0)
          - n * ∑ j, (match s j y with | some _ => (1 : ℤ) | none => 0) ≤
          (r * |(y : ℤ) - u| - n * r) + ∑ j, gap s j y := by
        have : (r * |(y : ℤ) - u| - n * r) = ∑ _j : Fin r, (|(y : ℤ) - u| - n) := by simp; ring
        rw [this, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        unfold gap
        rcases h : s j y with _ | z
        · have := abs_nonneg ((y : ℤ) - u)
          simp
        · have := abs_sub_le (z : ℤ) y u
          simp only; linarith
      nlinarith [mul_le_mul_of_nonneg_left h5 (Int.natCast_nonneg (W s i u y))]
    have h6 := sum_le_sum fun y (_ : y ∈ (univ : Finset (Fin n))) => h4 y
    rw [sum_sub_distrib, ← mul_sum, sum_add_distrib] at h6
    have h7 : ∑ y, (W s i u y : ℤ) * (r * |(y : ℤ) - u| - n * r) =
        r * ∑ x, (W s i u x : ℤ) * |(x : ℤ) - u| - n * r * ∑ x, (W s i u x : ℤ) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => by ring
    rw [h7] at h6
    simp only [A]
    have h8 := mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg r)
    rw [pow_succ]
    linarith

lemma gap_nonneg (s : Fin r → Fin n → Option (Fin n)) (j : Fin r) (y : Fin n) : 0 ≤ gap s j y := by
  unfold gap
  rcases s j y with _ | z
  · simp
  · simp

lemma A_sum {s : Fin r → Fin n → Option (Fin n)} (hs : Inj s) {Λ : ℤ} (hΛ : ∀ j, ∑ y, gap s j y ≤ Λ) (i : ℕ) :
    ∑ u, A s i u ≤ i * r ^ i * Λ := by
  induction i with
  | zero => simp [A]
  | succ i ih =>
    simp only [A, sum_add_distrib, ← mul_sum]
    rw [sum_comm]
    have h1 : ∑ y, ∑ u, (W s i u y : ℤ) * ∑ j, gap s j y ≤ ∑ y, (r : ℤ) ^ i * ∑ j, gap s j y := by
      refine sum_le_sum fun y _ => ?_
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun j _ => gap_nonneg s j y)
      exact_mod_cast W_col hs i y
    have h2 : ∑ y, (r : ℤ) ^ i * ∑ j, gap s j y ≤ (r : ℤ) ^ i * (r * Λ) := by
      rw [← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ∑ j, ∑ y, gap s j y ≤ ∑ _j : Fin r, Λ := sum_le_sum fun j _ => hΛ j
        _ = r * Λ := by simp
    have h3 := mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg r)
    push_cast
    rw [pow_succ]
    nlinarith

end TwoRound
