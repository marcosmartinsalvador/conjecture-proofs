import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals

/-!
Integer walks that grow by a fixed amount in every period: the last step up to a level.
-/

namespace Posa

open Finset

/-- partial sums of `v - m` -/
def walk (v : ℕ → ℤ) (t : ℕ) : ℤ := ∑ i ∈ range t, v i

theorem walk_zero (v : ℕ → ℤ) : walk v 0 = 0 := by simp [walk]

theorem walk_succ (v : ℕ → ℤ) (t : ℕ) : walk v (t + 1) = walk v t + v t := by
  simp [walk, sum_range_succ]

theorem walk_per {v : ℕ → ℤ} {c : ℕ} (h : ∀ t, v (t + c) = v t) (t : ℕ) :
    walk v (t + c) = walk v t + walk v c := by
  induction t with
  | zero => simp [walk]
  | succ t ih => rw [show t + 1 + c = t + c + 1 by ring, walk_succ, ih, walk_succ, h]; ring

theorem walk_per_mul {v : ℕ → ℤ} {c : ℕ} (h : ∀ t, v (t + c) = v t) (t m : ℕ) :
    walk v (t + m * c) = walk v t + m * walk v c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show t + (m + 1) * c = t + m * c + c by ring, walk_per h, ih]; push_cast; ring

/-- Sums over any period are the same. -/
theorem sum_period {g : ℕ → ℕ} {c : ℕ} (h : ∀ t, g (t + c) = g t) (s : ℕ) :
    ∑ i ∈ range c, g (s + i) = ∑ i ∈ range c, g i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun i => g (s + i)) c
    have h2 := sum_range_succ' (fun i => g (s + i)) c
    simp only [h, add_zero] at h1 h2
    have : ∑ i ∈ range c, g (s + 1 + i) = ∑ i ∈ range c, g (s + (i + 1)) :=
      sum_congr rfl (fun i _ => by congr 1; ring)
    rw [this]; omega

/-- After some time a walk that gains `r ≥ 1` per period stays above any level. -/
theorem walk_large {v : ℕ → ℤ} {c : ℕ} (hc : 0 < c) (hv : ∀ t, v (t + c) = v t)
    (hr : 1 ≤ walk v c) (m : ℤ) : ∃ T, ∀ t, T ≤ t → m ≤ walk v t := by
  -- lower bound on one period
  obtain ⟨b, hb⟩ : ∃ b : ℤ, ∀ i < c, b ≤ walk v i := by
    refine ⟨-(∑ i ∈ range c, |walk v i|), fun i hi => ?_⟩
    have := single_le_sum (f := fun i => |walk v i|) (fun i _ => abs_nonneg _) (mem_range.2 hi)
    have h2 := neg_abs_le (walk v i)
    linarith
  refine ⟨(m - b).toNat * c, fun t ht => ?_⟩
  have h1 : walk v t = walk v (t % c) + (t / c : ℕ) * walk v c := by
    conv_lhs => rw [← Nat.mod_add_div t c, mul_comm c]
    rw [walk_per_mul hv]
  have h2 := hb (t % c) (Nat.mod_lt _ hc)
  have h3 : (m - b).toNat ≤ t / c := (Nat.le_div_iff_mul_le hc).2 ht
  have h4 : m - b ≤ (t / c : ℕ) := by
    have := Int.self_le_toNat (m - b)
    exact this.trans (by exact_mod_cast h3)
  have h5 : ((t / c : ℕ) : ℤ) ≤ (t / c : ℕ) * walk v c := by nlinarith [Int.natCast_nonneg (t / c)]
  linarith

/-- The last step up from level `m` to level `m+1`. -/
theorem last_up {v : ℕ → ℤ} {c : ℕ} (hc : 0 < c) (hv : ∀ t, v (t + c) = v t)
    (hr : 1 ≤ walk v c) (h1 : ∀ t, v t ≤ 1) {m : ℤ} {t₀ : ℕ} (hm : walk v t₀ ≤ m) :
    ∃ a, t₀ ≤ a ∧ walk v a = m ∧ v a = 1 ∧ ∀ t, a < t → m + 1 ≤ walk v t := by
  classical
  obtain ⟨T, hT⟩ := walk_large hc hv hr (m + 1)
  have hex : ∃ T, ∀ t, T ≤ t → m + 1 ≤ walk v t := ⟨T, hT⟩
  have hs := Nat.find_spec hex
  have hmin := fun n => Nat.find_min (m := n) hex
  set N := Nat.find hex with hN
  have hN0 : t₀ < N := by
    by_contra h
    have := hs t₀ (not_lt.1 h)
    linarith
  have hlow : walk v (N - 1) ≤ m := by
    by_contra h
    refine hmin (N - 1) (by omega) (fun t ht => ?_)
    rcases eq_or_lt_of_le ht with h' | h'
    · rw [← h']; push Not at h; linarith
    · exact hs t (by omega)
  have hN1 := hs N le_rfl
  have hstep := walk_succ v (N - 1)
  rw [Nat.sub_add_cancel (by omega)] at hstep
  have := h1 (N - 1)
  refine ⟨N - 1, by omega, by linarith, by linarith, fun t ht => hs t (by omega)⟩

/-- The next step up. -/
theorem next_up {v : ℕ → ℤ} {c : ℕ} (hv : ∀ t, v (t + c) = v t)
    (hr : 1 ≤ walk v c) (h1 : ∀ t, v t ≤ 1) {m : ℤ} {a : ℕ} (ha : walk v (a + 1) = m + 1)
    (hge : ∀ t, a < t → m + 1 ≤ walk v t) :
    ∃ b, a < b ∧ walk v b = m + 1 ∧ v b = 1 ∧ ∀ t, a < t → t < b → v t = 0 := by
  classical
  have hex : ∃ b, a < b ∧ v b ≠ 0 := by
    by_contra h
    push Not at h
    have hconst : ∀ n, walk v (a + 1 + n) = m + 1 := by
      intro n
      induction n with
      | zero => simpa using ha
      | succ n ih => rw [← add_assoc, walk_succ, ih, h _ (by omega)]; ring
    have := walk_per hv (a + 1)
    rw [hconst c, ha] at this
    linarith
  have hs := Nat.find_spec hex
  have hmin := fun n => Nat.find_min (m := n) hex
  set b := Nat.find hex
  have hz : ∀ t, a < t → t < b → v t = 0 := by
    intro t h1 h2
    have := hmin t h2
    push Not at this
    exact this h1
  have hconst : ∀ n, a + 1 + n ≤ b → walk v (a + 1 + n) = m + 1 := by
    intro n
    induction n with
    | zero => intro _; simpa using ha
    | succ n ih =>
      intro h
      rw [← add_assoc, walk_succ, ih (by omega), hz _ (by omega) (by omega)]; ring
  have hb : walk v b = m + 1 := by
    have := hconst (b - a - 1) (by omega)
    rwa [show a + 1 + (b - a - 1) = b by omega] at this
  refine ⟨b, hs.1, hb, ?_, hz⟩
  have h2 := hge (b + 1) (by omega)
  rw [walk_succ, hb] at h2
  have := h1 b
  have := hs.2
  omega

end Posa
