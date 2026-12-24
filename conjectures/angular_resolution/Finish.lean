import conjectures.angular_resolution.Numbers
import conjectures.angular_resolution.Fine

/-!
The two steps together: every set of triples with `D = 3 m ^ 60` and `E = 2 m ^ 30` has places with
all angles at least a constant times `log m / m ^ 60`.
-/

open Finset

namespace AngRes

universe u

/-- The angle that is reached. -/
@[irreducible] noncomputable def th (m : ℕ) : ℝ := Real.log m / (835584 * (m : ℝ) ^ 60)

/-- The size of a conflict. -/
@[irreducible] noncomputable def ka (m : ℕ) : ℝ := 16 * th m + 64 / (m : ℝ) ^ 62

theorem small {m : ℕ} (hm : 1000 ≤ m) :
    Small (m ^ 59) (1 / (m : ℝ) ^ 15) (1 / (m : ℝ) ^ 6) (th m) (ka m) := by
  have hm1 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hL0 : 0 < Real.log m := Real.log_pos (by linarith)
  have hL1 : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hm0).trans (by linarith)
  have hth : th m ≤ 1 / (835584 * (m : ℝ) ^ 59) := by
    unfold th
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc Real.log m * (835584 * (m : ℝ) ^ 59) ≤ m * (835584 * (m : ℝ) ^ 59) := by gcongr
      _ = _ := by ring
  have h2 : (1000 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := by gcongr
  have h3 : (1000 : ℝ) ^ 53 ≤ (m : ℝ) ^ 53 := by gcongr
  have h59 : 1 / (m : ℝ) ^ 59 ≤ 1 / (m : ℝ) ^ 6 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have e59 : 1 / (835584 * (m : ℝ) ^ 59) = 1 / 835584 * (1 / (m : ℝ) ^ 59) := by
    field_simp
  have p59 : 0 < 1 / (m : ℝ) ^ 59 := by positivity
  refine ⟨by positivity, ?_, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
  · have : (1 / (m : ℝ) ^ 6) ^ 2 = (m : ℝ) ^ 3 * (1 / (m : ℝ) ^ 15) := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · push_cast
    have : 1 / (m : ℝ) ^ 6 * (m : ℝ) ^ 59 = (m : ℝ) ^ 53 := by field_simp
    rw [this]; linarith
  · unfold th; positivity
  · rw [e59] at hth; linarith
  · push_cast; rw [e59] at hth; linarith
  · unfold ka
    push_cast
    have : 64 * (1 / (m : ℝ) ^ 15) / ((m : ℝ) ^ 59 * (1 / (m : ℝ) ^ 6) ^ 2) =
        64 / (m : ℝ) ^ 62 := by field_simp
    rw [this]
  · unfold ka
    push_cast
    have : 64 / (m : ℝ) ^ 62 ≤ 1 / 2 * (1 / (m : ℝ) ^ 59) := by
      have e : 1 / 2 * (1 / (m : ℝ) ^ 59) = ((m : ℝ) ^ 3 / 2) / (m : ℝ) ^ 62 := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    rw [e59] at hth; linarith

theorem ineq {m : ℕ} (hm : 1000 ≤ m) :
    8 * ((1632 * m : ℕ) : ℝ) * (4 * ka m * ((m ^ 59 : ℕ) : ℝ) + 1 / ((m ^ 3 : ℕ) : ℝ)) ^ 2 *
      Real.exp (4 * ((1632 * m : ℕ) : ℝ) *
        (4 * ka m * ((m ^ 59 : ℕ) : ℝ) + 1 / ((m ^ 3 : ℕ) : ℝ))) ≤ 1 := by
  have hm1 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hL0 : 0 < Real.log m := Real.log_pos (by linarith)
  set L := Real.log m with hL
  set B : ℝ := 4 * ka m * ((m ^ 59 : ℕ) : ℝ) + 1 / ((m ^ 3 : ℕ) : ℝ) with hB
  have hmm : (1000 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
  have e1 : 1632 * m * B = L / 8 + 419424 / (m : ℝ) ^ 2 := by
    rw [hB]; unfold ka th; push_cast; rw [← hL]; field_simp; ring
  have h1 : 1632 * m * B ≤ L / 8 + 1 / 2 := by
    rw [e1]
    have : 419424 / (m : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h0 : 0 ≤ 1632 * m * B := by rw [e1]; positivity
  have h2 : 1632 * m * B ≤ Real.exp (L / 8) := h1.trans (by linarith [Real.add_one_le_exp (L / 8)])
  have h3 : Real.exp (4 * (1632 * m) * B) ≤ Real.exp (L / 2) * Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast; linarith
  have h4 : Real.exp 1 ^ 2 ≤ 9 := by
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp 1 ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le this 2
      _ = 9 := by norm_num
  have h5 : Real.exp (L / 8) ^ 2 * Real.exp (L / 2) ≤ m := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    calc _ ≤ Real.exp L := Real.exp_le_exp.2 (by push_cast; linarith)
      _ = m := Real.exp_log hm0
  push_cast
  calc 8 * (1632 * (m : ℝ)) * B ^ 2 * Real.exp (4 * (1632 * m) * B)
      = 8 / (1632 * m) * ((1632 * m * B) ^ 2 * Real.exp (4 * (1632 * m) * B)) := by field_simp
    _ ≤ 8 / (1632 * m) * (Real.exp (L / 8) ^ 2 * (Real.exp (L / 2) * Real.exp 1 ^ 2)) := by gcongr
    _ = 8 / (1632 * m) * ((Real.exp (L / 8) ^ 2 * Real.exp (L / 2)) * Real.exp 1 ^ 2) := by ring
    _ ≤ 8 / (1632 * m) * (m * 9) := by gcongr
    _ = 72 / 1632 := by field_simp; ring
    _ ≤ 1 := by norm_num

theorem places {V : Type u} [Fintype V] {T : V → V → V → Prop} {m : ℕ} (hm : 1000 ≤ m)
    (h : Triples T (3 * m ^ 60) (2 * m ^ 30)) :
    ∃ x y : V → ℝ, ∀ a b c, T a b c → Good (th m) (x a) (y a) (x b) (y b) (x c) (y c) := by
  classical
  have hm0 : m ≠ 0 := by omega
  haveI : NeZero (m ^ 59) := ⟨pow_ne_zero _ hm0⟩
  haveI : NeZero (m ^ 3) := ⟨pow_ne_zero _ hm0⟩
  have hS := small hm
  obtain ⟨f, p1, p2, -, p4, p5⟩ := coarse h hS.γ0 hS.γ1 hS.δ0 hS.δ1 hS.N1 (1632 * m) (load_le hm)
  obtain ⟨s, hs⟩ := fine (Q := m ^ 3) h hS f (1632 * m) p1 p2 p4 p5 (ineq hm)
  exact ⟨fun v => ff (f v) (s v), fun v => hh (1 / (m : ℝ) ^ 15) (f v), hs⟩

end AngRes
