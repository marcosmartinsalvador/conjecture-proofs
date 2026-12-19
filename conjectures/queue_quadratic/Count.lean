import conjectures.queue_quadratic.Sampling

namespace Packets

variable {D h l r n : ℕ} {m u v : ℝ}

/-- n distinct colours. Losses are discounted by beta per level. -/
def count (D h : ℕ) (m : ℝ) (n : ℕ) : Prop :=
  ((2:ℝ)^h - n) * beta D ^ h * copies D ≤ (2:ℝ)^h * (m + h * err D)

theorem stopped (hd : 1 ≤ D) (hm : (copies D : ℝ) ≤ m) : count D h m 0 := by
  obtain ⟨hl,hu⟩ := beta_bounds hd
  have he : 0 ≤ err D := by unfold err; positivity
  have le : beta D ^ h ≤ 1 := pow_le_one₀ hl hu
  unfold count
  rw [Nat.cast_zero, sub_zero, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (le_trans (mul_le_of_le_one_left (by positivity) le)
      (hm.trans (le_add_of_nonneg_right (by positivity)))) (by positivity)

theorem single (hm : 0 ≤ m) : count D 0 m 1 := by
  simpa [count] using hm

theorem combine (hd : 1 ≤ D) (hl : count D h u l) (hr : count D h v r)
    (step : beta D * (u+v)/2 ≤ m + err D) : count D (h+1) m (l+r) := by
  obtain ⟨lo,hi⟩ := beta_bounds hd
  have he : 0 ≤ err D := by unfold err; positivity
  unfold count at *
  push_cast
  rw [pow_succ, pow_succ]
  have z := mul_le_mul_of_nonneg_left (add_le_add hl hr) lo
  have s := mul_le_mul_of_nonneg_left step (show 0 ≤ 2*(2:ℝ)^h by positivity)
  have f := mul_le_mul_of_nonneg_right hi (show 0 ≤ 2*(2:ℝ)^h*h*err D by positivity)
  linarith only [z,s,f]

theorem finish (hd : 1 ≤ D) (h : count D D 0 n) : 2^D ≤ 2*n := by
  have hp : (0:ℝ) < copies D := by unfold copies; positivity
  have bp : 1/2 ≤ beta D ^ D := by
    obtain ⟨lo,hi⟩ := beta_bounds hd
    have le : -2 ≤ -(2*rate D) := by unfold beta at lo; linarith
    have e := one_add_mul_le_pow le D
    rw [← sub_eq_add_neg] at e
    unfold beta
    linarith [rate_id hd]
  have ratio : (D:ℝ)*err D = (copies D : ℝ)/4 := by
    unfold copies err
    push_cast
    ring
  unfold count at h
  rw [zero_add, ratio] at h
  have bound : (2:ℝ)^D ≤ 2*n := by
    by_contra! hbad
    have z := mul_le_mul_of_nonneg_left bp (show 0 ≤ (2:ℝ)^D - n by linarith)
    have w := mul_le_mul_of_nonneg_right z hp.le
    linarith only [h, w, mul_lt_mul_of_pos_right hbad hp]
  exact_mod_cast bound

end Packets
