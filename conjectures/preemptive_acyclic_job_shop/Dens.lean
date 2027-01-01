import conjectures.preemptive_acyclic_job_shop.Komlos
import conjectures.preemptive_acyclic_job_shop.Tent

/-!
# The expected density of one class on one machine

Operations of class `i` count as `32 ^ i`. At level `u` the position of an operation is known up to
a random delay, the sum of two uniform numbers below `32 ^ u`.
-/

namespace JobShop

open Finset

variable {O M : Type} [Fintype O] [DecidableEq M]

/-- The operations of class `i` on machine `m`. -/
def ops (cls : O → ℕ) (mach : O → M) (m : M) (i : ℕ) : Finset O :=
  univ.filter fun o => mach o = m ∧ cls o = i

/-- The expected density at time `x` of class `i` on machine `m`. -/
noncomputable def dens (cls : O → ℕ) (mach : O → M) (u : ℕ) (A : O → ℤ) (m : M) (i : ℕ) (x : ℤ) : ℝ :=
  ∑ o ∈ ops cls mach m i, (32 : ℝ) ^ i * (tent (32 ^ u) (x - A o) : ℝ) / ((32 : ℝ) ^ u) ^ 2

variable (cls : O → ℕ) (mach : O → M)

/-- The work of class `i` that starts in a stretch of length `32 ^ u`. -/
theorem mass_le {u : ℕ} (hu : 0 < u) {A : O → ℤ} {m : M} {i : ℕ} {Q : ℝ}
    (hQ : ∀ x, dens cls mach u A m i x ≤ Q) (z : ℤ) :
    (((ops cls mach m i).filter fun o => z ≤ A o ∧ A o < z + 32 ^ u).card : ℝ) * 32 ^ i ≤
      2 * 32 ^ u * Q := by
  obtain ⟨H, hH⟩ : ∃ H : ℤ, (32 : ℤ) ^ u = 2 * H := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
    exact ⟨16 * 32 ^ n, by rw [pow_succ]; ring⟩
  have hL : (0 : ℝ) < 32 ^ u := by positivity
  have hHr : (32 : ℝ) ^ u = 2 * H := by exact_mod_cast hH
  have h1 := hQ (z + 2 * H + H - 1)
  have h2 : ∑ o ∈ (ops cls mach m i).filter (fun o => z ≤ A o ∧ A o < z + 32 ^ u),
      (32 : ℝ) ^ i * H / ((32 : ℝ) ^ u) ^ 2 ≤ Q := by
    refine le_trans ?_ h1
    unfold dens
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_)
    · intro o ho
      rw [mem_filter, hH] at ho
      have h3 : H ≤ tent (32 ^ u) (z + 2 * H + H - 1 - A o) := by
        rw [hH]; unfold tent; omega
      have h4 : (H : ℝ) ≤ (tent (32 ^ u) (z + 2 * H + H - 1 - A o) : ℝ) := by exact_mod_cast h3
      gcongr
    · intro o _ _
      have : (0 : ℝ) ≤ (tent (32 ^ u) (z + 2 * H + H - 1 - A o) : ℝ) := by
        exact_mod_cast tent_nonneg _ _
      positivity
  rw [sum_const, nsmul_eq_mul] at h2
  set c := (((ops cls mach m i).filter fun o => z ≤ A o ∧ A o < z + 32 ^ u).card : ℝ)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h2
  have h5 : c * 32 ^ i * 32 ^ u ≤ 2 * 32 ^ u * Q * 32 ^ u := by
    have : (H : ℝ) = 32 ^ u / 2 := by rw [hHr]; ring
    rw [this] at h2
    nlinarith
  exact le_of_mul_le_mul_right h5 hL

/-- The work of class `i` that starts in `n` stretches one after the other. -/
theorem mass_le_mul {u : ℕ} (hu : 0 < u) {A : O → ℤ} {m : M} {i : ℕ} {Q : ℝ}
    (hQ : ∀ x, dens cls mach u A m i x ≤ Q) (z : ℤ) (n : ℕ) :
    (((ops cls mach m i).filter fun o => z ≤ A o ∧ A o < z + n * 32 ^ u).card : ℝ) * 32 ^ i ≤
      n * (2 * 32 ^ u * Q) := by
  classical
  induction n with
  | zero =>
    have : ((ops cls mach m i).filter fun o => z ≤ A o ∧ A o < z + ((0 : ℕ) : ℤ) * 32 ^ u) = ∅ := by
      rw [filter_eq_empty_iff]; intro o _; push_cast; rw [zero_mul]; omega
    rw [this]; simp
  | succ n ih =>
    have h1 := mass_le cls mach hu hQ (z + n * 32 ^ u)
    have h2 : ((ops cls mach m i).filter fun o => z ≤ A o ∧ A o < z + ((n + 1 : ℕ) : ℤ) * 32 ^ u) ⊆
        ((ops cls mach m i).filter fun o => z ≤ A o ∧ A o < z + n * 32 ^ u) ∪
        ((ops cls mach m i).filter fun o => z + n * 32 ^ u ≤ A o ∧ A o < z + n * 32 ^ u + 32 ^ u) := by
      intro o ho
      rw [mem_union, mem_filter, mem_filter]
      rw [mem_filter] at ho
      push_cast at ho
      rw [add_mul, one_mul] at ho
      by_cases h : A o < z + n * 32 ^ u
      · exact Or.inl ⟨ho.1, ho.2.1, h⟩
      · exact Or.inr ⟨ho.1, not_lt.1 h, by linarith [ho.2.2]⟩
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 : (((ops cls mach m i).filter fun o => z ≤ A o ∧ A o < z + ((n + 1 : ℕ) : ℤ) * 32 ^ u).card : ℝ) ≤
        (((ops cls mach m i).filter fun o => z ≤ A o ∧ A o < z + n * 32 ^ u).card : ℝ) +
        (((ops cls mach m i).filter fun o => z + n * 32 ^ u ≤ A o ∧ A o < z + n * 32 ^ u + 32 ^ u).card : ℝ) := by
      exact_mod_cast h3
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 32 ^ i)
    rw [add_mul] at h5
    push_cast at h5 ⊢
    linarith

/-- The density at level `n + 1` is the average of the densities at level `n` over the digits. -/
theorem dens_avg (n : ℕ) (A : O → ℤ) (m : M) (i : ℕ) (x : ℤ) :
    dens cls mach (n + 1) A m i x = (∑ d ∈ range 32, ∑ d' ∈ range 32,
      dens cls mach n (fun o => A o + ((d + d' : ℕ) : ℤ) * 32 ^ n) m i x) / 1024 := by
  have h1 : ∀ v : ℤ, tent (32 ^ (n + 1)) v =
      ∑ d ∈ range 32, ∑ d' ∈ range 32, tent (32 ^ n) (v - ((d + d' : ℕ) : ℤ) * 32 ^ n) := by
    intro v
    have := tent_mul (32 ^ n) 32 v
    push_cast at this ⊢
    rw [pow_succ, mul_comm]; exact this
  have h2 : ∀ f : ℕ → ℕ → O → ℝ, ∑ d ∈ range 32, ∑ d' ∈ range 32, ∑ o ∈ ops cls mach m i, f d d' o =
      ∑ o ∈ ops cls mach m i, ∑ d ∈ range 32, ∑ d' ∈ range 32, f d d' o := by
    intro f
    calc _ = ∑ d ∈ range 32, ∑ o ∈ ops cls mach m i, ∑ d' ∈ range 32, f d d' o :=
          sum_congr rfl fun d _ => sum_comm
      _ = _ := sum_comm
  unfold dens
  rw [h2, sum_div]
  refine sum_congr rfl fun o _ => ?_
  rw [h1]
  push_cast
  rw [mul_sum, sum_div, sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum, sum_div, sum_div]
  refine sum_congr rfl fun d' _ => ?_
  rw [sub_sub, pow_succ]
  field_simp
  ring

end JobShop
