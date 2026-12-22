import conjectures.queue_delay.Merge

namespace Delay
open Finset Real
open scoped Classical

variable {X : Type} {D : ℕ}

theorem stack_size (hd : 1 ≤ D) {s : Stack D X} (sh : Shape 0 s)
    (small : mass s ≤ 2^D) : (live s).card < 32*D^3 := by
  have n : s.length ≤ 3*D := by
    cases sh with
    | empty => simp
    | @one _ a s ha t =>
      simp only [mass,ha,pow_zero] at small
      have := length_bound t (D := D) (by omega)
      simp only [List.length_cons]
      omega
    | @two _ a b s ha hb t =>
      simp only [mass,ha,hb,pow_zero] at small
      have := length_bound t (D := D) (by omega)
      simp only [List.length_cons]
      omega
    | @three _ a b c s ha hb hc t =>
      simp only [mass,ha,hb,hc,pow_zero] at small
      have := length_bound t (D := D) (by omega)
      simp only [List.length_cons]
      omega
  apply lt_of_le_of_lt ((space s).trans (Nat.mul_le_mul_right _ n))
  rw [slots,show 3*D*(8*D^2) = 24*D^3 by ring]
  have pos : 0 < D^3 := by positivity
  omega

theorem energy_nonneg (s : Stack D X) : 0 ≤ energy s := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih => exact add_nonneg (pot_nonneg _) ih

theorem count {s : Stack D X} {A : Finset X} {u : ℝ} (cv : covered A s u)
    (full : live s ⊆ A) (small : mass s ≤ 2^D) (bound : energy s ≤ 2^D * (4:ℝ)^D) :
    (mass s : ℝ) * (4*(D:ℝ)^2) ≤ u := by
  induction s generalizing u with
  | nil => simpa [mass] using (show (0:ℝ) ≤ u from cv)
  | cons a s ih =>
    obtain ⟨B,z,w,_,tail⟩ := cv
    rw [mass] at small
    rw [energy] at bound
    have le : a.level ≤ D := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_add_right _ _).trans small)
    have log : z ≤ 3*D := by
      have e : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
      apply exp_le_exp.mp
      calc
        exp z ≤ pot a.tests := pot_mem w
        _ ≤ 2^D * (4:ℝ)^D := (le_add_of_nonneg_right (energy_nonneg _)).trans bound
        _ = (2:ℝ)^(3*D) := by rw [pow_mul,← mul_pow]; norm_num
        _ ≤ (exp 1)^(3*D) := pow_le_pow_left₀ (by norm_num) e _
        _ = _ := by rw [← exp_nat_mul]; simp
    have hit : hits a.p A = slots D := by
      have h : ∀ i, bit A (a.p i) = 1 :=
        fun i => ite_eq_left (full (mem_union_left _ (mem_rows _ i)))
      simp [hits,h]
    have charge : (2:ℝ)^a.level * (4*(D:ℝ)^2) ≤ bill a A z := by
      unfold bill
      rw [hit,slots]
      push_cast
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have real : (a.level:ℝ) ≤ D := by exact_mod_cast le
      nlinarith
    have old := ih tail (subset_union_right.trans full) ((Nat.le_add_left _ _).trans small)
      ((le_add_of_nonneg_left (pot_nonneg _)).trans bound)
    rw [mass]
    push_cast
    linarith only [charge,old]

theorem enough (hd : 1 ≤ D) {s : Stack D X} {A : Finset X} (m : mass s = 2^D)
    (cv : covered A s (A.card * (slots D:ℝ))) (full : live s ⊆ A)
    (bound : energy s ≤ 2^D * (4:ℝ)^D) : 2^D ≤ 2*A.card := by
  have h := count cv full m.le bound
  rw [m,slots] at h
  push_cast at h
  have real : (2:ℝ)^D ≤ 2*A.card := by
    by_contra! e
    have pos : 0 < 4*(D:ℝ)^2 := by positivity
    linarith only [h,mul_lt_mul_of_pos_right e pos]
  exact_mod_cast real

end Delay
