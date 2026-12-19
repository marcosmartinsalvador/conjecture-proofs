import Mathlib
import conjectures.tripartite_odd.Statement

/-!
# Profiles (PROOF.md, section 8)

A profile is a triple of positive numbers `(p, q, u)` with sum `L`: the numbers of sides of
one cycle on the three pairs of parts (1,2), (0,2), (0,1). `reduce_profile` takes 4 off a
largest entry until the sum is 9 or 11. `profiles_exist` writes `(bc, ac, ab)` as a sum of
`n ≥ 2` profiles each of which has `q = 1` or `u = 1`.
-/

namespace TripartiteOdd

open Finset

theorem reduce_profile (p q u : ℕ) (hp : 0 < p) (hq : 0 < q) (hu : 0 < u)
    (hodd : (p + q + u) % 2 = 1) (h9 : 9 ≤ p + q + u) :
    ∃ p0 q0 u0 x0 x1 x2 : ℕ, 0 < p0 ∧ 0 < q0 ∧ 0 < u0 ∧
      (p0 + q0 + u0 = 9 ∨ p0 + q0 + u0 = 11) ∧
      p = p0 + 4 * x0 ∧ q = q0 + 4 * x1 ∧ u = u0 + 4 * x2 := by
  induction hN : p + q + u using Nat.strong_induction_on generalizing p q u with
  | _ N ih =>
    subst hN
    by_cases hs : p + q + u ≤ 11
    · exact ⟨p, q, u, 0, 0, 0, hp, hq, hu, by omega, by omega, by omega, by omega⟩
    · rcases (show 5 ≤ p ∨ 5 ≤ q ∨ 5 ≤ u by omega) with h | h | h
      · obtain ⟨p0, q0, u0, x0, x1, x2, h1, h2, h3, h4, h5, h6, h7⟩ :=
          ih (p - 4 + q + u) (by omega) (p - 4) q u (by omega) hq hu (by omega) (by omega) rfl
        exact ⟨p0, q0, u0, x0 + 1, x1, x2, h1, h2, h3, h4, by omega, h6, h7⟩
      · obtain ⟨p0, q0, u0, x0, x1, x2, h1, h2, h3, h4, h5, h6, h7⟩ :=
          ih (p + (q - 4) + u) (by omega) p (q - 4) u hp (by omega) hu (by omega) (by omega) rfl
        exact ⟨p0, q0, u0, x0, x1 + 1, x2, h1, h2, h3, h4, h5, by omega, h7⟩
      · obtain ⟨p0, q0, u0, x0, x1, x2, h1, h2, h3, h4, h5, h6, h7⟩ :=
          ih (p + q + (u - 4)) (by omega) p q (u - 4) hp hq (by omega) (by omega) (by omega) rfl
        exact ⟨p0, q0, u0, x0, x1, x2 + 1, h1, h2, h3, h4, h5, h6, by omega⟩

private lemma prof_sum_min (d : ℕ) : ∀ n Y : ℕ, Y ≤ n * d →
    ∑ i ∈ range n, min d (Y - i * d) = Y := by
  intro n
  induction n with
  | zero => intro Y hY; simp at hY; simp [hY]
  | succ n ih =>
    intro Y hY
    rw [Finset.sum_range_succ']
    have h1 : ∀ i, Y - (i + 1) * d = (Y - d) - i * d := by
      intro i; rw [Nat.sub_sub, add_mul, one_mul, add_comm]
    simp_rw [h1]
    rw [ih (Y - d) (by rw [add_mul, one_mul] at hY; omega)]
    simp only [zero_mul, Nat.sub_zero]
    omega

private lemma prof_key (n d i X Y Z : ℕ) (hi : i < n) (hn2 : 2 ≤ n) (hXY : Y ≤ X) (hYZ : Z ≤ Y)
    (hsum : X + Y + Z = n * d) : Y ≤ i * d ∨ Z ≤ (n - 1 - i) * d := by
  by_contra hc
  simp only [not_or, not_le] at hc
  obtain ⟨h1, h2⟩ := hc
  have hS : i * d + (n - 1 - i) * d + d = n * d := by
    rw [← add_mul, ← Nat.succ_mul]; congr 1; omega
  rcases (show n = 2 ∨ 3 ≤ n by omega) with h | h
  · subst h
    interval_cases i <;> simp at h1 h2 hS <;> omega
  · have h3 : 2 * d ≤ i * d + (n - 1 - i) * d := by
      rw [← add_mul]; exact Nat.mul_le_mul_right d (by omega)
    omega

theorem profiles_exist (L a b c n : ℕ) (hL : 9 ≤ L) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hn : n * L = a * b + a * c + b * c) (hn2 : 2 ≤ n) (hnab : n ≤ a * b) :
    ∃ P : Fin n → Fin 3 → ℕ, (∀ i e, 0 < P i e) ∧ (∀ i, P i 0 + P i 1 + P i 2 = L) ∧
      (∀ i, P i 1 = 1 ∨ P i 2 = 1) ∧ (∀ e, ∑ i, P i e = ![b * c, a * c, a * b] e) := by
  set d := L - 3 with hd
  have hab' : a * b ≤ a * c := Nat.mul_le_mul_left a hbc
  have hac' : a * c ≤ b * c := Nat.mul_le_mul_right c hab
  have hnd : n * L = n * d + 3 * n := by
    rw [show L = d + 3 by omega]; ring
  set Y := a * c - n with hY
  set Z := a * b - n with hZ
  set X := b * c - n with hX
  have hsum : X + Y + Z = n * d := by omega
  have hYle : Y ≤ n * d := by omega
  have hZle : Z ≤ n * d := by omega
  let ey : ℕ → ℕ := fun i => min d (Y - i * d)
  let ez : ℕ → ℕ := fun i => min d (Z - (n - 1 - i) * d)
  have hkey : ∀ i, i < n → ey i = 0 ∨ ez i = 0 := by
    intro i hi
    rcases prof_key n d i X Y Z hi hn2 (by omega) (by omega) hsum with h | h
    · left; simp only [ey]; omega
    · right; simp only [ez]; omega
  have hle : ∀ i, ey i ≤ d := fun i => min_le_left _ _
  have hle' : ∀ i, ez i ≤ d := fun i => min_le_left _ _
  have hsY : ∑ i : Fin n, ey i.val = Y := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ey i) n]
    exact prof_sum_min d n Y hYle
  have hsZ : ∑ i : Fin n, ez i.val = Z := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ez i) n]
    simp only [ez]
    rw [Finset.sum_range_reflect (fun j => min d (Z - j * d)) n]
    exact prof_sum_min d n Z hZle
  refine ⟨fun i => ![L - 2 - ey i.val - ez i.val, 1 + ey i.val, 1 + ez i.val], ?_, ?_, ?_, ?_⟩
  · intro i e
    have := hkey i.val i.isLt
    have := hle i.val
    have := hle' i.val
    fin_cases e <;> simp <;> omega
  · intro i
    have := hkey i.val i.isLt
    have := hle i.val
    have := hle' i.val
    simp
    omega
  · intro i
    rcases hkey i.val i.isLt with h | h
    · left; simp [h]
    · right; simp [h]
  · have hrow : ∀ i : Fin n, (L - 2 - ey i.val - ez i.val) + (1 + ey i.val) + (1 + ez i.val) = L := by
      intro i
      have := hkey i.val i.isLt
      have := hle i.val
      have := hle' i.val
      omega
    have htot : ∑ i : Fin n, ((L - 2 - ey i.val - ez i.val) + (1 + ey i.val) + (1 + ez i.val))
        = n * L := by
      rw [Finset.sum_congr rfl (fun i _ => hrow i)]; simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib] at htot
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      at htot
    rw [hsY, hsZ] at htot
    intro e
    fin_cases e
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      omega
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Finset.sum_add_distrib, hsY]; simp; omega
    · simp
      rw [Finset.sum_add_distrib, hsZ]; simp; omega

end TripartiteOdd
