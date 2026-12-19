import conjectures.queue_treewidth.Bounds
import conjectures.queue_treewidth.Return
import conjectures.queue_treewidth.Span

namespace QueueTreewidth
open Finset
variable {r : ℕ → ℕ} {m n d R : ℕ}

private theorem percent (h : Profile r m n d R) (ha : 7*R ≤ n)
    (j p : ℕ) (hj : j < m) (hp : 0 < p) (hb : p ≤ 100)
    (test : p*(100+3*p)*R + 100*100*(4*d + 2*(∑ i ∈ range j, r i)) < p*100*n) :
    100 * r j < p * R := by
  by_contra! hbad
  have hc : cut R p 100 ≤ r j := le_of_not_gt fun H =>
    (not_lt_of_ge hbad) ((cut_lt (by decide : 0 < 100)).mp H)
  have := tailBound h hj hc
  have hh := threshold h ha p 100 hp hb
  omega

private theorem middle (h : Profile r m n d R) (hn : 16*d < n)
    (ha : 7*R ≤ n) (hb : n < 14*R) : False := by
  have hd := h.deficit
  have hm : 3 ≤ m := by
    have := h.large
    by_contra! H
    have E := Nat.mul_le_mul_right R (show m ≤ 2 by omega)
    have H' := prefixBound h (j := 0) (by omega)
    simp at H'
    omega
  have p := prefixBound h (j := 2) (by omega)
  have p' := prefixBound h (j := 3) (by omega)
  simp only [sum_range_succ, sum_range_zero, zero_add] at p p'
  by_cases h8 : n < 8*R
  · have x := percent h ha 0 36 (by omega) (by decide) (by decide) (by simp; omega)
    have y := percent h ha 1 58 (by omega) (by decide) (by decide)
      (by simp only [sum_range_succ, sum_range_zero, zero_add]; omega)
    omega
  by_cases h9 : n < 9*R
  · have x := percent h ha 0 34 (by omega) (by decide) (by decide) (by simp; omega)
    have y := percent h ha 1 49 (by omega) (by decide) (by decide)
      (by simp only [sum_range_succ, sum_range_zero, zero_add]; omega)
    omega
  by_cases h12 : n < 12*R
  · have x := percent h ha 0 32 (by omega) (by decide) (by decide) (by simp; omega)
    have y := percent h ha 1 44 (by omega) (by decide) (by decide)
      (by simp only [sum_range_succ, sum_range_zero, zero_add]; omega)
    have z := percent h ha 2 62 (by omega) (by decide) (by decide)
      (by simp only [sum_range_succ, sum_range_zero, zero_add]; omega)
    omega
  have x := percent h ha 0 30 (by omega) (by decide) (by decide) (by simp; omega)
  have y := percent h ha 1 37 (by omega) (by decide) (by decide)
    (by simp only [sum_range_succ, sum_range_zero, zero_add]; omega)
  have z := percent h ha 2 45 (by omega) (by decide) (by decide)
    (by simp only [sum_range_succ, sum_range_zero, zero_add]; omega)
  omega

private theorem large (h : Profile r m n d R) (hn : 16*d < n)
    (ha : 14*R ≤ n) : False := by
  have pay : 2*tail r m (cut R 1 3) + tail r m (cut R 1 2) + tail r m (cut R 2 3)
      + 2*n ≤ 2*(m*R) := by
    rw [← h.total]
    unfold tail
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, mul_left_comm, ← card_range m, ← smul_eq_mul, ← sum_const, card_range]
    apply sum_le_sum
    intro i hi
    have := h.bound i (mem_range.mp hi)
    simp only [cut_lt (by decide : 0 < 3), cut_lt (by decide : 0 < 2)]
    split_ifs <;> omega
  have h7 : 7*R ≤ n := by omega
  have u := threshold h h7 1 3 (by decide) (by decide)
  have v := threshold h h7 1 2 (by decide) (by decide)
  have w := threshold h h7 2 3 (by decide) (by decide)
  have hd := h.deficit
  omega

end QueueTreewidth

open QueueTreewidth in
theorem result : Claim := by
  refine ⟨spanBound, returnBound, ?_⟩
  intro r m n d R h
  by_contra! hn
  by_cases ha : n < 7*R
  · exact small h hn ha
  by_cases hb : n < 14*R
  · exact middle h hn (by omega) hb
  exact large h hn (by omega)
