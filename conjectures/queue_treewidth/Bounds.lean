import conjectures.queue_treewidth.Statement
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace QueueTreewidth
open Finset
variable {r : ℕ → ℕ} {m n d R : ℕ}

theorem prefixBound (h : Profile r m n d R) {j : ℕ} (hj : j ≤ m) :
    n + j * R ≤ (∑ i ∈ range j, r i) + m * R := by
  have H := sum_le_sum (s := range (m-j)) (f := fun i => r (j+i)) (g := fun _ => R)
    (fun i hi => h.bound _ (by have := mem_range.mp hi; omega))
  simp only [sum_const, card_range, smul_eq_mul] at H
  have E := sum_range_add r j (m-j)
  rw [Nat.add_sub_of_le hj, h.total] at E
  have F : (m-j)*R + j*R = m*R := by rw [← Nat.add_mul, Nat.sub_add_cancel hj]
  omega

theorem tailBound (h : Profile r m n d R) {j t : ℕ} (hj : j < m) (ht : t ≤ r j) :
    tail r m t ≤ ∑ i ∈ range j, r i := by
  unfold tail
  have E := sum_range_add (fun i => if r i < t then r i else 0) j (m-j)
  rw [Nat.add_sub_of_le hj.le] at E
  rw [E, sum_eq_zero (s := range (m-j)), add_zero]
  · exact sum_le_sum fun i _ => by split <;> omega
  · intro i hi
    have := h.ordered j (j+i) (by omega) (by have := mem_range.mp hi; omega)
    simp [show ¬r (j+i) < t by omega]

theorem small (h : Profile r m n d R) (hn : 16*d < n) (ha : n < 7*R) : False := by
  have hm := h.many
  have hd := h.deficit
  have hp := h.pos 0 (by omega)
  have hr := h.bound 0 (by omega)
  have h2 := Nat.mul_le_mul_right R hm
  have hl := h.large
  have p := prefixBound h (j := 1) (by omega)
  have p' := prefixBound h (j := 2) (by omega)
  simp only [sum_range_succ, sum_range_zero, zero_add] at p p'
  by_cases H : d < r 0
  · have T := tailBound h (j := 0) (t := d+1) (by omega) (by omega)
    simp at T
    obtain ⟨u,v,hu,hv,hs⟩ := h.refill (d+1) (by omega) (by omega)
    have hu0 : u = 0 := by nlinarith
    have hv0 : v = 0 := by nlinarith
    simp [hu0,hv0] at hs
    omega
  have hm7 : m ≤ 7 := by
    by_contra! h8
    have := Nat.mul_le_mul_right R h8
    omega
  have := Nat.mul_le_mul_right R hm7
  have h1 := h.bound 1 (by omega)
  have T := tailBound h (j := 1) (t := 2*d+1) (by omega) (by omega)
  simp at T
  obtain ⟨u,v,hu,hv,hs⟩ := h.refill (2*d+1) (by omega) (by omega)
  have hu0 : u = 0 := by nlinarith
  have hv0 : v = 0 := by nlinarith
  simp [hu0,hv0] at hs
  omega

def cut (R p b : ℕ) := (p*R + (b-1)) / b

theorem cut_lt {p b i : ℕ} (hb : 0 < b) : i < cut R p b ↔ b*i < p*R := by
  unfold cut
  rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hb, Nat.succ_mul, Nat.mul_comm i]
  omega

/-- Clear the denominators of (5), using a threshold p/b. -/
theorem threshold (h : Profile r m n d R) (ha : 7*R ≤ n)
    (p b : ℕ) (hp : 0 < p) (hb : p ≤ b) :
    p*b*n ≤ p*(b+3*p)*R + b*b*(4*d + 2*tail r m (cut R p b)) := by
  let t := cut R p b
  have hr := h.pos 0 (by have := h.many; omega)
  have hr' := h.bound 0 (by have := h.many; omega)
  have hR : 0 < R := by omega
  have hB : 0 < b := by omega
  have ht : 0 < t := (cut_lt hB).mpr (by rw [Nat.mul_zero]; exact Nat.mul_pos hp hR)
  have htR : t ≤ R := le_of_not_gt fun H =>
    (not_lt_of_ge (Nat.mul_le_mul_right R hb)) ((cut_lt hB).mp H)
  have hpt : p*R ≤ b*t := le_of_not_gt fun H => (lt_irrefl t) ((cut_lt hB).mpr H)
  obtain ⟨u,v,hu,hv,hs⟩ := h.refill t ht htR
  have ht' : n*t ≤ R*t + 3*t*t + R*(4*d+2*tail r m t) := by
    nlinarith only [Nat.mul_le_mul_right t hs, Nat.mul_le_mul_left R hu, Nat.mul_le_mul_left R hv]
  have hmono : b*R + 3*(p*R+b*t) ≤ b*n := by
    nlinarith only [hpt,Nat.mul_le_mul_left b htR,Nat.mul_le_mul_left b ha]
  have hh := Nat.mul_le_mul_left (b*b) ht'
  have he := Nat.mul_le_mul_left (b*t - p*R) hmono
  have eq := Nat.sub_add_cancel hpt
  change p*b*n ≤ p*(b+3*p)*R + b*b*(4*d + 2*tail r m t)
  apply le_of_mul_le_mul_right _ hR
  nlinarith only [hh, he, congrArg (fun z => z * (b*R+3*(p*R+b*t))) eq,
    congrArg (fun z => z * (b*n)) eq]

end QueueTreewidth
