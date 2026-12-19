import conjectures.tripartite_odd.Tables

/-!
# Solving on types with the unit minor (PROOF.md, sections 2 and 3, inequality (2))
-/

open Finset

namespace TripartiteOdd

/-! ### Expanding sums over the twelve types, and the zero lemma

A vector legal for `k₀` that vanishes on the 31 rows vanishes: the 17 equations of `GLegal`
determine the 17 other unordered pairs. Each of them is twice an integer combination of the
equations (coefficients computed by exact elimination, checked here by `linear_combination`).
-/

private theorem ts_sum12 (f : Fin 12 → ℤ) :
    ∑ y, f y = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring_nf
  rfl

private theorem ts_zero4 (E : Ty → Ty → ℤ) (hE : GLegal tp (sgnZ sig1) 4 E)
    (hr : ∀ r, E (rows0 4 r).1 (rows0 4 r).2 = 0) (x y : Ty) : E x y = 0 := by
  have b0 := hE.bal 0
  have b1 := hE.bal 1
  have b2 := hE.bal 2
  have b3 := hE.bal 3
  have b4 := hE.bal 4
  have b5 := hE.bal 5
  have b6 := hE.bal 6
  have b7 := hE.bal 7
  have b8 := hE.bal 8
  have b9 := hE.bal 9
  have b10 := hE.bal 10
  have b11 := hE.bal 11
  have a0 := hE.arow 0 (by decide)
  have a1 := hE.arow 1 (by decide)
  have a2 := hE.arow 2 (by decide)
  have a3 := hE.arow 3 (by decide)
  have g := hE.glob
  simp only [ts_sum12] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 a0 a1 a2 a3 g
  simp (config := {decide := true}) only [sgnZ, ite_true, ite_false] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 a0 a1 a2 a3 g
  have e_1_10 : E 1 10 = 0 := hr 0
  have e_1_6 : E 1 6 = 0 := hr 1
  have e_3_11 : E 3 11 = 0 := hr 2
  have e_2_10 : E 2 10 = 0 := hr 3
  have e_2_4 : E 2 4 = 0 := hr 4
  have e_3_4 : E 3 4 = 0 := hr 5
  have e_3_8 : E 3 8 = 0 := hr 6
  have e_1_9 : E 1 9 = 0 := hr 7
  have e_0_4 : E 0 4 = 0 := hr 8
  have e_3_5 : E 3 5 = 0 := hr 9
  have e_0_8 : E 0 8 = 0 := hr 10
  have e_2_9 : E 2 9 = 0 := hr 11
  have e_2_6 : E 2 6 = 0 := hr 12
  have e_0_7 : E 0 7 = 0 := hr 13
  have e_2_7 : E 2 7 = 0 := hr 14
  have e_1_7 : E 1 7 = 0 := hr 15
  have e_0_9 : E 0 9 = 0 := hr 16
  have e_2_11 : E 2 11 = 0 := hr 17
  have e_3_6 : E 3 6 = 0 := hr 18
  have e_1_8 : E 1 8 = 0 := hr 19
  have e_0_10 : E 0 10 = 0 := hr 20
  have e_3_10 : E 3 10 = 0 := hr 21
  have e_0_11 : E 0 11 = 0 := hr 22
  have e_1_11 : E 1 11 = 0 := hr 23
  have e_5_11 : E 5 11 = 0 := hr 24
  have e_7_8 : E 7 8 = 0 := hr 25
  have e_4_9 : E 4 9 = 0 := hr 26
  have e_7_9 : E 7 9 = 0 := hr 27
  have e_7_10 : E 7 10 = 0 := hr 28
  have e_4_10 : E 4 10 = 0 := hr 29
  have e_4_8 : E 4 8 = 0 := hr 30
  have e_0_0 : E 0 0 = 0 := hE.supp 0 0 (by decide)
  have e_0_1 : E 0 1 = 0 := hE.supp 0 1 (by decide)
  have e_0_2 : E 0 2 = 0 := hE.supp 0 2 (by decide)
  have e_0_3 : E 0 3 = 0 := hE.supp 0 3 (by decide)
  have s_0_4 : E 4 0 = E 0 4 := hE.sym 4 0
  have s_0_5 : E 5 0 = E 0 5 := hE.sym 5 0
  have s_0_6 : E 6 0 = E 0 6 := hE.sym 6 0
  have s_0_7 : E 7 0 = E 0 7 := hE.sym 7 0
  have s_0_8 : E 8 0 = E 0 8 := hE.sym 8 0
  have s_0_9 : E 9 0 = E 0 9 := hE.sym 9 0
  have s_0_10 : E 10 0 = E 0 10 := hE.sym 10 0
  have s_0_11 : E 11 0 = E 0 11 := hE.sym 11 0
  have e_1_0 : E 1 0 = 0 := hE.supp 1 0 (by decide)
  have e_1_1 : E 1 1 = 0 := hE.supp 1 1 (by decide)
  have e_1_2 : E 1 2 = 0 := hE.supp 1 2 (by decide)
  have e_1_3 : E 1 3 = 0 := hE.supp 1 3 (by decide)
  have s_1_4 : E 4 1 = E 1 4 := hE.sym 4 1
  have s_1_5 : E 5 1 = E 1 5 := hE.sym 5 1
  have s_1_6 : E 6 1 = E 1 6 := hE.sym 6 1
  have s_1_7 : E 7 1 = E 1 7 := hE.sym 7 1
  have s_1_8 : E 8 1 = E 1 8 := hE.sym 8 1
  have s_1_9 : E 9 1 = E 1 9 := hE.sym 9 1
  have s_1_10 : E 10 1 = E 1 10 := hE.sym 10 1
  have s_1_11 : E 11 1 = E 1 11 := hE.sym 11 1
  have e_2_0 : E 2 0 = 0 := hE.supp 2 0 (by decide)
  have e_2_1 : E 2 1 = 0 := hE.supp 2 1 (by decide)
  have e_2_2 : E 2 2 = 0 := hE.supp 2 2 (by decide)
  have e_2_3 : E 2 3 = 0 := hE.supp 2 3 (by decide)
  have s_2_4 : E 4 2 = E 2 4 := hE.sym 4 2
  have s_2_5 : E 5 2 = E 2 5 := hE.sym 5 2
  have s_2_6 : E 6 2 = E 2 6 := hE.sym 6 2
  have s_2_7 : E 7 2 = E 2 7 := hE.sym 7 2
  have s_2_8 : E 8 2 = E 2 8 := hE.sym 8 2
  have s_2_9 : E 9 2 = E 2 9 := hE.sym 9 2
  have s_2_10 : E 10 2 = E 2 10 := hE.sym 10 2
  have s_2_11 : E 11 2 = E 2 11 := hE.sym 11 2
  have e_3_0 : E 3 0 = 0 := hE.supp 3 0 (by decide)
  have e_3_1 : E 3 1 = 0 := hE.supp 3 1 (by decide)
  have e_3_2 : E 3 2 = 0 := hE.supp 3 2 (by decide)
  have e_3_3 : E 3 3 = 0 := hE.supp 3 3 (by decide)
  have s_3_4 : E 4 3 = E 3 4 := hE.sym 4 3
  have s_3_5 : E 5 3 = E 3 5 := hE.sym 5 3
  have s_3_6 : E 6 3 = E 3 6 := hE.sym 6 3
  have s_3_7 : E 7 3 = E 3 7 := hE.sym 7 3
  have s_3_8 : E 8 3 = E 3 8 := hE.sym 8 3
  have s_3_9 : E 9 3 = E 3 9 := hE.sym 9 3
  have s_3_10 : E 10 3 = E 3 10 := hE.sym 10 3
  have s_3_11 : E 11 3 = E 3 11 := hE.sym 11 3
  have e_4_4 : E 4 4 = 0 := hE.supp 4 4 (by decide)
  have e_4_5 : E 4 5 = 0 := hE.supp 4 5 (by decide)
  have e_4_6 : E 4 6 = 0 := hE.supp 4 6 (by decide)
  have e_4_7 : E 4 7 = 0 := hE.supp 4 7 (by decide)
  have s_4_8 : E 8 4 = E 4 8 := hE.sym 8 4
  have s_4_9 : E 9 4 = E 4 9 := hE.sym 9 4
  have s_4_10 : E 10 4 = E 4 10 := hE.sym 10 4
  have s_4_11 : E 11 4 = E 4 11 := hE.sym 11 4
  have e_5_4 : E 5 4 = 0 := hE.supp 5 4 (by decide)
  have e_5_5 : E 5 5 = 0 := hE.supp 5 5 (by decide)
  have e_5_6 : E 5 6 = 0 := hE.supp 5 6 (by decide)
  have e_5_7 : E 5 7 = 0 := hE.supp 5 7 (by decide)
  have s_5_8 : E 8 5 = E 5 8 := hE.sym 8 5
  have s_5_9 : E 9 5 = E 5 9 := hE.sym 9 5
  have s_5_10 : E 10 5 = E 5 10 := hE.sym 10 5
  have s_5_11 : E 11 5 = E 5 11 := hE.sym 11 5
  have e_6_4 : E 6 4 = 0 := hE.supp 6 4 (by decide)
  have e_6_5 : E 6 5 = 0 := hE.supp 6 5 (by decide)
  have e_6_6 : E 6 6 = 0 := hE.supp 6 6 (by decide)
  have e_6_7 : E 6 7 = 0 := hE.supp 6 7 (by decide)
  have s_6_8 : E 8 6 = E 6 8 := hE.sym 8 6
  have s_6_9 : E 9 6 = E 6 9 := hE.sym 9 6
  have s_6_10 : E 10 6 = E 6 10 := hE.sym 10 6
  have s_6_11 : E 11 6 = E 6 11 := hE.sym 11 6
  have e_7_4 : E 7 4 = 0 := hE.supp 7 4 (by decide)
  have e_7_5 : E 7 5 = 0 := hE.supp 7 5 (by decide)
  have e_7_6 : E 7 6 = 0 := hE.supp 7 6 (by decide)
  have e_7_7 : E 7 7 = 0 := hE.supp 7 7 (by decide)
  have s_7_8 : E 8 7 = E 7 8 := hE.sym 8 7
  have s_7_9 : E 9 7 = E 7 9 := hE.sym 9 7
  have s_7_10 : E 10 7 = E 7 10 := hE.sym 10 7
  have s_7_11 : E 11 7 = E 7 11 := hE.sym 11 7
  have e_8_8 : E 8 8 = 0 := hE.supp 8 8 (by decide)
  have e_8_9 : E 8 9 = 0 := hE.supp 8 9 (by decide)
  have e_8_10 : E 8 10 = 0 := hE.supp 8 10 (by decide)
  have e_8_11 : E 8 11 = 0 := hE.supp 8 11 (by decide)
  have e_9_8 : E 9 8 = 0 := hE.supp 9 8 (by decide)
  have e_9_9 : E 9 9 = 0 := hE.supp 9 9 (by decide)
  have e_9_10 : E 9 10 = 0 := hE.supp 9 10 (by decide)
  have e_9_11 : E 9 11 = 0 := hE.supp 9 11 (by decide)
  have e_10_8 : E 10 8 = 0 := hE.supp 10 8 (by decide)
  have e_10_9 : E 10 9 = 0 := hE.supp 10 9 (by decide)
  have e_10_10 : E 10 10 = 0 := hE.supp 10 10 (by decide)
  have e_10_11 : E 10 11 = 0 := hE.supp 10 11 (by decide)
  have e_11_8 : E 11 8 = 0 := hE.supp 11 8 (by decide)
  have e_11_9 : E 11 9 = 0 := hE.supp 11 9 (by decide)
  have e_11_10 : E 11 10 = 0 := hE.supp 11 10 (by decide)
  have e_11_11 : E 11 11 = 0 := hE.supp 11 11 (by decide)
  simp only [s_0_4, s_0_5, s_0_6, s_0_7, s_0_8, s_0_9, s_0_10, s_0_11, s_1_4, s_1_5, s_1_6, s_1_7, s_1_8, s_1_9, s_1_10, s_1_11, s_2_4, s_2_5, s_2_6, s_2_7, s_2_8, s_2_9, s_2_10, s_2_11, s_3_4, s_3_5, s_3_6, s_3_7, s_3_8, s_3_9, s_3_10, s_3_11, s_4_8, s_4_9, s_4_10, s_4_11, s_5_8, s_5_9, s_5_10, s_5_11, s_6_8, s_6_9, s_6_10, s_6_11, s_7_8, s_7_9, s_7_10, s_7_11, e_0_0, e_0_1, e_0_2, e_0_3, e_1_0, e_1_1, e_1_2, e_1_3, e_2_0, e_2_1, e_2_2, e_2_3, e_3_0, e_3_1, e_3_2, e_3_3, e_4_4, e_4_5, e_4_6, e_4_7, e_5_4, e_5_5, e_5_6, e_5_7, e_6_4, e_6_5, e_6_6, e_6_7, e_7_4, e_7_5, e_7_6, e_7_7, e_8_8, e_8_9, e_8_10, e_8_11, e_9_8, e_9_9, e_9_10, e_9_11, e_10_8, e_10_9, e_10_10, e_10_11, e_11_8, e_11_9, e_11_10, e_11_11] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 a0 a1 a2 a3 g
  have e_0_5 : E 0 5 = 0 := by
    have : (2 : ℤ) * E 0 5 = 0 := by linear_combination (-1) * b0 + (1) * a0 + (-2) * e_0_7 + (2) * e_0_9 + (2) * e_0_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_0_6 : E 0 6 = 0 := by
    have : (2 : ℤ) * E 0 6 = 0 := by linear_combination (1) * b0 + (1) * a0 + (-2) * e_0_4 + (2) * e_0_8 + (2) * e_0_11
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_1_4 : E 1 4 = 0 := by
    have : (2 : ℤ) * E 1 4 = 0 := by linear_combination (1) * b1 + (1) * a1 + (-2) * e_1_7 + (2) * e_1_8 + (2) * e_1_11
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_1_5 : E 1 5 = 0 := by
    have : (2 : ℤ) * E 1 5 = 0 := by linear_combination (-1) * b1 + (1) * a1 + (2) * e_1_10 + (-2) * e_1_6 + (2) * e_1_9
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_2_5 : E 2 5 = 0 := by
    have : (2 : ℤ) * E 2 5 = 0 := by linear_combination (-1) * b2 + (1) * a2 + (2) * e_2_9 + (-2) * e_2_6 + (2) * e_2_11
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_2_8 : E 2 8 = 0 := by
    have : (2 : ℤ) * E 2 8 = 0 := by linear_combination (-1) * b2 + (-1) * a2 + (-2) * e_2_10 + (2) * e_2_4 + (2) * e_2_7
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_3_7 : E 3 7 = 0 := by
    have : (2 : ℤ) * E 3 7 = 0 := by linear_combination (1) * b3 + (1) * a3 + (-2) * e_3_4 + (2) * e_3_8 + (2) * e_3_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_3_9 : E 3 9 = 0 := by
    have : (2 : ℤ) * E 3 9 = 0 := by linear_combination (1) * b3 + (-1) * a3 + (-2) * e_3_11 + (2) * e_3_5 + (2) * e_3_6
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_4_11 : E 4 11 = 0 := by
    have : (2 : ℤ) * E 4 11 = 0 := by linear_combination (-1) * b1 + (-2) * b4 + (-1) * a1 + (2) * e_2_4 + (-2) * e_3_4 + (2) * e_0_4 + (2) * e_1_7 + (-2) * e_1_8 + (-2) * e_1_11 + (2) * e_4_9 + (2) * e_4_10 + (-2) * e_4_8
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_5_8 : E 5 8 = 0 := by
    have : (2 : ℤ) * E 5 8 = 0 := by linear_combination (-1) * b0 + (1) * b1 + (1) * b4 + (-1) * b5 + (1) * b6 + (-1) * b7 + (1) * b8 + (1) * b9 + (1) * b10 + (-1) * b11 + (-1) * a2 + (-1) * a3 + (2) * e_1_6 + (-2) * e_3_11 + (-2) * e_2_10 + (2) * e_3_4 + (-2) * e_3_8 + (2) * e_3_5 + (-2) * e_0_8 + (-2) * e_2_9 + (2) * e_2_6 + (2) * e_2_7 + (-2) * e_1_7 + (2) * e_1_8 + (2) * e_4_8
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_5_9 : E 5 9 = 0 := by
    have : (2 : ℤ) * E 5 9 = 0 := by linear_combination (1) * b1 + (-3) * b2 + (3) * b3 + (2) * b4 + (-2) * b7 + (-1) * b8 + (1) * b9 + (-1) * b10 + (-1) * b11 + (7) * a0 + (8) * a1 + (4) * a2 + (2) * a3 + (1) * g + (6) * e_1_10 + (-2) * e_3_11 + (2) * e_2_10 + (4) * e_2_4 + (4) * e_3_4 + (6) * e_3_8 + (8) * e_1_9 + (-2) * e_0_4 + (8) * e_3_5 + (8) * e_0_8 + (6) * e_2_9 + (2) * e_0_7 + (8) * e_2_7 + (-4) * e_1_7 + (6) * e_0_9 + (8) * e_2_11 + (8) * e_3_6 + (8) * e_1_8 + (8) * e_0_10 + (4) * e_3_10 + (8) * e_0_11 + (8) * e_1_11 + (-4) * e_7_8 + (-2) * e_4_9 + (-4) * e_7_10 + (-4) * e_4_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_5_10 : E 5 10 = 0 := by
    have : (2 : ℤ) * E 5 10 = 0 := by linear_combination (-1) * b1 + (2) * b2 + (-3) * b3 + (-1) * b4 + (1) * b5 + (1) * b6 + (1) * b7 + (2) * b8 + (2) * b10 + (-8) * a0 + (-7) * a1 + (-4) * a2 + (-3) * a3 + (-1) * g + (-4) * e_1_10 + (-4) * e_2_10 + (-4) * e_2_4 + (-2) * e_3_4 + (-8) * e_3_8 + (-6) * e_1_9 + (2) * e_0_4 + (-8) * e_3_5 + (-10) * e_0_8 + (-6) * e_2_9 + (-6) * e_2_7 + (2) * e_1_7 + (-8) * e_0_9 + (-6) * e_2_11 + (-8) * e_3_6 + (-6) * e_1_8 + (-10) * e_0_10 + (-4) * e_3_10 + (-8) * e_0_11 + (-8) * e_1_11 + (2) * e_5_11 + (4) * e_7_8 + (2) * e_4_9 + (4) * e_7_10 + (4) * e_4_10 + (2) * e_4_8
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_6_8 : E 6 8 = 0 := by
    have : (2 : ℤ) * E 6 8 = 0 := by linear_combination (1) * b0 + (-1) * b1 + (-1) * b2 + (-1) * b4 + (1) * b5 + (-1) * b6 + (1) * b7 + (1) * b8 + (-1) * b9 + (-1) * b10 + (1) * b11 + (1) * a3 + (-2) * e_1_6 + (2) * e_3_11 + (2) * e_2_4 + (-2) * e_3_4 + (-2) * e_3_5 + (2) * e_2_9 + (-2) * e_2_6 + (2) * e_1_7 + (2) * e_7_8
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_6_9 : E 6 9 = 0 := by
    have : (2 : ℤ) * E 6 9 = 0 := by linear_combination (1) * b1 + (-3) * b2 + (2) * b3 + (2) * b4 + (-2) * b7 + (-1) * b8 + (-1) * b9 + (-1) * b10 + (-1) * b11 + (7) * a0 + (8) * a1 + (4) * a2 + (3) * a3 + (1) * g + (6) * e_1_10 + (2) * e_2_10 + (4) * e_2_4 + (4) * e_3_4 + (6) * e_3_8 + (6) * e_1_9 + (-2) * e_0_4 + (6) * e_3_5 + (8) * e_0_8 + (8) * e_2_9 + (2) * e_0_7 + (8) * e_2_7 + (-4) * e_1_7 + (8) * e_0_9 + (8) * e_2_11 + (6) * e_3_6 + (8) * e_1_8 + (8) * e_0_10 + (4) * e_3_10 + (8) * e_0_11 + (8) * e_1_11 + (-4) * e_7_8 + (-4) * e_4_9 + (2) * e_7_9 + (-4) * e_7_10 + (-4) * e_4_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_6_10 : E 6 10 = 0 := by
    have : (2 : ℤ) * E 6 10 = 0 := by linear_combination (1) * b1 + (-2) * b2 + (3) * b3 + (1) * b4 + (-1) * b5 + (-1) * b6 + (-1) * b7 + (-2) * b8 + (8) * a0 + (7) * a1 + (4) * a2 + (3) * a3 + (1) * g + (6) * e_1_10 + (2) * e_2_10 + (4) * e_2_4 + (2) * e_3_4 + (8) * e_3_8 + (6) * e_1_9 + (-2) * e_0_4 + (8) * e_3_5 + (10) * e_0_8 + (6) * e_2_9 + (6) * e_2_7 + (-2) * e_1_7 + (8) * e_0_9 + (6) * e_2_11 + (8) * e_3_6 + (6) * e_1_8 + (8) * e_0_10 + (6) * e_3_10 + (8) * e_0_11 + (8) * e_1_11 + (-2) * e_5_11 + (-4) * e_7_8 + (-2) * e_4_9 + (-2) * e_7_10 + (-2) * e_4_10 + (-2) * e_4_8
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_6_11 : E 6 11 = 0 := by
    have : (2 : ℤ) * E 6 11 = 0 := by linear_combination (-1) * b1 + (1) * b3 + (-2) * b4 + (2) * b7 + (2) * b11 + (-1) * a1 + (1) * a3 + (2) * e_3_11 + (2) * e_2_4 + (-4) * e_3_4 + (2) * e_3_8 + (2) * e_0_4 + (-2) * e_0_7 + (-2) * e_2_7 + (4) * e_1_7 + (-2) * e_2_11 + (-2) * e_1_8 + (2) * e_3_10 + (-2) * e_0_11 + (-2) * e_5_11 + (2) * e_7_8 + (2) * e_4_9 + (-2) * e_7_9 + (2) * e_7_10 + (2) * e_4_10 + (-2) * e_4_8
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_7_11 : E 7 11 = 0 := by
    have : (2 : ℤ) * E 7 11 = 0 := by linear_combination (1) * b3 + (2) * b7 + (1) * a3 + (-2) * e_3_4 + (2) * e_3_8 + (-2) * e_0_7 + (-2) * e_2_7 + (2) * e_1_7 + (2) * e_3_10 + (2) * e_7_8 + (-2) * e_7_9 + (2) * e_7_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_4_0 : E 4 0 = 0 := by rw [s_0_4]; exact e_0_4
  have e_4_1 : E 4 1 = 0 := by rw [s_1_4]; exact e_1_4
  have e_4_2 : E 4 2 = 0 := by rw [s_2_4]; exact e_2_4
  have e_4_3 : E 4 3 = 0 := by rw [s_3_4]; exact e_3_4
  have e_5_0 : E 5 0 = 0 := by rw [s_0_5]; exact e_0_5
  have e_5_1 : E 5 1 = 0 := by rw [s_1_5]; exact e_1_5
  have e_5_2 : E 5 2 = 0 := by rw [s_2_5]; exact e_2_5
  have e_5_3 : E 5 3 = 0 := by rw [s_3_5]; exact e_3_5
  have e_6_0 : E 6 0 = 0 := by rw [s_0_6]; exact e_0_6
  have e_6_1 : E 6 1 = 0 := by rw [s_1_6]; exact e_1_6
  have e_6_2 : E 6 2 = 0 := by rw [s_2_6]; exact e_2_6
  have e_6_3 : E 6 3 = 0 := by rw [s_3_6]; exact e_3_6
  have e_7_0 : E 7 0 = 0 := by rw [s_0_7]; exact e_0_7
  have e_7_1 : E 7 1 = 0 := by rw [s_1_7]; exact e_1_7
  have e_7_2 : E 7 2 = 0 := by rw [s_2_7]; exact e_2_7
  have e_7_3 : E 7 3 = 0 := by rw [s_3_7]; exact e_3_7
  have e_8_0 : E 8 0 = 0 := by rw [s_0_8]; exact e_0_8
  have e_8_1 : E 8 1 = 0 := by rw [s_1_8]; exact e_1_8
  have e_8_2 : E 8 2 = 0 := by rw [s_2_8]; exact e_2_8
  have e_8_3 : E 8 3 = 0 := by rw [s_3_8]; exact e_3_8
  have e_8_4 : E 8 4 = 0 := by rw [s_4_8]; exact e_4_8
  have e_8_5 : E 8 5 = 0 := by rw [s_5_8]; exact e_5_8
  have e_8_6 : E 8 6 = 0 := by rw [s_6_8]; exact e_6_8
  have e_8_7 : E 8 7 = 0 := by rw [s_7_8]; exact e_7_8
  have e_9_0 : E 9 0 = 0 := by rw [s_0_9]; exact e_0_9
  have e_9_1 : E 9 1 = 0 := by rw [s_1_9]; exact e_1_9
  have e_9_2 : E 9 2 = 0 := by rw [s_2_9]; exact e_2_9
  have e_9_3 : E 9 3 = 0 := by rw [s_3_9]; exact e_3_9
  have e_9_4 : E 9 4 = 0 := by rw [s_4_9]; exact e_4_9
  have e_9_5 : E 9 5 = 0 := by rw [s_5_9]; exact e_5_9
  have e_9_6 : E 9 6 = 0 := by rw [s_6_9]; exact e_6_9
  have e_9_7 : E 9 7 = 0 := by rw [s_7_9]; exact e_7_9
  have e_10_0 : E 10 0 = 0 := by rw [s_0_10]; exact e_0_10
  have e_10_1 : E 10 1 = 0 := by rw [s_1_10]; exact e_1_10
  have e_10_2 : E 10 2 = 0 := by rw [s_2_10]; exact e_2_10
  have e_10_3 : E 10 3 = 0 := by rw [s_3_10]; exact e_3_10
  have e_10_4 : E 10 4 = 0 := by rw [s_4_10]; exact e_4_10
  have e_10_5 : E 10 5 = 0 := by rw [s_5_10]; exact e_5_10
  have e_10_6 : E 10 6 = 0 := by rw [s_6_10]; exact e_6_10
  have e_10_7 : E 10 7 = 0 := by rw [s_7_10]; exact e_7_10
  have e_11_0 : E 11 0 = 0 := by rw [s_0_11]; exact e_0_11
  have e_11_1 : E 11 1 = 0 := by rw [s_1_11]; exact e_1_11
  have e_11_2 : E 11 2 = 0 := by rw [s_2_11]; exact e_2_11
  have e_11_3 : E 11 3 = 0 := by rw [s_3_11]; exact e_3_11
  have e_11_4 : E 11 4 = 0 := by rw [s_4_11]; exact e_4_11
  have e_11_5 : E 11 5 = 0 := by rw [s_5_11]; exact e_5_11
  have e_11_6 : E 11 6 = 0 := by rw [s_6_11]; exact e_6_11
  have e_11_7 : E 11 7 = 0 := by rw [s_7_11]; exact e_7_11
  fin_cases x <;> fin_cases y <;> assumption

private theorem ts_zero5 (E : Ty → Ty → ℤ) (hE : GLegal tp (sgnZ sig1) 5 E)
    (hr : ∀ r, E (rows0 5 r).1 (rows0 5 r).2 = 0) (x y : Ty) : E x y = 0 := by
  have b0 := hE.bal 0
  have b1 := hE.bal 1
  have b2 := hE.bal 2
  have b3 := hE.bal 3
  have b4 := hE.bal 4
  have b5 := hE.bal 5
  have b6 := hE.bal 6
  have b7 := hE.bal 7
  have b8 := hE.bal 8
  have b9 := hE.bal 9
  have b10 := hE.bal 10
  have b11 := hE.bal 11
  have a0 := hE.arow 0 (by decide)
  have a1 := hE.arow 1 (by decide)
  have a2 := hE.arow 2 (by decide)
  have a3 := hE.arow 3 (by decide)
  have g := hE.glob
  simp only [ts_sum12] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 a0 a1 a2 a3 g
  simp (config := {decide := true}) only [sgnZ, ite_true, ite_false] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 a0 a1 a2 a3 g
  have e_2_11 : E 2 11 = 0 := hr 0
  have e_1_7 : E 1 7 = 0 := hr 1
  have e_3_4 : E 3 4 = 0 := hr 2
  have e_1_8 : E 1 8 = 0 := hr 3
  have e_3_8 : E 3 8 = 0 := hr 4
  have e_3_7 : E 3 7 = 0 := hr 5
  have e_1_6 : E 1 6 = 0 := hr 6
  have e_0_6 : E 0 6 = 0 := hr 7
  have e_2_6 : E 2 6 = 0 := hr 8
  have e_2_8 : E 2 8 = 0 := hr 9
  have e_2_4 : E 2 4 = 0 := hr 10
  have e_0_11 : E 0 11 = 0 := hr 11
  have e_2_5 : E 2 5 = 0 := hr 12
  have e_1_10 : E 1 10 = 0 := hr 13
  have e_1_4 : E 1 4 = 0 := hr 14
  have e_0_5 : E 0 5 = 0 := hr 15
  have e_3_9 : E 3 9 = 0 := hr 16
  have e_3_6 : E 3 6 = 0 := hr 17
  have e_0_10 : E 0 10 = 0 := hr 18
  have e_3_5 : E 3 5 = 0 := hr 19
  have e_2_10 : E 2 10 = 0 := hr 20
  have e_0_9 : E 0 9 = 0 := hr 21
  have e_0_8 : E 0 8 = 0 := hr 22
  have e_1_5 : E 1 5 = 0 := hr 23
  have e_5_10 : E 5 10 = 0 := hr 24
  have e_5_8 : E 5 8 = 0 := hr 25
  have e_7_8 : E 7 8 = 0 := hr 26
  have e_6_9 : E 6 9 = 0 := hr 27
  have e_4_11 : E 4 11 = 0 := hr 28
  have e_7_10 : E 7 10 = 0 := hr 29
  have e_6_10 : E 6 10 = 0 := hr 30
  have e_0_0 : E 0 0 = 0 := hE.supp 0 0 (by decide)
  have e_0_1 : E 0 1 = 0 := hE.supp 0 1 (by decide)
  have e_0_2 : E 0 2 = 0 := hE.supp 0 2 (by decide)
  have e_0_3 : E 0 3 = 0 := hE.supp 0 3 (by decide)
  have s_0_4 : E 4 0 = E 0 4 := hE.sym 4 0
  have s_0_5 : E 5 0 = E 0 5 := hE.sym 5 0
  have s_0_6 : E 6 0 = E 0 6 := hE.sym 6 0
  have s_0_7 : E 7 0 = E 0 7 := hE.sym 7 0
  have s_0_8 : E 8 0 = E 0 8 := hE.sym 8 0
  have s_0_9 : E 9 0 = E 0 9 := hE.sym 9 0
  have s_0_10 : E 10 0 = E 0 10 := hE.sym 10 0
  have s_0_11 : E 11 0 = E 0 11 := hE.sym 11 0
  have e_1_0 : E 1 0 = 0 := hE.supp 1 0 (by decide)
  have e_1_1 : E 1 1 = 0 := hE.supp 1 1 (by decide)
  have e_1_2 : E 1 2 = 0 := hE.supp 1 2 (by decide)
  have e_1_3 : E 1 3 = 0 := hE.supp 1 3 (by decide)
  have s_1_4 : E 4 1 = E 1 4 := hE.sym 4 1
  have s_1_5 : E 5 1 = E 1 5 := hE.sym 5 1
  have s_1_6 : E 6 1 = E 1 6 := hE.sym 6 1
  have s_1_7 : E 7 1 = E 1 7 := hE.sym 7 1
  have s_1_8 : E 8 1 = E 1 8 := hE.sym 8 1
  have s_1_9 : E 9 1 = E 1 9 := hE.sym 9 1
  have s_1_10 : E 10 1 = E 1 10 := hE.sym 10 1
  have s_1_11 : E 11 1 = E 1 11 := hE.sym 11 1
  have e_2_0 : E 2 0 = 0 := hE.supp 2 0 (by decide)
  have e_2_1 : E 2 1 = 0 := hE.supp 2 1 (by decide)
  have e_2_2 : E 2 2 = 0 := hE.supp 2 2 (by decide)
  have e_2_3 : E 2 3 = 0 := hE.supp 2 3 (by decide)
  have s_2_4 : E 4 2 = E 2 4 := hE.sym 4 2
  have s_2_5 : E 5 2 = E 2 5 := hE.sym 5 2
  have s_2_6 : E 6 2 = E 2 6 := hE.sym 6 2
  have s_2_7 : E 7 2 = E 2 7 := hE.sym 7 2
  have s_2_8 : E 8 2 = E 2 8 := hE.sym 8 2
  have s_2_9 : E 9 2 = E 2 9 := hE.sym 9 2
  have s_2_10 : E 10 2 = E 2 10 := hE.sym 10 2
  have s_2_11 : E 11 2 = E 2 11 := hE.sym 11 2
  have e_3_0 : E 3 0 = 0 := hE.supp 3 0 (by decide)
  have e_3_1 : E 3 1 = 0 := hE.supp 3 1 (by decide)
  have e_3_2 : E 3 2 = 0 := hE.supp 3 2 (by decide)
  have e_3_3 : E 3 3 = 0 := hE.supp 3 3 (by decide)
  have s_3_4 : E 4 3 = E 3 4 := hE.sym 4 3
  have s_3_5 : E 5 3 = E 3 5 := hE.sym 5 3
  have s_3_6 : E 6 3 = E 3 6 := hE.sym 6 3
  have s_3_7 : E 7 3 = E 3 7 := hE.sym 7 3
  have s_3_8 : E 8 3 = E 3 8 := hE.sym 8 3
  have s_3_9 : E 9 3 = E 3 9 := hE.sym 9 3
  have s_3_10 : E 10 3 = E 3 10 := hE.sym 10 3
  have s_3_11 : E 11 3 = E 3 11 := hE.sym 11 3
  have e_4_4 : E 4 4 = 0 := hE.supp 4 4 (by decide)
  have e_4_5 : E 4 5 = 0 := hE.supp 4 5 (by decide)
  have e_4_6 : E 4 6 = 0 := hE.supp 4 6 (by decide)
  have e_4_7 : E 4 7 = 0 := hE.supp 4 7 (by decide)
  have s_4_8 : E 8 4 = E 4 8 := hE.sym 8 4
  have s_4_9 : E 9 4 = E 4 9 := hE.sym 9 4
  have s_4_10 : E 10 4 = E 4 10 := hE.sym 10 4
  have s_4_11 : E 11 4 = E 4 11 := hE.sym 11 4
  have e_5_4 : E 5 4 = 0 := hE.supp 5 4 (by decide)
  have e_5_5 : E 5 5 = 0 := hE.supp 5 5 (by decide)
  have e_5_6 : E 5 6 = 0 := hE.supp 5 6 (by decide)
  have e_5_7 : E 5 7 = 0 := hE.supp 5 7 (by decide)
  have s_5_8 : E 8 5 = E 5 8 := hE.sym 8 5
  have s_5_9 : E 9 5 = E 5 9 := hE.sym 9 5
  have s_5_10 : E 10 5 = E 5 10 := hE.sym 10 5
  have s_5_11 : E 11 5 = E 5 11 := hE.sym 11 5
  have e_6_4 : E 6 4 = 0 := hE.supp 6 4 (by decide)
  have e_6_5 : E 6 5 = 0 := hE.supp 6 5 (by decide)
  have e_6_6 : E 6 6 = 0 := hE.supp 6 6 (by decide)
  have e_6_7 : E 6 7 = 0 := hE.supp 6 7 (by decide)
  have s_6_8 : E 8 6 = E 6 8 := hE.sym 8 6
  have s_6_9 : E 9 6 = E 6 9 := hE.sym 9 6
  have s_6_10 : E 10 6 = E 6 10 := hE.sym 10 6
  have s_6_11 : E 11 6 = E 6 11 := hE.sym 11 6
  have e_7_4 : E 7 4 = 0 := hE.supp 7 4 (by decide)
  have e_7_5 : E 7 5 = 0 := hE.supp 7 5 (by decide)
  have e_7_6 : E 7 6 = 0 := hE.supp 7 6 (by decide)
  have e_7_7 : E 7 7 = 0 := hE.supp 7 7 (by decide)
  have s_7_8 : E 8 7 = E 7 8 := hE.sym 8 7
  have s_7_9 : E 9 7 = E 7 9 := hE.sym 9 7
  have s_7_10 : E 10 7 = E 7 10 := hE.sym 10 7
  have s_7_11 : E 11 7 = E 7 11 := hE.sym 11 7
  have e_8_8 : E 8 8 = 0 := hE.supp 8 8 (by decide)
  have e_8_9 : E 8 9 = 0 := hE.supp 8 9 (by decide)
  have e_8_10 : E 8 10 = 0 := hE.supp 8 10 (by decide)
  have e_8_11 : E 8 11 = 0 := hE.supp 8 11 (by decide)
  have e_9_8 : E 9 8 = 0 := hE.supp 9 8 (by decide)
  have e_9_9 : E 9 9 = 0 := hE.supp 9 9 (by decide)
  have e_9_10 : E 9 10 = 0 := hE.supp 9 10 (by decide)
  have e_9_11 : E 9 11 = 0 := hE.supp 9 11 (by decide)
  have e_10_8 : E 10 8 = 0 := hE.supp 10 8 (by decide)
  have e_10_9 : E 10 9 = 0 := hE.supp 10 9 (by decide)
  have e_10_10 : E 10 10 = 0 := hE.supp 10 10 (by decide)
  have e_10_11 : E 10 11 = 0 := hE.supp 10 11 (by decide)
  have e_11_8 : E 11 8 = 0 := hE.supp 11 8 (by decide)
  have e_11_9 : E 11 9 = 0 := hE.supp 11 9 (by decide)
  have e_11_10 : E 11 10 = 0 := hE.supp 11 10 (by decide)
  have e_11_11 : E 11 11 = 0 := hE.supp 11 11 (by decide)
  simp only [s_0_4, s_0_5, s_0_6, s_0_7, s_0_8, s_0_9, s_0_10, s_0_11, s_1_4, s_1_5, s_1_6, s_1_7, s_1_8, s_1_9, s_1_10, s_1_11, s_2_4, s_2_5, s_2_6, s_2_7, s_2_8, s_2_9, s_2_10, s_2_11, s_3_4, s_3_5, s_3_6, s_3_7, s_3_8, s_3_9, s_3_10, s_3_11, s_4_8, s_4_9, s_4_10, s_4_11, s_5_8, s_5_9, s_5_10, s_5_11, s_6_8, s_6_9, s_6_10, s_6_11, s_7_8, s_7_9, s_7_10, s_7_11, e_0_0, e_0_1, e_0_2, e_0_3, e_1_0, e_1_1, e_1_2, e_1_3, e_2_0, e_2_1, e_2_2, e_2_3, e_3_0, e_3_1, e_3_2, e_3_3, e_4_4, e_4_5, e_4_6, e_4_7, e_5_4, e_5_5, e_5_6, e_5_7, e_6_4, e_6_5, e_6_6, e_6_7, e_7_4, e_7_5, e_7_6, e_7_7, e_8_8, e_8_9, e_8_10, e_8_11, e_9_8, e_9_9, e_9_10, e_9_11, e_10_8, e_10_9, e_10_10, e_10_11, e_11_8, e_11_9, e_11_10, e_11_11] at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 a0 a1 a2 a3 g
  have e_0_4 : E 0 4 = 0 := by
    have : (2 : ℤ) * E 0 4 = 0 := by linear_combination (1) * b0 + (1) * a0 + (-2) * e_0_6 + (2) * e_0_11 + (2) * e_0_8
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_0_7 : E 0 7 = 0 := by
    have : (2 : ℤ) * E 0 7 = 0 := by linear_combination (-1) * b0 + (1) * a0 + (-2) * e_0_5 + (2) * e_0_10 + (2) * e_0_9
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_1_9 : E 1 9 = 0 := by
    have : (2 : ℤ) * E 1 9 = 0 := by linear_combination (1) * b1 + (-1) * a1 + (2) * e_1_6 + (-2) * e_1_10 + (2) * e_1_5
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_1_11 : E 1 11 = 0 := by
    have : (2 : ℤ) * E 1 11 = 0 := by linear_combination (-1) * b1 + (-1) * a1 + (2) * e_1_7 + (-2) * e_1_8 + (2) * e_1_4
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_2_7 : E 2 7 = 0 := by
    have : (2 : ℤ) * E 2 7 = 0 := by linear_combination (1) * b2 + (1) * a2 + (2) * e_2_8 + (-2) * e_2_4 + (2) * e_2_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_2_9 : E 2 9 = 0 := by
    have : (2 : ℤ) * E 2 9 = 0 := by linear_combination (1) * b2 + (-1) * a2 + (-2) * e_2_11 + (2) * e_2_6 + (2) * e_2_5
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_3_10 : E 3 10 = 0 := by
    have : (2 : ℤ) * E 3 10 = 0 := by linear_combination (-1) * b3 + (-1) * a3 + (2) * e_3_4 + (-2) * e_3_8 + (2) * e_3_7
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_3_11 : E 3 11 = 0 := by
    have : (2 : ℤ) * E 3 11 = 0 := by linear_combination (1) * b3 + (-1) * a3 + (-2) * e_3_9 + (2) * e_3_6 + (2) * e_3_5
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_4_8 : E 4 8 = 0 := by
    have : (2 : ℤ) * E 4 8 = 0 := by linear_combination (1) * b0 + (-1) * b1 + (1) * b3 + (-1) * b4 + (1) * b5 + (-1) * b6 + (1) * b7 + (-1) * b8 + (-1) * b9 + (-1) * b10 + (1) * b11 + (-1) * a2 + (-2) * e_2_11 + (2) * e_1_7 + (-2) * e_3_4 + (-2) * e_1_8 + (2) * e_3_8 + (-2) * e_1_6 + (-2) * e_2_8 + (2) * e_2_4 + (2) * e_2_5 + (-2) * e_3_9 + (2) * e_3_6 + (2) * e_0_8 + (2) * e_5_8
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_4_9 : E 4 9 = 0 := by
    have : (2 : ℤ) * E 4 9 = 0 := by linear_combination (-1) * b1 + (1) * b4 + (1) * b5 + (-1) * b6 + (1) * b7 + (-1) * b8 + (-1) * b9 + (1) * b10 + (1) * b11 + (-1) * a0 + (-1) * a2 + (-1) * a3 + (-2) * e_2_11 + (2) * e_1_7 + (2) * e_3_4 + (-2) * e_1_8 + (2) * e_3_7 + (-2) * e_1_6 + (2) * e_0_6 + (-2) * e_2_8 + (-2) * e_0_11 + (2) * e_2_5 + (2) * e_1_10 + (2) * e_1_4 + (-2) * e_3_9 + (2) * e_3_6 + (-2) * e_0_10 + (-2) * e_2_10 + (-2) * e_5_10 + (2) * e_5_8 + (2) * e_4_11 + (2) * e_7_10 + (-2) * e_6_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_4_10 : E 4 10 = 0 := by
    have : (2 : ℤ) * E 4 10 = 0 := by linear_combination (1) * b3 + (-2) * b10 + (1) * a3 + (-2) * e_3_4 + (2) * e_3_8 + (-2) * e_3_7 + (-2) * e_1_10 + (2) * e_0_10 + (2) * e_2_10 + (2) * e_5_10 + (-2) * e_7_10 + (2) * e_6_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_5_9 : E 5 9 = 0 := by
    have : (2 : ℤ) * E 5 9 = 0 := by linear_combination (-2) * b0 + (2) * b1 + (5) * b2 + (-2) * b3 + (1) * b4 + (-1) * b5 + (1) * b6 + (-3) * b7 + (2) * b9 + (2) * b10 + (-2) * b11 + (10) * a0 + (7) * a2 + (1) * g + (4) * e_2_11 + (4) * e_1_7 + (12) * e_3_4 + (2) * e_1_8 + (-2) * e_3_8 + (8) * e_3_7 + (12) * e_1_6 + (8) * e_2_6 + (12) * e_2_8 + (-4) * e_2_4 + (10) * e_0_11 + (6) * e_2_5 + (8) * e_1_4 + (-2) * e_0_5 + (4) * e_3_9 + (6) * e_3_6 + (10) * e_0_10 + (8) * e_3_5 + (10) * e_2_10 + (10) * e_0_9 + (8) * e_0_8 + (10) * e_1_5 + (-2) * e_5_10 + (-2) * e_5_8 + (-4) * e_7_8 + (-2) * e_4_11 + (-2) * e_7_10 + (-2) * e_6_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_5_11 : E 5 11 = 0 := by
    have : (2 : ℤ) * E 5 11 = 0 := by linear_combination (-2) * b0 + (2) * b1 + (5) * b2 + (-2) * b3 + (1) * b4 + (-3) * b5 + (1) * b6 + (-3) * b7 + (2) * b9 + (2) * b10 + (-2) * b11 + (10) * a0 + (7) * a2 + (1) * g + (4) * e_2_11 + (4) * e_1_7 + (12) * e_3_4 + (2) * e_1_8 + (-2) * e_3_8 + (8) * e_3_7 + (12) * e_1_6 + (8) * e_2_6 + (12) * e_2_8 + (-4) * e_2_4 + (10) * e_0_11 + (4) * e_2_5 + (8) * e_1_4 + (4) * e_3_9 + (6) * e_3_6 + (10) * e_0_10 + (10) * e_3_5 + (10) * e_2_10 + (10) * e_0_9 + (8) * e_0_8 + (8) * e_1_5 + (-4) * e_5_8 + (-4) * e_7_8 + (-2) * e_4_11 + (-2) * e_7_10 + (-2) * e_6_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_6_8 : E 6 8 = 0 := by
    have : (2 : ℤ) * E 6 8 = 0 := by linear_combination (1) * b0 + (-1) * b1 + (1) * b3 + (-1) * b4 + (1) * b5 + (-1) * b6 + (1) * b7 + (1) * b8 + (-1) * b9 + (-1) * b10 + (1) * b11 + (-1) * a2 + (-2) * e_2_11 + (2) * e_1_7 + (-2) * e_3_4 + (-2) * e_1_6 + (2) * e_2_4 + (2) * e_2_5 + (-2) * e_3_9 + (2) * e_3_6 + (2) * e_7_8
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_6_11 : E 6 11 = 0 := by
    have : (2 : ℤ) * E 6 11 = 0 := by linear_combination (1) * b0 + (-1) * b1 + (1) * b3 + (-1) * b4 + (1) * b5 + (1) * b6 + (1) * b7 + (1) * b8 + (-1) * b9 + (-1) * b10 + (1) * b11 + (-1) * a2 + (-2) * e_2_11 + (2) * e_1_7 + (-2) * e_3_4 + (-2) * e_0_6 + (2) * e_2_6 + (2) * e_2_4 + (2) * e_2_5 + (-2) * e_3_9 + (2) * e_7_8 + (-2) * e_6_9 + (2) * e_6_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_7_9 : E 7 9 = 0 := by
    have : (2 : ℤ) * E 7 9 = 0 := by linear_combination (2) * b0 + (-2) * b1 + (-6) * b2 + (2) * b3 + (2) * b5 + (-2) * b6 + (4) * b7 + (-1) * b8 + (-1) * b9 + (-1) * b10 + (3) * b11 + (-11) * a0 + (-1) * a1 + (-7) * a2 + (-1) * a3 + (-1) * g + (-4) * e_2_11 + (-2) * e_1_7 + (-10) * e_3_4 + (-4) * e_1_8 + (2) * e_3_8 + (-6) * e_3_7 + (-12) * e_1_6 + (2) * e_0_6 + (-10) * e_2_6 + (-14) * e_2_8 + (4) * e_2_4 + (-12) * e_0_11 + (-6) * e_2_5 + (-6) * e_1_4 + (2) * e_0_5 + (-4) * e_3_9 + (-4) * e_3_6 + (-12) * e_0_10 + (-8) * e_3_5 + (-12) * e_2_10 + (-12) * e_0_9 + (-8) * e_0_8 + (-8) * e_1_5 + (4) * e_5_8 + (4) * e_7_8 + (2) * e_6_9 + (4) * e_4_11 + (4) * e_7_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_7_11 : E 7 11 = 0 := by
    have : (2 : ℤ) * E 7 11 = 0 := by linear_combination (-1) * b0 + (2) * b1 + (5) * b2 + (-2) * b3 + (-2) * b5 + (2) * b6 + (-2) * b7 + (1) * b8 + (1) * b9 + (1) * b10 + (-3) * b11 + (10) * a0 + (1) * a1 + (6) * a2 + (1) * a3 + (1) * g + (4) * e_2_11 + (4) * e_1_7 + (10) * e_3_4 + (4) * e_1_8 + (-2) * e_3_8 + (8) * e_3_7 + (12) * e_1_6 + (-2) * e_0_6 + (10) * e_2_6 + (12) * e_2_8 + (-2) * e_2_4 + (12) * e_0_11 + (6) * e_2_5 + (6) * e_1_4 + (4) * e_3_9 + (4) * e_3_6 + (10) * e_0_10 + (8) * e_3_5 + (10) * e_2_10 + (10) * e_0_9 + (8) * e_0_8 + (8) * e_1_5 + (-4) * e_5_8 + (-2) * e_7_8 + (-2) * e_6_9 + (-4) * e_4_11 + (-2) * e_7_10
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have e_4_0 : E 4 0 = 0 := by rw [s_0_4]; exact e_0_4
  have e_4_1 : E 4 1 = 0 := by rw [s_1_4]; exact e_1_4
  have e_4_2 : E 4 2 = 0 := by rw [s_2_4]; exact e_2_4
  have e_4_3 : E 4 3 = 0 := by rw [s_3_4]; exact e_3_4
  have e_5_0 : E 5 0 = 0 := by rw [s_0_5]; exact e_0_5
  have e_5_1 : E 5 1 = 0 := by rw [s_1_5]; exact e_1_5
  have e_5_2 : E 5 2 = 0 := by rw [s_2_5]; exact e_2_5
  have e_5_3 : E 5 3 = 0 := by rw [s_3_5]; exact e_3_5
  have e_6_0 : E 6 0 = 0 := by rw [s_0_6]; exact e_0_6
  have e_6_1 : E 6 1 = 0 := by rw [s_1_6]; exact e_1_6
  have e_6_2 : E 6 2 = 0 := by rw [s_2_6]; exact e_2_6
  have e_6_3 : E 6 3 = 0 := by rw [s_3_6]; exact e_3_6
  have e_7_0 : E 7 0 = 0 := by rw [s_0_7]; exact e_0_7
  have e_7_1 : E 7 1 = 0 := by rw [s_1_7]; exact e_1_7
  have e_7_2 : E 7 2 = 0 := by rw [s_2_7]; exact e_2_7
  have e_7_3 : E 7 3 = 0 := by rw [s_3_7]; exact e_3_7
  have e_8_0 : E 8 0 = 0 := by rw [s_0_8]; exact e_0_8
  have e_8_1 : E 8 1 = 0 := by rw [s_1_8]; exact e_1_8
  have e_8_2 : E 8 2 = 0 := by rw [s_2_8]; exact e_2_8
  have e_8_3 : E 8 3 = 0 := by rw [s_3_8]; exact e_3_8
  have e_8_4 : E 8 4 = 0 := by rw [s_4_8]; exact e_4_8
  have e_8_5 : E 8 5 = 0 := by rw [s_5_8]; exact e_5_8
  have e_8_6 : E 8 6 = 0 := by rw [s_6_8]; exact e_6_8
  have e_8_7 : E 8 7 = 0 := by rw [s_7_8]; exact e_7_8
  have e_9_0 : E 9 0 = 0 := by rw [s_0_9]; exact e_0_9
  have e_9_1 : E 9 1 = 0 := by rw [s_1_9]; exact e_1_9
  have e_9_2 : E 9 2 = 0 := by rw [s_2_9]; exact e_2_9
  have e_9_3 : E 9 3 = 0 := by rw [s_3_9]; exact e_3_9
  have e_9_4 : E 9 4 = 0 := by rw [s_4_9]; exact e_4_9
  have e_9_5 : E 9 5 = 0 := by rw [s_5_9]; exact e_5_9
  have e_9_6 : E 9 6 = 0 := by rw [s_6_9]; exact e_6_9
  have e_9_7 : E 9 7 = 0 := by rw [s_7_9]; exact e_7_9
  have e_10_0 : E 10 0 = 0 := by rw [s_0_10]; exact e_0_10
  have e_10_1 : E 10 1 = 0 := by rw [s_1_10]; exact e_1_10
  have e_10_2 : E 10 2 = 0 := by rw [s_2_10]; exact e_2_10
  have e_10_3 : E 10 3 = 0 := by rw [s_3_10]; exact e_3_10
  have e_10_4 : E 10 4 = 0 := by rw [s_4_10]; exact e_4_10
  have e_10_5 : E 10 5 = 0 := by rw [s_5_10]; exact e_5_10
  have e_10_6 : E 10 6 = 0 := by rw [s_6_10]; exact e_6_10
  have e_10_7 : E 10 7 = 0 := by rw [s_7_10]; exact e_7_10
  have e_11_0 : E 11 0 = 0 := by rw [s_0_11]; exact e_0_11
  have e_11_1 : E 11 1 = 0 := by rw [s_1_11]; exact e_1_11
  have e_11_2 : E 11 2 = 0 := by rw [s_2_11]; exact e_2_11
  have e_11_3 : E 11 3 = 0 := by rw [s_3_11]; exact e_3_11
  have e_11_4 : E 11 4 = 0 := by rw [s_4_11]; exact e_4_11
  have e_11_5 : E 11 5 = 0 := by rw [s_5_11]; exact e_5_11
  have e_11_6 : E 11 6 = 0 := by rw [s_6_11]; exact e_6_11
  have e_11_7 : E 11 7 = 0 := by rw [s_7_11]; exact e_7_11
  fin_cases x <;> fin_cases y <;> assumption

/-! ### Finite checks on the data -/

/-- The square assigned to a type of part 1, as an edge vector. -/
private def ts_sq (b : Ty) : Ty → Ty → ℤ := cntZ 4 (lapAt 0 b 0)

/-- The total from part 0 to the type `b`. -/
private def ts_S (D : Ty → Ty → ℤ) (b : Ty) : ℤ := ∑ a, if tp a = 0 then D a b else 0

/-- The squares weighted by the totals from part 0. -/
private def ts_Q (D : Ty → Ty → ℤ) (x y : Ty) : ℤ :=
  ∑ b, if tp b = 1 then ts_S D b * ts_sq b x y else 0

private theorem ts_sq_supp : ∀ b : Ty, tp b = 1 → ∀ x y : Ty, tp x = tp y → ts_sq b x y = 0 := by
  unfold ts_sq; decide +kernel

private theorem ts_sq_bal : ∀ b : Ty, tp b = 1 → ∀ x : Ty,
    ∑ y, sgnZ sig1 x y * ts_sq b x y = 0 := by
  unfold ts_sq; decide +kernel

private theorem ts_sq_p0 : ∀ b : Ty, tp b = 1 → ∀ x y : Ty, tp x = 0 → ts_sq b x y = 0 := by
  unfold ts_sq; decide +kernel

private theorem ts_sq_g12 : ∀ b : Ty, tp b = 1 →
    ∑ x, ∑ y, (if tp x = 1 ∧ tp y = 2 then ts_sq b x y else 0) = 4 := by
  unfold ts_sq; decide +kernel

private theorem ts_sq_lt : ∀ b : Ty, tp b = 1 →
    ∑ x, ∑ y, (if x < y then ts_sq b x y else 0) = 4 := by
  unfold ts_sq; decide +kernel

private theorem ts_sq_symm (b x y : Ty) : ts_sq b x y = ts_sq b y x := cntZ_symm _ _ _ _

private theorem ts_sq_nonneg (b x y : Ty) : 0 ≤ ts_sq b x y := by
  unfold ts_sq cntZ; positivity

private theorem ts_lt_of_tp : ∀ a b : Ty, tp a = 0 → tp b = 1 → a < b := by decide

section k0facts

variable {k0 : ℕ} (hk0 : k0 = 4 ∨ k0 = 5)
include hk0

private theorem ts_len : ∀ i : Fin 31,
    ((if k0 = 4 then tabAL4 else tabAL5).getD (bas0 k0 i).val []).length = 2 * k0 + 1 := by
  rcases hk0 with rfl | rfl <;> decide +kernel

private theorem ts_per (i : Fin 31) : Per (2 * k0 + 1) (tabA0 k0 (bas0 k0 i)) := by
  have := bc_seqOf_per ((if k0 = 4 then tabAL4 else tabAL5).getD (bas0 k0 i).val [])
  rw [ts_len hk0 i] at this
  exact this

private theorem ts_turnB : ∀ i : Fin 31, turnB sig1 (tabA0 k0 (bas0 k0 i)) (2 * k0 + 1) = true := by
  rcases hk0 with rfl | rfl <;> decide +kernel

private theorem ts_turning (i : Fin 31) : Turning tp sig1 (tabA0 k0 (bas0 k0 i)) :=
  bc_turn (ts_turnB hk0 i) (ts_per hk0 i) (by omega)

private theorem ts_zero_pos : ∀ i : Fin 31, ∀ m < 2 * k0 + 1,
    (tp (tabA0 k0 (bas0 k0 i) m) = 0 ↔ m = 0) := by
  rcases hk0 with rfl | rfl <;> decide +kernel

private theorem ts_h0 (i : Fin 31) (n : ℕ) :
    tp (tabA0 k0 (bas0 k0 i) n) = 0 ↔ n % (2 * k0 + 1) = 0 := by
  rw [← (ts_per hk0 i).mod n]
  exact ts_zero_pos hk0 i _ (Nat.mod_lt _ (by omega))

private theorem ts_ends : ∀ i : Fin 31,
    tp (tabA0 k0 (bas0 k0 i) 1) = 1 ∧ tp (tabA0 k0 (bas0 k0 i) (2 * k0)) = 2 := by
  rcases hk0 with rfl | rfl <;> decide +kernel

private theorem ts_start : ∀ i : Fin 31, tp (tabA0 k0 (bas0 k0 i) 0) = 0 := by
  rcases hk0 with rfl | rfl <;> decide +kernel

private theorem ts_c_legal (i : Fin 31) :
    GLegal tp (sgnZ sig1) k0 (cntZ (2 * k0 + 1) (tabA0 k0 (bas0 k0 i))) :=
  word_glegal tp sig1 k0 (by omega) _ (ts_per hk0 i) (ts_turning hk0 i) (ts_h0 hk0 i)
    (Or.inl (ts_ends hk0 i))

/-- Each base walk has one side between parts 0 and 1, at its type at position 1. -/
private theorem ts_oneside : ∀ i : Fin 31, ∀ b : Ty, tp b = 1 →
    ∑ a, (if tp a = 0 then cntZ (2 * k0 + 1) (tabA0 k0 (bas0 k0 i)) a b else 0) =
      if b = tabA0 k0 (bas0 k0 i) 1 then 1 else 0 := by
  rcases hk0 with rfl | rfl <;> decide +kernel

/-- The basis walks on the rows times `binv0` is the identity. -/
private theorem ts_mat : ∀ r r' : Fin 31,
    ∑ i, cntZ (2 * k0 + 1) (tabA0 k0 (bas0 k0 i)) (rows0 k0 r).1 (rows0 k0 r).2 * binv0 k0 i r' =
      if r = r' then 1 else 0 := by
  rcases hk0 with rfl | rfl <;> decide +kernel

private theorem ts_col : ∀ r : Fin 31, ∑ i, |binv0 k0 i r| ≤ 77 := by
  rcases hk0 with rfl | rfl <;> decide +kernel

private theorem ts_rows_lt : ∀ r : Fin 31, (rows0 k0 r).1 < (rows0 k0 r).2 := by
  rcases hk0 with rfl | rfl <;> decide +kernel

private theorem ts_rows_inj : ∀ r r' : Fin 31, rows0 k0 r = rows0 k0 r' → r = r' := by
  rcases hk0 with rfl | rfl <;> decide +kernel

end k0facts

/-! ### Solving for `k₀` -/

private theorem ts_zero {k0 : ℕ} (hk0 : k0 = 4 ∨ k0 = 5) (E : Ty → Ty → ℤ)
    (hE : GLegal tp (sgnZ sig1) k0 E) (hr : ∀ r, E (rows0 k0 r).1 (rows0 k0 r).2 = 0)
    (x y : Ty) : E x y = 0 := by
  rcases hk0 with rfl | rfl
  · exact ts_zero4 E hE hr x y
  · exact ts_zero5 E hE hr x y

private theorem ts_solve {k0 : ℕ} (hk0 : k0 = 4 ∨ k0 = 5) (E : Ty → Ty → ℤ)
    (hE : GLegal tp (sgnZ sig1) k0 E) (x y : Ty) :
    E x y = ∑ i, (∑ r, binv0 k0 i r * E (rows0 k0 r).1 (rows0 k0 r).2) *
      cntZ (2 * k0 + 1) (tabA0 k0 (bas0 k0 i)) x y := by
  set c : Fin 31 → Ty → Ty → ℤ := fun i => cntZ (2 * k0 + 1) (tabA0 k0 (bas0 k0 i)) with hc
  set a : Fin 31 → ℤ := fun i => ∑ r, binv0 k0 i r * E (rows0 k0 r).1 (rows0 k0 r).2 with ha
  have hF : GLegal tp (sgnZ sig1) k0 (fun x y => E x y - ∑ i ∈ univ, a i * c i x y) :=
    hE.sub (GLegal.sum univ (fun i x y => a i * c i x y)
      (fun i _ => (ts_c_legal hk0 i).smul (a i)))
  have hFr : ∀ r, E (rows0 k0 r).1 (rows0 k0 r).2 -
      ∑ i ∈ univ, a i * c i (rows0 k0 r).1 (rows0 k0 r).2 = 0 := by
    intro r
    rw [sub_eq_zero]
    calc E (rows0 k0 r).1 (rows0 k0 r).2
        = ∑ r', (if r = r' then 1 else 0) * E (rows0 k0 r').1 (rows0 k0 r').2 := by
          simp [ite_mul]
      _ = ∑ r', (∑ i, c i (rows0 k0 r).1 (rows0 k0 r).2 * binv0 k0 i r') *
            E (rows0 k0 r').1 (rows0 k0 r').2 := by
          refine Finset.sum_congr rfl (fun r' _ => ?_)
          rw [ts_mat hk0 r r']
      _ = ∑ i ∈ univ, a i * c i (rows0 k0 r).1 (rows0 k0 r).2 := by
          simp only [ha, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun r' _ => by ring))
  have := ts_zero hk0 _ hF hFr x y
  linarith

/-! ### The squares weighted by the totals from part 0 -/

private theorem ts_Q_symm (D : Ty → Ty → ℤ) (x y : Ty) : ts_Q D x y = ts_Q D y x := by
  unfold ts_Q
  exact Finset.sum_congr rfl (fun b _ => by rw [ts_sq_symm])

private theorem ts_Q_supp (D : Ty → Ty → ℤ) (x y : Ty) (h : tp x = tp y) : ts_Q D x y = 0 := by
  unfold ts_Q
  refine Finset.sum_eq_zero (fun b _ => ?_)
  split_ifs with hb
  · rw [ts_sq_supp b hb x y h, mul_zero]
  · rfl

private theorem ts_Q_p0 (D : Ty → Ty → ℤ) (x y : Ty) (h : tp x = 0) : ts_Q D x y = 0 := by
  unfold ts_Q
  refine Finset.sum_eq_zero (fun b _ => ?_)
  split_ifs with hb
  · rw [ts_sq_p0 b hb x y h, mul_zero]
  · rfl

private theorem ts_Q_bal (D : Ty → Ty → ℤ) (x : Ty) : ∑ y, sgnZ sig1 x y * ts_Q D x y = 0 := by
  unfold ts_Q
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun b _ => ?_)
  split_ifs with hb
  · calc ∑ y, sgnZ sig1 x y * (ts_S D b * ts_sq b x y)
        = ts_S D b * ∑ y, sgnZ sig1 x y * ts_sq b x y := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun y _ => by ring)
      _ = 0 := by rw [ts_sq_bal b hb x, mul_zero]
  · simp

private theorem ts_ite_sum (c : Prop) [Decidable c] (f : Ty → ℤ) :
    (if c then ∑ b, f b else 0) = ∑ b, if c then f b else 0 := by
  split_ifs <;> simp

private theorem ts_sum3_comm (f : Ty → Ty → Ty → ℤ) :
    ∑ x, ∑ y, ∑ b, f x y b = ∑ b, ∑ x, ∑ y, f x y b := by
  calc ∑ x, ∑ y, ∑ b, f x y b = ∑ x, ∑ b, ∑ y, f x y b :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ b, ∑ x, ∑ y, f x y b := Finset.sum_comm

private theorem ts_Q_g12 (D : Ty → Ty → ℤ) :
    ∑ x, ∑ y, (if tp x = 1 ∧ tp y = 2 then ts_Q D x y else 0) =
      4 * ∑ b, (if tp b = 1 then ts_S D b else 0) := by
  unfold ts_Q
  simp only [ts_ite_sum]
  rw [ts_sum3_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hb : tp b = 1
  · simp only [hb, ite_true]
    rw [← ts_sq_g12 b hb, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs <;> ring
  · simp [hb]

/-- The total from part 0 to part 1, read at the types of part 1. -/
private theorem ts_S_sum (D : Ty → Ty → ℤ) :
    ∑ b, (if tp b = 1 then ts_S D b else 0) =
      ∑ x, ∑ y, (if tp x = 0 ∧ tp y = 1 then D x y else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold ts_S
  rw [ts_ite_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hb : tp b = 1 <;> by_cases ha : tp a = 0 <;> simp [ha, hb]

private theorem ts_sumsum_sub (c : Ty → Ty → Prop) [∀ x y, Decidable (c x y)]
    (A B : Ty → Ty → ℤ) (t : ℤ) :
    ∑ x, ∑ y, (if c x y then A x y - t * B x y else 0) =
      (∑ x, ∑ y, if c x y then A x y else 0) - t * ∑ x, ∑ y, if c x y then B x y else 0 := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  split_ifs <;> ring

/-- Removing the laps: `D - h Q` is legal for `k₀`. -/
private theorem ts_D0_legal (k : ℕ) (hk : 4 ≤ k) (D : Ty → Ty → ℤ)
    (hD : GLegal tp (sgnZ sig1) k D) :
    GLegal tp (sgnZ sig1) (k0of k) (fun x y => D x y - (hof k : ℤ) * ts_Q D x y) where
  sym x y := by rw [hD.sym x y, ts_Q_symm D x y]
  supp x y h := by rw [hD.supp x y h, ts_Q_supp D x y h]; ring
  bal x := by
    simp only [mul_sub, Finset.sum_sub_distrib, hD.bal x]
    have : ∑ y, sgnZ sig1 x y * ((hof k : ℤ) * ts_Q D x y) =
        (hof k : ℤ) * ∑ y, sgnZ sig1 x y * ts_Q D x y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [this, ts_Q_bal, mul_zero, sub_zero]
  arow x hx := by
    simp only [ts_Q_p0 D x _ hx, mul_zero, sub_zero]
    exact hD.arow x hx
  glob := by
    have hlen := len_eq k hk
    have hlenZ : (2 * (k0of k : ℤ) + 1 + 4 * (hof k : ℤ)) = 2 * (k : ℤ) + 1 := by
      exact_mod_cast hlen
    rw [ts_sumsum_sub (fun x y => tp x = 1 ∧ tp y = 2),
      ts_sumsum_sub (fun x y => tp x = 0 ∧ tp y = 1), hD.glob, ts_Q_g12, ts_S_sum]
    have h01 : ∑ x, ∑ y, (if tp x = 0 ∧ tp y = 1 then ts_Q D x y else 0) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun y _ => ?_))
      split_ifs with h
      · exact ts_Q_p0 D x y h.1
      · rfl
    rw [h01]
    linear_combination (-1 : ℤ) * (∑ x, ∑ y, (if tp x = 0 ∧ tp y = 1 then D x y else 0)) * hlenZ

/-! ### Lengthening, and the bound -/

private theorem ts_ext (k : ℕ) (hk : 4 ≤ k) (hk0 : k0of k = 4 ∨ k0of k = 5) (i : Fin 31)
    (x y : Ty) :
    cntZ (2 * k + 1) (extA k (bas0 (k0of k) i)) x y =
      cntZ (2 * k0of k + 1) (tabA0 (k0of k) (bas0 (k0of k) i)) x y +
        (hof k : ℤ) * ts_sq (tabA0 (k0of k) (bas0 (k0of k) i) 1) x y := by
  have h0 := ts_start hk0 i
  have h1 : tp (tabA0 (k0of k) (bas0 (k0of k) i) 1) ≠ 0 := by
    rw [(ts_ends hk0 i).1]; decide
  unfold cntZ extA ts_sq cntZ
  rw [ecnt_extW 0 k hk _ (ts_per hk0 i) h0 h1 x y,
    lapAt_ecnt 0 _ _ h0 h1 0 (by decide) x y]
  push_cast
  ring

/-- `∑_r g (row r)` is at most the sum of `g` over the pairs `x < y`. -/
private theorem ts_rows_le {k0 : ℕ} (hk0 : k0 = 4 ∨ k0 = 5) (g : Ty → Ty → ℤ)
    (hg : ∀ x y, 0 ≤ g x y) :
    ∑ r, g (rows0 k0 r).1 (rows0 k0 r).2 ≤ ∑ x, ∑ y, if x < y then g x y else 0 := by
  have hinj : Set.InjOn (rows0 k0) (univ : Finset (Fin 31)) :=
    fun r _ r' _ h => ts_rows_inj hk0 r r' h
  calc ∑ r, g (rows0 k0 r).1 (rows0 k0 r).2
      = ∑ p ∈ univ.image (rows0 k0), g p.1 p.2 := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ p ∈ univ.filter (fun p : Ty × Ty => p.1 < p.2), g p.1 p.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hp
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ts_rows_lt hk0 r⟩
        · intro p _ _
          exact hg _ _
    _ = ∑ p : Ty × Ty, if p.1 < p.2 then g p.1 p.2 else 0 := by
        rw [Finset.sum_filter]
    _ = ∑ x, ∑ y, if x < y then g x y else 0 := by
        rw [Fintype.sum_prod_type]

/-- For a symmetric vector that vanishes on the diagonal, the sum over ordered pairs is twice
the sum over the pairs `x < y`. -/
private theorem ts_half (D : Ty → Ty → ℤ) (hs : ∀ x y, D x y = D y x) (hd : ∀ x, D x x = 0) :
    ∑ x, ∑ y, |D x y| = 2 * ∑ x, ∑ y, if x < y then |D x y| else 0 := by
  have h1 : ∀ x y, |D x y| = (if x < y then |D x y| else 0) + (if y < x then |D y x| else 0) := by
    intro x y
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [hd]
    · simp [h, not_lt.2 h.le, hs]
  have h2 : ∑ x, ∑ y, (if y < x then |D y x| else 0) =
      ∑ x, ∑ y, (if x < y then |D x y| else 0) := Finset.sum_comm
  calc ∑ x, ∑ y, |D x y|
      = ∑ x, ∑ y, ((if x < y then |D x y| else 0) + (if y < x then |D y x| else 0)) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => h1 x y))
    _ = 2 * ∑ x, ∑ y, if x < y then |D x y| else 0 := by
        simp only [Finset.sum_add_distrib, h2]; ring

/-- The weighted squares are small on the pairs `x < y`. -/
private theorem ts_Q_le (D : Ty → Ty → ℤ) :
    ∑ x, ∑ y, (if x < y then |ts_Q D x y| else 0) ≤
      4 * ∑ x, ∑ y, if x < y then |D x y| else 0 := by
  have hQ : ∀ x y, |ts_Q D x y| ≤ ∑ b, if tp b = 1 then |ts_S D b| * ts_sq b x y else 0 := by
    intro x y
    unfold ts_Q
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => ?_))
    split_ifs
    · rw [abs_mul, abs_of_nonneg (ts_sq_nonneg b x y)]
    · simp
  calc ∑ x, ∑ y, (if x < y then |ts_Q D x y| else 0)
      ≤ ∑ x, ∑ y, (if x < y then
          ∑ b, (if tp b = 1 then |ts_S D b| * ts_sq b x y else 0) else 0) := by
        refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => ?_))
        split_ifs
        · exact hQ x y
        · exact le_rfl
    _ = ∑ b, (if tp b = 1 then 4 * |ts_S D b| else 0) := by
        simp only [ts_ite_sum]
        rw [ts_sum3_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases hb : tp b = 1
        · simp only [hb, ite_true]
          rw [← ts_sq_lt b hb, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          split_ifs <;> ring
        · simp [hb]
    _ ≤ ∑ b, (if tp b = 1 then 4 * ∑ a, (if tp a = 0 then |D a b| else 0) else 0) := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        split_ifs
        · unfold ts_S
          refine mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ => ?_)))
            (by norm_num)
          split_ifs <;> simp
        · exact le_rfl
    _ ≤ ∑ b, 4 * ∑ a, (if a < b then |D a b| else 0) := by
        refine Finset.sum_le_sum (fun b _ => ?_)
        split_ifs with hb
        · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => ?_)) (by norm_num)
          split_ifs with ha hab
          · exact le_rfl
          · exact absurd (ts_lt_of_tp a b ha hb) hab
          · exact abs_nonneg _
          · exact le_rfl
        · exact mul_nonneg (by norm_num)
            (Finset.sum_nonneg (fun a _ => by split_ifs <;> simp))
    _ = 4 * ∑ x, ∑ y, if x < y then |D x y| else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]

/-! ### The theorem -/

/-- Every legal integral vector on types is an integral combination of the 31 lengthened
basis walks, with coefficients of total absolute value at most `77 k` times its norm. -/
theorem type_solve (k : ℕ) (hk : 4 ≤ k) (D : Ty → Ty → ℤ)
    (hD : GLegal tp (sgnZ sig1) k D) :
    ∃ a : Fin 31 → ℤ,
      (∀ x y, D x y = ∑ i, a i * cntZ (2 * k + 1) (extA k (bas0 (k0of k) i)) x y) ∧
      ∑ i, (a i).natAbs ≤ 77 * k * nrm D := by
  have hk0 : k0of k = 4 ∨ k0of k = 5 := by unfold k0of; split_ifs <;> simp
  have hlen := len_eq k hk
  have hD0 := ts_D0_legal k hk D hD
  set D0 : Ty → Ty → ℤ := fun x y => D x y - (hof k : ℤ) * ts_Q D x y with hD0def
  set a : Fin 31 → ℤ := fun i =>
    ∑ r, binv0 (k0of k) i r * D0 (rows0 (k0of k) r).1 (rows0 (k0of k) r).2 with ha
  set c : Fin 31 → Ty → Ty → ℤ := fun i =>
    cntZ (2 * k0of k + 1) (tabA0 (k0of k) (bas0 (k0of k) i)) with hc
  set t : Fin 31 → Ty := fun i => tabA0 (k0of k) (bas0 (k0of k) i) 1 with ht
  have hsol : ∀ x y, D0 x y = ∑ i, a i * c i x y := ts_solve hk0 D0 hD0
  -- the totals from part 0
  have hS : ∀ b, tp b = 1 → ts_S D b = ∑ i, a i * (if b = t i then 1 else 0) := by
    intro b hb
    calc ts_S D b = ∑ x, (if tp x = 0 then D0 x b else 0) := by
          unfold ts_S
          refine Finset.sum_congr rfl (fun x _ => ?_)
          split_ifs with hx
          · simp only [hD0def, ts_Q_p0 D x b hx, mul_zero, sub_zero]
          · rfl
      _ = ∑ x, ∑ i, a i * (if tp x = 0 then c i x b else 0) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [hsol x b]
          split_ifs <;> simp
      _ = ∑ i, a i * (if b = t i then 1 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.mul_sum, ts_oneside hk0 i b hb]
  have hQ : ∀ x y, ts_Q D x y = ∑ i, a i * ts_sq (t i) x y := by
    intro x y
    unfold ts_Q
    calc ∑ b, (if tp b = 1 then ts_S D b * ts_sq b x y else 0)
        = ∑ b, ∑ i, a i * (if b = t i then ts_sq b x y else 0) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          split_ifs with hb
          · rw [hS b hb, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            split_ifs <;> ring
          · symm
            refine Finset.sum_eq_zero (fun i _ => ?_)
            have hne : ¬ b = t i := by
              rintro rfl
              exact hb (ts_ends hk0 i).1
            simp [hne]
      _ = ∑ i, a i * ts_sq (t i) x y := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Finset.mul_sum, Finset.sum_ite_eq']
          simp
  refine ⟨a, ?_, ?_⟩
  · intro x y
    have e1 : D x y = D0 x y + (hof k : ℤ) * ts_Q D x y := by simp only [hD0def]; ring
    rw [e1, hsol x y, hQ x y, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ts_ext k hk hk0 i x y]
    simp only [hc, ht]
    ring
  · -- the bound
    set P : ℤ := ∑ x, ∑ y, if x < y then |D x y| else 0 with hP
    have hP0 : 0 ≤ P := Finset.sum_nonneg (fun x _ => Finset.sum_nonneg
      (fun y _ => by split_ifs <;> simp))
    have hnrm : ((nrm D : ℕ) : ℤ) = 2 * P := by
      rw [hP, ← ts_half D hD.sym (fun x => hD.supp x x rfl)]
      simp only [nrm, Nat.cast_sum, Int.natCast_natAbs]
    have hrD : ∑ r, |D (rows0 (k0of k) r).1 (rows0 (k0of k) r).2| ≤ P :=
      ts_rows_le hk0 (fun x y => |D x y|) (fun x y => abs_nonneg _)
    have hrQ : ∑ r, |ts_Q D (rows0 (k0of k) r).1 (rows0 (k0of k) r).2| ≤ 4 * P :=
      (ts_rows_le hk0 (fun x y => |ts_Q D x y|) (fun x y => abs_nonneg _)).trans (ts_Q_le D)
    have hr0 : ∑ r, |D0 (rows0 (k0of k) r).1 (rows0 (k0of k) r).2| ≤
        P + (hof k : ℤ) * (4 * P) := by
      calc ∑ r, |D0 (rows0 (k0of k) r).1 (rows0 (k0of k) r).2|
          ≤ ∑ r, (|D (rows0 (k0of k) r).1 (rows0 (k0of k) r).2| +
              (hof k : ℤ) * |ts_Q D (rows0 (k0of k) r).1 (rows0 (k0of k) r).2|) := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            simp only [hD0def]
            refine (abs_sub _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (hof k : ℤ))]
        _ = ∑ r, |D (rows0 (k0of k) r).1 (rows0 (k0of k) r).2| +
              (hof k : ℤ) * ∑ r, |ts_Q D (rows0 (k0of k) r).1 (rows0 (k0of k) r).2| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ P + (hof k : ℤ) * (4 * P) := by
            gcongr
    have ha_le : ∑ i, |a i| ≤ 77 * (P + (hof k : ℤ) * (4 * P)) := by
      calc ∑ i, |a i|
          ≤ ∑ i, ∑ r, |binv0 (k0of k) i r| *
              |D0 (rows0 (k0of k) r).1 (rows0 (k0of k) r).2| := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            simp only [ha]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            simp only [abs_mul]
        _ = ∑ r, (∑ i, |binv0 (k0of k) i r|) *
              |D0 (rows0 (k0of k) r).1 (rows0 (k0of k) r).2| := by
            rw [Finset.sum_comm]
            simp only [Finset.sum_mul]
        _ ≤ ∑ r, 77 * |D0 (rows0 (k0of k) r).1 (rows0 (k0of k) r).2| := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            exact mul_le_mul_of_nonneg_right (ts_col hk0 r) (abs_nonneg _)
        _ ≤ 77 * (P + (hof k : ℤ) * (4 * P)) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left hr0 (by norm_num)
    have hkh : (1 : ℤ) + 4 * (hof k : ℤ) ≤ 2 * (k : ℤ) := by
      have : 1 + 4 * hof k ≤ 2 * k := by rcases hk0 with h | h <;> rw [h] at hlen <;> omega
      exact_mod_cast this
    have hfin : ∑ i, |a i| ≤ 77 * (k : ℤ) * ((nrm D : ℕ) : ℤ) := by
      rw [hnrm]
      calc ∑ i, |a i| ≤ 77 * (P + (hof k : ℤ) * (4 * P)) := ha_le
        _ = 77 * ((1 + 4 * (hof k : ℤ)) * P) := by ring
        _ ≤ 77 * ((2 * (k : ℤ)) * P) := by
            gcongr
        _ = 77 * (k : ℤ) * (2 * P) := by ring
    have : ((∑ i, (a i).natAbs : ℕ) : ℤ) = ∑ i, |a i| := by
      simp only [Nat.cast_sum, Int.natCast_natAbs]
    have h2 : ((∑ i, (a i).natAbs : ℕ) : ℤ) ≤ ((77 * k * nrm D : ℕ) : ℤ) := by
      rw [this]; push_cast; exact hfin
    exact_mod_cast h2

end TripartiteOdd
