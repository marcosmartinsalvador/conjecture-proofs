import conjectures.hibbard_deletion_coin.Trees
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! What holds for every tree: the sum of the depths is at least `n log n / 5` and at most `n ^ 2`. -/

namespace Coin

open BinaryTree

lemma length_node (k : ℕ) (l r : BinaryTree ℕ) :
    (node k l r).keys.length = l.keys.length + r.keys.length + 1 := by
  simp [BinaryTree.keys]; ring

lemma depth_le_sq : ∀ t : BinaryTree ℕ, t.depthSum 0 ≤ t.keys.length ^ 2
  | nil => by simp [BinaryTree.depthSum]
  | node k l r => by
    have h1 := depth_le_sq l
    have h2 := depth_le_sq r
    rw [depthSum_node, length_node]
    nlinarith

lemma depth_ge_pred : ∀ t : BinaryTree ℕ, t.keys.length ≤ t.depthSum 0 + 1
  | nil => by simp [BinaryTree.keys]
  | node k l r => by rw [depthSum_node, length_node]; omega

lemma depth_ge_log : ∀ t : BinaryTree ℕ,
    ((t.keys.length : ℝ) + 1) * Real.log (t.keys.length + 1) - 2 * t.keys.length * Real.log 2 ≤
      Real.log 2 * t.depthSum 0
  | nil => by simp [BinaryTree.keys, BinaryTree.depthSum]
  | node k l r => by
    have h1 := depth_ge_log l
    have h2 := depth_ge_log r
    rw [depthSum_node, length_node]
    push_cast
    set x : ℝ := (l.keys.length : ℝ) + 1 with hx
    set y : ℝ := (r.keys.length : ℝ) + 1 with hy
    have hx0 : 0 < x := by positivity
    have hy0 : 0 < y := by positivity
    have h3 := Real.convexOn_mul_log.2 (Set.mem_Ici.2 hx0.le) (Set.mem_Ici.2 hy0.le)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h3
    have h4 : Real.log (1 / 2 * x + 1 / 2 * y) = Real.log (x + y) - Real.log 2 := by
      rw [← Real.log_div (by positivity) (by norm_num)]; congr 1; ring
    rw [h4] at h3
    have h5 : (l.keys.length : ℝ) + r.keys.length + 1 + 1 = x + y := by rw [hx, hy]; ring
    rw [h5]
    have h6 : (l.keys.length : ℝ) = x - 1 := by rw [hx]; ring
    have h7 : (r.keys.length : ℝ) = y - 1 := by rw [hy]; ring
    rw [h6] at h1 ⊢
    rw [h7] at h2 ⊢
    nlinarith

/-- Every tree with `n` keys has average depth at least `log n / 5`. -/
lemma depth_ge {t : BinaryTree ℕ} (h : 2 ≤ t.keys.length) :
    (t.keys.length : ℝ) * (Real.log t.keys.length / 5) ≤ t.depthSum 0 := by
  have h1 := depth_ge_log t
  have h2 : (t.keys.length : ℝ) ≤ t.depthSum 0 + 1 := by exact_mod_cast depth_ge_pred t
  have h3 : (2 : ℝ) ≤ t.keys.length := by exact_mod_cast h
  set m : ℝ := (t.keys.length : ℝ)
  set s : ℝ := (t.depthSum 0 : ℝ)
  have h4 : Real.log m ≤ Real.log (m + 1) := Real.log_le_log (by linarith) (by linarith)
  have h5 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have h6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h7 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h8 : m * Real.log m ≤ (m + 1) * Real.log (m + 1) := by nlinarith
  have h9 : m / 2 ≤ s := by linarith
  have h10 : m * Real.log m ≤ 5 * (Real.log 2 * s) := by nlinarith
  have h11 : Real.log 2 * s ≤ s := by nlinarith
  linarith

end Coin
