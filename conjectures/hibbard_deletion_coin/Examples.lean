import conjectures.hibbard_deletion_coin.Statement
import Mathlib.Algebra.BigOperators.Field

/-! Small checks of the definitions in the statement. -/

open BinaryTree

/-- The tree of 4, 2, 7, 1, 3, 6, 8, 5, inserted in this order. -/
example : insertAll (fun i => [4, 2, 7, 1, 3, 6, 8, 5].getD i 0) 8 =
    node 4 (node 2 (node 1 nil nil) (node 3 nil nil))
      (node 7 (node 6 (node 5 nil nil) nil) (node 8 nil nil)) := by decide +kernel

/-- Its depths are 0, 1, 1, 2, 2, 2, 2, 3. -/
example : (insertAll (fun i => [4, 2, 7, 1, 3, 6, 8, 5].getD i 0) 8).depthSum 0 = 13 := by
  decide +kernel

/-- Deleting the root 4 moves the next larger key 5 to the root, or the next smaller key 3. -/
example : (insertAll (fun i => [4, 2, 7, 1, 3, 6, 8, 5].getD i 0) 8).delete (fullJoin true) 4 =
      node 5 (node 2 (node 1 nil nil) (node 3 nil nil))
        (node 7 (node 6 nil nil) (node 8 nil nil)) ∧
    (insertAll (fun i => [4, 2, 7, 1, 3, 6, 8, 5].getD i 0) 8).delete (fullJoin false) 4 =
      node 3 (node 2 (node 1 nil nil) nil)
        (node 7 (node 6 (node 5 nil nil) nil) (node 8 nil nil)) := by decide +kernel

/-- In the first rule each side moves a subtree up only if there is no key on that side. -/
example : (node 1 nil (node 3 (node 2 nil nil) nil)).delete (fullJoin true) 1 = node 2 nil (node 3 nil nil) ∧
    (node 1 nil (node 3 (node 2 nil nil) nil)).delete (fullJoin false) 1 = node 3 (node 2 nil nil) nil ∧
    (node 3 (node 1 nil (node 2 nil nil)) nil).delete (fullJoin true) 3 = node 1 nil (node 2 nil nil) ∧
    (node 3 (node 1 nil (node 2 nil nil)) nil).delete (fullJoin false) 3 = node 2 (node 1 nil nil) nil := by
  decide +kernel

/-- One update: the key with one smaller key, 6, is deleted, and then 3 is inserted. -/
example : afterUpdates fullJoin 3 (fun i => [6, 2, 9, 3].getD i 0) (fun _ => 1) (fun _ => true) 1 =
      node 9 (node 2 nil (node 3 nil nil)) nil ∧
    afterUpdates fullJoin 3 (fun i => [6, 2, 9, 3].getD i 0) (fun _ => 1) (fun _ => false) 1 =
      node 2 nil (node 9 (node 3 nil nil) nil) := by decide +kernel

/-- In the textbook rule an only subtree moves up, whatever the coin says; with two subtrees the
coin decides as in the first rule. -/
example : (∀ c, (node 1 nil (node 3 (node 2 nil nil) nil)).delete (textbookJoin c) 1 =
      node 3 (node 2 nil nil) nil) ∧
    (∀ c, (node 3 (node 1 nil (node 2 nil nil)) nil).delete (textbookJoin c) 3 =
      node 1 nil (node 2 nil nil)) ∧
    (∀ c, (node 1 nil nil).delete (textbookJoin c) 1 = nil) ∧
    (node 2 (node 1 nil nil) (node 3 nil nil)).delete (textbookJoin true) 2 =
      node 3 (node 1 nil nil) nil ∧
    (node 2 (node 1 nil nil) (node 3 nil nil)).delete (textbookJoin false) 2 =
      node 1 nil (node 3 nil nil) := by decide +kernel

/-- Two ways to take turns: the first side is right, or left. -/
example : (∀ t : ℕ, (fun t => decide (t % 2 = 0)) (t + 1) = !(fun t => decide (t % 2 = 0)) t) ∧
    (∀ t : ℕ, (fun t => decide (t % 2 = 1)) (t + 1) = !(fun t => decide (t % 2 = 1)) t) := by
  constructor <;> intro t <;> rcases Nat.mod_two_eq_zero_or_one t with h | h <;>
    simp [Nat.add_mod, h]

/-- Two updates that take turns, right first: in the tree of 6, 2, 9 the key 6 is deleted (9 moves
up) and 4 is inserted; then the key 4 is deleted and 7 is inserted. With two subtrees at 6 the first
side matters. -/
example : afterUpdates textbookJoin 3 (fun i => [6, 2, 9, 4, 7].getD i 0) (fun _ => 1)
      (fun t => decide (t % 2 = 0)) 2 = node 9 (node 2 nil (node 7 nil nil)) nil ∧
    afterUpdates textbookJoin 3 (fun i => [6, 2, 9, 4, 7].getD i 0) (fun _ => 1)
      (fun t => decide (t % 2 = 1)) 2 = node 2 nil (node 9 (node 7 nil nil) nil) := by
  decide +kernel

/-- Without updates, two keys have the average depth 1/2. -/
example (join : Bool → BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (side : ℕ → Bool) :
    averageDepth join side 2 0 = 1 / 2 := by
  have h : ∀ σ : Equiv.Perm (Fin (2 + 0)), (insertAll (fun i => if h : i < 2 + 0 then
      ((σ ⟨i, h⟩ : Fin (2 + 0)) : ℕ) else 0) 2).depthSum 0 = 1 := by decide +kernel
  unfold averageDepth
  simp only [afterUpdates, h]
  simp [Fintype.card_perm, Nat.factorial]

/-- Without updates, three keys have the average depth 8/9: four of the six orders give a path, with
the depths 0, 1, 2, and two orders give a root with two children. -/
example (join : Bool → BinaryTree ℕ → BinaryTree ℕ → BinaryTree ℕ) (side : ℕ → Bool) :
    averageDepth join side 3 0 = 8 / 9 := by
  have h : ∑ σ : Equiv.Perm (Fin (3 + 0)), (insertAll (fun i => if h : i < 3 + 0 then
      ((σ ⟨i, h⟩ : Fin (3 + 0)) : ℕ) else 0) 3).depthSum 0 = 16 := by decide +kernel
  have h' : ∑ σ : Equiv.Perm (Fin (3 + 0)), ((insertAll (fun i => if h : i < 3 + 0 then
      ((σ ⟨i, h⟩ : Fin (3 + 0)) : ℕ) else 0) 3).depthSum 0 : ℝ) = 16 := by exact_mod_cast h
  unfold averageDepth
  simp only [afterUpdates, Finset.univ_unique, Finset.sum_singleton, ← Finset.sum_div]
  rw [h']
  simp [Fintype.card_perm, Nat.factorial]
  norm_num
