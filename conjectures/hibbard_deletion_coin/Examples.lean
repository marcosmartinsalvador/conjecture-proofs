import conjectures.hibbard_deletion_coin.Statement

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
example : (insertAll (fun i => [4, 2, 7, 1, 3, 6, 8, 5].getD i 0) 8).delete true 4 =
      node 5 (node 2 (node 1 nil nil) (node 3 nil nil))
        (node 7 (node 6 nil nil) (node 8 nil nil)) ∧
    (insertAll (fun i => [4, 2, 7, 1, 3, 6, 8, 5].getD i 0) 8).delete false 4 =
      node 3 (node 2 (node 1 nil nil) nil)
        (node 7 (node 6 (node 5 nil nil) nil) (node 8 nil nil)) := by decide +kernel

/-- Each rule moves a subtree up only if there is no key on its own side. -/
example : (node 1 nil (node 3 (node 2 nil nil) nil)).delete true 1 = node 2 nil (node 3 nil nil) ∧
    (node 1 nil (node 3 (node 2 nil nil) nil)).delete false 1 = node 3 (node 2 nil nil) nil ∧
    (node 3 (node 1 nil (node 2 nil nil)) nil).delete true 3 = node 1 nil (node 2 nil nil) ∧
    (node 3 (node 1 nil (node 2 nil nil)) nil).delete false 3 = node 2 (node 1 nil nil) nil := by
  decide +kernel

/-- One update: the key with one smaller key, 6, is deleted, and then 3 is inserted. -/
example : afterUpdates 3 (fun i => [6, 2, 9, 3].getD i 0) (fun _ => 1) (fun _ => true) 1 =
      node 9 (node 2 nil (node 3 nil nil)) nil ∧
    afterUpdates 3 (fun i => [6, 2, 9, 3].getD i 0) (fun _ => 1) (fun _ => false) 1 =
      node 2 nil (node 9 (node 3 nil nil) nil) := by decide +kernel
