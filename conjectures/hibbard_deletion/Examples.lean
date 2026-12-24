import conjectures.hibbard_deletion.Statement

/-! Small checks of the definitions in the statement. -/

open BinaryTree

/-- The tree of 4, 2, 7, 1, 3, 6, 8, 5, inserted in this order. -/
example : insertAll (fun i => [4, 2, 7, 1, 3, 6, 8, 5].getD i 0) 8 =
    node 4 (node 2 (node 1 nil nil) (node 3 nil nil))
      (node 7 (node 6 (node 5 nil nil) nil) (node 8 nil nil)) := by decide +kernel

/-- Its depths are 0, 1, 1, 2, 2, 2, 2, 3. -/
example : (insertAll (fun i => [4, 2, 7, 1, 3, 6, 8, 5].getD i 0) 8).depthSum 0 = 13 := by
  decide +kernel

/-- Deleting the root 4 moves the next key 5 to the root. -/
example : (insertAll (fun i => [4, 2, 7, 1, 3, 6, 8, 5].getD i 0) 8).delete hibbardJoin 4 =
    node 5 (node 2 (node 1 nil nil) (node 3 nil nil))
      (node 7 (node 6 nil nil) (node 8 nil nil)) := by decide +kernel

/-- The two rules differ when the left subtree is empty and the right subtree is not: Hibbard's
rule moves the next key up, the textbook rule moves the whole right subtree up. -/
example : (node 1 nil (node 3 (node 2 nil nil) nil)).delete hibbardJoin 1 =
      node 2 nil (node 3 nil nil) ∧
    (node 1 nil (node 3 (node 2 nil nil) nil)).delete textbookJoin 1 =
      node 3 (node 2 nil nil) nil := by decide +kernel

/-- One update: the key with one smaller key, 6, is deleted, and then 3 is inserted. -/
example : afterUpdates hibbardJoin 3 (fun i => [6, 2, 9, 3].getD i 0) (fun _ => 1) 1 =
    node 9 (node 2 nil (node 3 nil nil)) nil := by decide +kernel
