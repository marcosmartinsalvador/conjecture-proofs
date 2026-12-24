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
