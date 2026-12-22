import conjectures.path_balanced_bst.Statement
import Mathlib.Tactic

/-!
Small facts about the definitions in `Statement.lean`, which would fail if one of them were wrong:
a look-up keeps the keys and their order, every look-up can be carried out, and one worked example.
-/

namespace PathBalance

open BinaryTree

/-- Put the keys in `ks` between the trees in `H` and read everything from left to right. -/
def weave : List ℕ → List (BinaryTree ℕ) → List ℕ
  | [], H => keys (H.headD nil)
  | k :: ks, H => keys (H.headD nil) ++ k :: weave ks H.tail

lemma weave_append (k : ℕ) (H₂ : List (BinaryTree ℕ)) (ks₂ : List ℕ) :
    ∀ (ks₁ : List ℕ) (H₁ : List (BinaryTree ℕ)), H₁.length = ks₁.length + 1 →
      weave (ks₁ ++ k :: ks₂) (H₁ ++ H₂) = weave ks₁ H₁ ++ k :: weave ks₂ H₂
  | [], [h], _ => by simp [weave]
  | a :: ks₁, h :: H₁, e => by
      have := weave_append k H₂ ks₂ ks₁ H₁ (by simpa using e)
      simp [weave, this]

lemma length_keys' : ∀ B : BinaryTree ℕ, (keys B).length = B.numNodes
  | nil => rfl
  | node a l r => by
      simp only [keys, List.length_append, List.length_cons, length_keys' l, length_keys' r,
        numNodes]
      omega

lemma search_length (x : ℕ) : ∀ T, (search x T).2.length = (search x T).1.length + 1
  | nil => rfl
  | node a l r => by
      have hl := search_length x l
      have hr := search_length x r
      simp only [search]
      split_ifs <;> simp [hl, hr]

/-- The path and the subtrees that hang off it make up the whole tree. -/
lemma weave_search (x : ℕ) : ∀ T, weave (search x T).1 (search x T).2 = keys T
  | nil => rfl
  | node a l r => by
      have hl := weave_search x l
      have hr := weave_search x r
      simp only [search]
      split_ifs
      · have := weave_append a [r] [] _ _ (search_length x l)
        rw [this, hl]; simp [weave, keys]
      · have := weave_append a (search x r).2 (search x r).1 [] [l] rfl
        simp only [List.nil_append, List.singleton_append] at this
        rw [this, hr]; simp [weave, keys]
      · simp [weave, keys]

lemma keys_graft : ∀ (B : BinaryTree ℕ) (H : List (BinaryTree ℕ)), H.length = B.numLeaves →
    keys (graft B H) = weave (keys B) H
  | nil, H, _ => by simp [graft, keys, weave]
  | node a l r, H, h => by
      simp only [numLeaves] at h
      have h₁ : (H.take l.numLeaves).length = l.numLeaves := by rw [List.length_take]; omega
      have h₂ : (H.drop l.numLeaves).length = r.numLeaves := by rw [List.length_drop]; omega
      have := weave_append a (H.drop l.numLeaves) (keys r) (keys l) (H.take l.numLeaves)
        (by rw [h₁, numLeaves_eq_numNodes_succ, length_keys'])
      rw [List.take_append_drop] at this
      rw [graft, keys, keys_graft l _ h₁, keys_graft r _ h₂, keys, this]

/-- A look-up keeps the keys and their order. -/
theorem LookUp.keys_eq {x : ℕ} {T T' : BinaryTree ℕ} (h : LookUp x T T') : keys T' = keys T := by
  obtain ⟨B, _, hk, rfl⟩ := h
  rw [keys_graft, hk, weave_search]
  rw [search_length, ← hk, length_keys', numLeaves_eq_numNodes_succ]

/-- So the tree stays a binary search tree. -/
theorem LookUp.isBST {x : ℕ} {T T' : BinaryTree ℕ} (h : LookUp x T T') (hT : IsBST T) :
    IsBST T' := by
  unfold IsBST; rw [h.keys_eq]; exact hT

lemma exists_complete : ∀ (k : ℕ) (l : List ℕ), 2 ^ k ≤ l.length + 1 → l.length + 1 ≤ 2 ^ (k + 1) →
    ∃ B : BinaryTree ℕ, keys B = l ∧ k ≤ fullLevels B ∧ B.height ≤ k + 1
  | 0, [], _, _ => ⟨nil, rfl, le_rfl, by simp⟩
  | 0, [a], _, _ => ⟨node a nil nil, rfl, by simp, by simp⟩
  | 0, _ :: _ :: _, _, h => by simp at h
  | k + 1, l, h₁, h₂ => by
      rw [pow_succ] at h₁ h₂
      have hp := Nat.one_le_two_pow (n := k)
      have hp' : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
      have hlt : l.length / 2 < l.length := by omega
      obtain ⟨B₁, a₁, b₁, c₁⟩ := exists_complete k (l.take (l.length / 2))
        (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
      obtain ⟨B₂, a₂, b₂, c₂⟩ := exists_complete k (l.drop (l.length / 2 + 1))
        (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
      refine ⟨node l[l.length / 2] B₁ B₂, ?_, ?_, ?_⟩
      · rw [keys, a₁, a₂, List.getElem_cons_drop, List.take_append_drop]
      · simp only [fullLevels]; omega
      · simp only [height]; omega

/-- Every look-up can be carried out, so the claim is not about nothing. -/
theorem exists_lookUp (x : ℕ) (T : BinaryTree ℕ) : ∃ T', LookUp x T T' := by
  obtain ⟨B, a, b, c⟩ := exists_complete (Nat.log 2 ((search x T).1.length + 1)) (search x T).1
    (Nat.pow_log_le_self 2 (by omega)) (Nat.lt_pow_succ_log_self (by norm_num) _).le
  exact ⟨_, B, by unfold Complete; omega, a, rfl⟩

/-- Looking up `1` in the path `4 - 3 - 2 - 1` with `9` below `4`: three levels, `9` stays right of
`4`, and the cost is `4`. -/
example : LookUp 1
    (node 4 (node 3 (node 2 (node 1 nil nil) nil) nil) (node 9 nil nil))
    (node 3 (node 2 (node 1 nil nil) nil) (node 4 nil (node 9 nil nil))) :=
  ⟨node 3 (node 2 (node 1 nil nil) nil) (node 4 nil nil), by simp [Complete, fullLevels],
    by simp [keys, search], by simp [graft, search]⟩

example : cost 1 (node 4 (node 3 (node 2 (node 1 nil nil) nil) nil) (node 9 nil nil)) = 4 := by
  simp [cost, search]

/-- A path of three keys is not complete, so a look-up cannot leave it as it is. -/
example : ¬ Complete (node 3 (node 2 (node 1 nil nil) nil) nil) := by
  simp [Complete, fullLevels]

end PathBalance
