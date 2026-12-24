import conjectures.evasiveness_general_bound.Finite

/-!
Bit facts about the finite model: the bits of `act g S` and of `rel m S`, the class permutations
of the 24 group permutations, and the weight.
-/

namespace Evasive.Fin20

theorem testBit_foldl_or (q : ℕ → Bool) (f : ℕ → ℕ) (k : ℕ) :
    ∀ (l : List ℕ) (T : ℕ), (l.foldl (fun T j => if q j then T ||| f j else T) T).testBit k =
      (T.testBit k || l.any (fun j => q j && (f j).testBit k))
  | [], T => by simp
  | j :: l, T => by
    simp only [List.foldl_cons, List.any_cons]
    rw [testBit_foldl_or q f k l]
    split_ifs with h
    · simp [Nat.testBit_or, h, Bool.or_assoc]
    · simp [h]

theorem testBit_act (g : List ℕ) (S k : ℕ) :
    (act g S).testBit k = (List.range 20).any (fun j => S.testBit j && decide (classImg g j = k)) := by
  unfold act
  rw [testBit_foldl_or (fun j => S.testBit j) (fun j => 1 <<< classImg g j) k]
  simp [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_rel (m S k : ℕ) :
    (rel m S).testBit k =
      (List.range 20).any (fun j => S.testBit j && ((relTab.getD m []).getD j 0).testBit k) := by
  unfold rel
  rw [testBit_foldl_or (fun j => S.testBit j) (fun j => (relTab.getD m []).getD j 0) k]
  simp

theorem classImg_inj : ∀ g ∈ syms, ∀ j < 20, ∀ j' < 20, classImg g j = classImg g j' → j = j' := by
  decide +kernel

theorem classImg_lt20 : ∀ g ∈ syms, ∀ j < 20, classImg g j < 20 := by
  decide +kernel

theorem act_testBit_img {g : List ℕ} (hg : g ∈ syms) (S : ℕ) {j : ℕ} (hj : j < 20) :
    (act g S).testBit (classImg g j) = S.testBit j := by
  rw [testBit_act]
  cases hS : S.testBit j
  · simp only [List.any_eq_false, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro j' hj' h1 h2
    rw [classImg_inj g hg j' hj' j hj h2] at h1
    rw [h1] at hS; exact absurd hS (by simp)
  · simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨j, hj, hS, rfl⟩

theorem testBit_lt_of_lt {S k : ℕ} (hS : S < 2 ^ 20) (hk : 20 ≤ k) : S.testBit k = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by norm_num) hk))

end Evasive.Fin20
