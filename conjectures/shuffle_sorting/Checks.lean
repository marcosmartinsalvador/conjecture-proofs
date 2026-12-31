import conjectures.shuffle_sorting.Statement

/-! Small facts that would fail if a definition were wrong. -/

namespace ShuffleNet

/-- The step `Fin.val`-free picture for four registers: the perfect shuffle turns `a b c d` into `a c b d`. -/
example (x : ℕ → ℕ) : [step 2 (fun _ => .keep) x 0, step 2 (fun _ => .keep) x 1, step 2 (fun _ => .keep) x 2, step 2 (fun _ => .keep) x 3] =
    [x 0, x 2, x 1, x 3] := by simp [step, Op.out]

/-- For eight registers: `0 4 1 5 2 6 3 7`. -/
example : (List.range 8).map (step 4 (fun _ => .keep) id) = [0, 4, 1, 5, 2, 6, 3, 7] := by decide

/-- One comparison sorts two registers. -/
theorem sorts_one : Sorts 1 [fun _ => .minmax] := by
  intro α _ x i hi j hj hij
  simp only [Set.mem_Iio, pow_one] at hi hj
  interval_cases i <;> interval_cases j <;> simp_all [run, step, Op.out]

/-- Doing nothing does not sort. -/
theorem not_sorts_nil (d : ℕ) (hd : 1 ≤ d) : ¬ Sorts d [] := by
  intro h
  have h2 : 2 ≤ 2 ^ d := by calc 2 = 2 ^ 1 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hd
  have h1 := h ℤ (fun i => -(i : ℤ)) (a := 0) (by simp) (b := 1) (by simp; omega) (by norm_num)
  simp [run] at h1

/-- Without a comparison in it, no network sorts: a shuffle alone only moves the items. -/
theorem step_shuffle {α : Type} [LinearOrder α] (h : ℕ) (x : ℕ → α) (i : ℕ) :
    step h (fun _ => .keep) x (2 * i) = x i ∧ step h (fun _ => .keep) x (2 * i + 1) = x (h + i) := by
  constructor
  · simp [step, Op.out]
  · have h1 : (2 * i + 1) / 2 = i := by omega
    have h2 : (2 * i + 1) % 2 = 1 := by omega
    simp [step, Op.out, h1, h2]

/-- A box gives back the same two items. -/
theorem out_same {α : Type} [LinearOrder α] (o : Op) (p : α × α) : o.out p = p ∨ o.out p = (p.2, p.1) := by
  cases o
  · rcases le_total p.1 p.2 with h | h
    · left; simp [Op.out, h]
    · right; simp [Op.out, h]
  · rcases le_total p.1 p.2 with h | h
    · right; simp [Op.out, h]
    · left; simp [Op.out, h]
  · left; rfl
  · right; rfl

/-- One step only rearranges the items of the registers `0, …, 2 h - 1`. -/
theorem step_perm {α : Type} [LinearOrder α] (h : ℕ) (op : ℕ → Op) (x : ℕ → α) :
    ((List.range (2 * h)).map (step h op x)).Perm ((List.range (2 * h)).map x) := by
  have key : ∀ n, ((List.range (2 * n)).map (step h op x)).Perm ((List.range n).map x ++ (List.range n).map (fun i => x (h + i))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : (List.range (2 * (n + 1))).map (step h op x) = (List.range (2 * n)).map (step h op x) ++ [step h op x (2 * n), step h op x (2 * n + 1)] := by
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ, List.range_succ]; simp
      have e2 : [step h op x (2 * n), step h op x (2 * n + 1)].Perm [x n, x (h + n)] := by
        have h1 : (2 * n + 1) / 2 = n := by omega
        have h2 : (2 * n + 1) % 2 = 1 := by omega
        have h3 : (2 * n) / 2 = n := by omega
        have h4 : (2 * n) % 2 = 0 := by omega
        simp only [step, h1, h2, h3, h4]
        rcases out_same (op n) (x n, x (h + n)) with h5 | h5 <;> rw [h5]
        · simp
        · simpa using List.Perm.swap _ _ _
      rw [e1, List.range_succ, List.map_append, List.map_append]
      refine (ih.append e2).trans ?_
      simp only [List.map_cons, List.map_nil, List.append_assoc]
      refine List.Perm.append_left _ ?_
      exact (List.perm_append_comm_assoc _ [x n] [x (h + n)])
  refine (key h).trans (List.Perm.of_eq ?_)
  rw [two_mul, List.range_add, List.map_append, List.map_map]; rfl

/-- So a network never loses an item. -/
theorem run_perm {α : Type} [LinearOrder α] (h : ℕ) (net : List (ℕ → Op)) (x : ℕ → α) :
    ((List.range (2 * h)).map (run h net x)).Perm ((List.range (2 * h)).map x) := by
  induction net generalizing x with
  | nil => exact List.Perm.refl _
  | cons op net ih => exact (ih (step h op x)).trans (step_perm h op x)

end ShuffleNet
