import conjectures.simple_symmetric_venn.Walk

/-! The walk that grows step by step. The curves are called `1, ..., n` here. -/

open Finset

namespace SymmVenn

/-- The curves `2, ..., y`. -/
def mid (y : ℕ) : List ℕ := List.range' 2 (y - 1)

lemma mid_succ {y : ℕ} (hy : 1 ≤ y) : mid (y + 1) = mid y ++ [y + 1] := by
  unfold mid
  obtain ⟨z, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [List.range'_concat]
  congr 2
  omega

lemma mid_one : mid 1 = [] := rfl

lemma mem_mid {y a : ℕ} : a ∈ mid y ↔ 2 ≤ a ∧ a ≤ y := by
  unfold mid
  rw [List.mem_range'_1]
  omega

/-- `1, ..., x`. -/
abbrev seg (x : ℕ) : Finset ℕ := Icc 1 x

/-- The curve `j` moves in through `y, ..., 2`. -/
lemma path_down (y : ℕ) (hy : 1 ≤ y) (X Z : List ℕ) (j : ℕ) (P : Finset ℕ) (hX : X.toFinset = insert 1 P) :
    ∃ A, Path (X ++ mid y ++ j :: Z) (X ++ j :: (mid y ++ Z)) A ∧
      (A : Multiset (Finset ℕ)) = (Icc 1 (y - 1)).val.map fun x => seg x ∪ insert j P := by
  induction y, hy using Nat.le_induction generalizing Z with
  | base => exact ⟨[], by simpa [mid_one] using Path.nil _, by simp⟩
  | succ y hy ih =>
    obtain ⟨A, hA, hA'⟩ := ih ((y + 1) :: Z)
    rw [mid_succ hy]
    refine ⟨_ :: A, .cons (l' := X ++ mid y ++ j :: (y + 1) :: Z) ⟨X ++ mid y, y + 1, j, Z, by simp, by simp, rfl⟩ (by simpa using hA), ?_⟩
    rw [← Multiset.cons_coe, hA']
    have h1 : Icc 1 (y + 1 - 1) = insert y (Icc 1 (y - 1)) := by ext a; simp only [mem_Icc, mem_insert]; omega
    have h2 : y ∉ Icc 1 (y - 1) := by simp only [mem_Icc]; omega
    rw [h1, Finset.insert_val_of_notMem h2, Multiset.map_cons]
    congr 1
    ext a
    simp only [mem_insert, List.mem_toFinset, List.mem_append, mem_mid, mem_union, mem_Icc]
    have : a ∈ X ↔ a = 1 ∨ a ∈ P := by rw [← List.mem_toFinset, hX, mem_insert]
    rw [this]
    constructor
    · rintro (h | (h | h) | h) <;> [exact Or.inr (Or.inl h); (left; omega); exact Or.inr (Or.inr h); (left; omega)]
    · rintro (h | h | h)
      · by_cases h1 : a = 1
        · exact Or.inr (Or.inl (Or.inl h1))
        · right; right; omega
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inr h))

/-- The curve `j` moves out through `2, ..., y`. -/
lemma path_up (y : ℕ) (hy : 1 ≤ y) (X Z : List ℕ) (j : ℕ) (P : Finset ℕ) (hX : X.toFinset = insert 1 P) :
    ∃ A, Path (X ++ j :: (mid y ++ Z)) (X ++ mid y ++ j :: Z) A ∧
      (A : Multiset (Finset ℕ)) = (Icc 2 y).val.map fun x => seg x ∪ P := by
  induction y, hy using Nat.le_induction generalizing Z with
  | base => exact ⟨[], by simpa [mid_one] using Path.nil _, by simp⟩
  | succ y hy ih =>
    obtain ⟨A, hA, hA'⟩ := ih ((y + 1) :: Z)
    rw [mid_succ hy]
    refine ⟨A ++ [_], Path.append (l' := X ++ mid y ++ j :: (y + 1) :: Z) (by simpa using hA)
      (Path.single ⟨X ++ mid y, j, y + 1, Z, by simp, by simp, rfl⟩), ?_⟩
    rw [← Multiset.coe_add, hA']
    have h1 : Icc 2 (y + 1) = insert (y + 1) (Icc 2 y) := by ext a; simp only [mem_Icc, mem_insert]; omega
    have h2 : y + 1 ∉ Icc 2 y := by simp only [mem_Icc]; omega
    rw [h1, Finset.insert_val_of_notMem h2, Multiset.map_cons, add_comm, Multiset.coe_singleton,
      Multiset.singleton_add]
    congr 1
    ext a
    simp only [mem_insert, List.mem_toFinset, List.mem_append, mem_mid, mem_union, mem_Icc]
    have : a ∈ X ↔ a = 1 ∨ a ∈ P := by rw [← List.mem_toFinset, hX, mem_insert]
    rw [this]
    constructor
    · rintro (h | (h | h) | h) <;> [(left; omega); (left; omega); exact Or.inr h; (left; omega)]
    · rintro (h | h)
      · by_cases h1 : a = 1
        · exact Or.inr (Or.inl (Or.inl h1))
        · by_cases h2 : a = y + 1
          · exact Or.inl h2
          · right; right; omega
      · exact Or.inr (Or.inl (Or.inr h))

/-- The sets with first block `1, ..., y`, then `y + 1`, then `P`. -/
def chain (y : ℕ) (P : Finset ℕ) : Multiset (Finset ℕ) :=
  (Icc 1 (y - 1)).val.map fun x => seg x ∪ insert (y + 1) P

/-- The sets `1, ..., x` and `P`. -/
def chain0 (y : ℕ) (P : Finset ℕ) : Multiset (Finset ℕ) :=
  (Icc 2 y).val.map fun x => seg x ∪ P

open Classical in
/-- All sets created while curve `y + 1` moves in through `y, ..., 2`, with the detours asked for by `El`. -/
noncomputable def made (El : ℕ → Finset ℕ → Prop) : ℕ → Finset ℕ → Multiset (Finset ℕ)
  | 0, _ => 0
  | y + 1, P => chain (y + 1) P + if 2 ≤ y ∧ El y P then made El y P + made El y (insert (y + 2) P) else 0

lemma path_made (El : ℕ → Finset ℕ → Prop) (y : ℕ) (hy : 1 ≤ y) (X Z : List ℕ) (P : Finset ℕ)
    (hX : X.toFinset = insert 1 P) :
    (∃ A, Path (X ++ mid y ++ (y + 1) :: Z) (X ++ (y + 1) :: (mid y ++ Z)) A ∧
      (A : Multiset (Finset ℕ)) = made El y P) ∧
    (∃ B, Path (X ++ (y + 1) :: (mid y ++ Z)) (X ++ mid y ++ (y + 1) :: Z) B ∧
      (B : Multiset (Finset ℕ)) + chain y P = made El y P + chain0 y P) := by
  induction y, hy using Nat.le_induction generalizing X Z P with
  | base =>
    refine ⟨⟨[], by simpa [mid_one] using Path.nil _, ?_⟩, ⟨[], by simpa [mid_one] using Path.nil _, ?_⟩⟩
    · simp [made, chain]
    · simp [made, chain, chain0]
  | succ y hy ih =>
    by_cases hs : 2 ≤ y ∧ El y P
    · have hE : made El (y + 1) P = chain (y + 1) P + (made El y P + made El y (insert (y + 2) P)) := by
        rw [made, ite_eq_left hs]
      have hX1 : (X ++ [y + 1]).toFinset = insert 1 (insert (y + 1) P) := by
        rw [List.toFinset_append, hX]; ext a; simp
      have hX2 : (X ++ [y + 2]).toFinset = insert 1 (insert (y + 2) P) := by
        rw [List.toFinset_append, hX]; ext a; simp
      have c1 : chain (y + 1) P = (seg 1 ∪ insert (y + 2) P) ::ₘ chain0 y (insert (y + 2) P) := by
        unfold chain chain0
        have h1 : Icc 1 (y + 1 - 1) = insert 1 (Icc 2 y) := by ext a; simp only [mem_Icc, mem_insert]; omega
        have h2 : 1 ∉ Icc 2 y := by simp
        rw [h1, Finset.insert_val_of_notMem h2, Multiset.map_cons]
      rw [hE, mid_succ hy]
      constructor
      · obtain ⟨A1, p1, q1⟩ := (ih X ((y + 2) :: Z) P hX).1
        obtain ⟨A2, p2, q2⟩ := path_down y hy (X ++ [y + 1]) Z (y + 2) _ hX1
        obtain ⟨A4, p4, q4⟩ := (ih (X ++ [y + 2]) Z _ hX2).2
        have p3 : Path (X ++ [y + 1] ++ (y + 2) :: (mid y ++ Z)) (X ++ [y + 2] ++ (y + 1) :: (mid y ++ Z))
            [insert (y + 2) X.toFinset] :=
          Path.single ⟨X, y + 1, y + 2, mid y ++ Z, by simp, by simp, rfl⟩
        refine ⟨A1 ++ (A2 ++ ([insert (y + 2) X.toFinset] ++ A4)), ?_, ?_⟩
        · refine Path.append (l' := X ++ (y + 1) :: (mid y ++ (y + 2) :: Z)) (by simpa using p1) ?_
          refine Path.append (l' := X ++ [y + 1] ++ (y + 2) :: (mid y ++ Z)) (by simpa using p2) ?_
          refine Path.append p3 ?_
          simpa using p4
        · rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, q1, q2]
          have e2 : ((Icc 1 (y - 1)).val.map fun x => seg x ∪ insert (y + 2) (insert (y + 1) P)) =
              chain y (insert (y + 2) P) := by
            unfold chain; simp only [Finset.insert_comm (y + 2) (y + 1)]
          have e3 : insert (y + 2) X.toFinset = seg 1 ∪ insert (y + 2) P := by
            rw [hX]; ext a
            have : (1 ≤ a ∧ a ≤ 1) ↔ a = 1 := by omega
            simp only [mem_insert, mem_union, mem_Icc, this]; tauto
          rw [e2, e3, c1, Multiset.coe_singleton, ← Multiset.singleton_add]
          have := q4
          calc _ = made El y P + {seg 1 ∪ insert (y + 2) P} + (↑A4 + chain y (insert (y + 2) P)) := by abel
            _ = _ := by rw [this]; abel
      · obtain ⟨B1, p1, q1⟩ := (ih (X ++ [y + 2]) Z _ hX2).1
        obtain ⟨B3, p3, q3⟩ := path_up y hy (X ++ [y + 1]) Z (y + 2) _ hX1
        obtain ⟨B4, p4, q4⟩ := (ih X ((y + 2) :: Z) P hX).2
        have p2 : Path (X ++ [y + 2] ++ (y + 1) :: (mid y ++ Z)) (X ++ [y + 1] ++ (y + 2) :: (mid y ++ Z))
            [insert (y + 1) X.toFinset] :=
          Path.single ⟨X, y + 2, y + 1, mid y ++ Z, by simp, by simp, rfl⟩
        refine ⟨B1 ++ ([insert (y + 1) X.toFinset] ++ (B3 ++ B4)), ?_, ?_⟩
        · refine Path.append (l' := X ++ [y + 2] ++ (y + 1) :: (mid y ++ Z)) (by simpa using p1) ?_
          refine Path.append p2 ?_
          refine Path.append (l' := X ++ (y + 1) :: (mid y ++ (y + 2) :: Z)) (by simpa using p3) ?_
          simpa using p4
        · rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, q1, q3]
          have e3 : insert (y + 1) X.toFinset = seg 1 ∪ insert (y + 1) P := by
            rw [hX]; ext a
            have : (1 ≤ a ∧ a ≤ 1) ↔ a = 1 := by omega
            simp only [mem_insert, mem_union, mem_Icc, this]; tauto
          have e4 : (seg 1 ∪ insert (y + 1) P) ::ₘ ((Icc 2 y).val.map fun x => seg x ∪ insert (y + 1) P) =
              (seg (y + 1) ∪ P) ::ₘ chain y P := by
            unfold chain
            rw [← Multiset.map_cons (fun x => seg x ∪ insert (y + 1) P)]
            have h1 : (1 ::ₘ (Icc 2 y).val) = y ::ₘ (Icc 1 (y - 1)).val := by
              have h2 : 1 ∉ Icc 2 y := by simp
              have h3 : y ∉ Icc 1 (y - 1) := by simp only [mem_Icc]; omega
              rw [← Finset.insert_val_of_notMem h2, ← Finset.insert_val_of_notMem h3]
              congr 1
              ext a; simp only [mem_Icc, mem_insert]; omega
            rw [h1, Multiset.map_cons]
            congr 1
            ext a; simp only [mem_insert, mem_union, mem_Icc]
            constructor
            · rintro (h | h | h) <;> [(left; omega); (left; omega); exact Or.inr h]
            · rintro (h | h)
              · by_cases h' : a = y + 1
                · exact Or.inr (Or.inl h')
                · left; omega
              · exact Or.inr (Or.inr h)
          have e5 : chain0 (y + 1) P = (seg (y + 1) ∪ P) ::ₘ chain0 y P := by
            unfold chain0
            have h1 : Icc 2 (y + 1) = insert (y + 1) (Icc 2 y) := by ext a; simp only [mem_Icc, mem_insert]; omega
            have h2 : y + 1 ∉ Icc 2 y := by simp only [mem_Icc]; omega
            rw [h1, Finset.insert_val_of_notMem h2, Multiset.map_cons]
          rw [e3, e5, Multiset.coe_singleton, ← Multiset.singleton_add]
          rw [← Multiset.singleton_add, ← Multiset.singleton_add] at e4
          calc _ = made El y (insert (y + 2) P) + chain (y + 1) P + (({seg 1 ∪ insert (y + 1) P} +
                (Icc 2 y).val.map fun x => seg x ∪ insert (y + 1) P) + ↑B4) := by abel
            _ = made El y (insert (y + 2) P) + chain (y + 1) P + ({seg (y + 1) ∪ P} + (↑B4 + chain y P)) := by
                rw [e4]; abel
            _ = _ := by rw [q4]; abel
    · have hE : made El (y + 1) P = chain (y + 1) P := by rw [made, ite_eq_right hs, add_zero]
      rw [hE]
      constructor
      · exact path_down (y + 1) (by omega) X Z (y + 2) P hX
      · obtain ⟨B, p, q⟩ := path_up (y + 1) (by omega) X Z (y + 2) P hX
        exact ⟨B, p, by rw [q, add_comm]; rfl⟩

/-- The whole walk, from `1, ..., n` to `n - 1, n, 1, ..., n - 2`. -/
lemma path_whole (El : ℕ → Finset ℕ → Prop) {n : ℕ} (hn : 3 ≤ n) :
    ∃ A, Path (1 :: (mid (n - 2) ++ [n - 1, n])) ((n - 1) :: n :: 1 :: mid (n - 2)) A ∧
      (A : Multiset (Finset ℕ)) = made El (n - 2) ∅ + ({{n - 1}} + ((Icc 1 (n - 3)).val.map (fun x => seg x ∪ {n, n - 1}) +
        {{n - 1, n}})) := by
  obtain ⟨A1, p1, q1⟩ := (path_made El (n - 2) (by omega) [1] [n] ∅ (by simp)).1
  obtain ⟨A3, p3, q3⟩ := path_down (n - 2) (by omega) [n - 1, 1] [] n {n - 1} (by ext a; simp; tauto)
  have e : n - 2 + 1 = n - 1 := by omega
  rw [e] at p1
  have p2 : Path ([1] ++ (n - 1) :: (mid (n - 2) ++ [n])) ([n - 1, 1] ++ mid (n - 2) ++ n :: []) [{n - 1}] :=
    Path.single ⟨[], 1, n - 1, mid (n - 2) ++ [n], by simp, by simp, by simp⟩
  have p4 : Path ([n - 1, 1] ++ n :: (mid (n - 2) ++ [])) ((n - 1) :: n :: 1 :: mid (n - 2)) [{n - 1, n}] :=
    Path.single ⟨[n - 1], 1, n, mid (n - 2), by simp, by simp, by ext a; simp; tauto⟩
  refine ⟨A1 ++ ([{n - 1}] ++ (A3 ++ [{n - 1, n}])), ?_, ?_⟩
  · refine Path.append (l' := [1] ++ (n - 1) :: (mid (n - 2) ++ [n])) (by simpa using p1) ?_
    exact Path.append p2 (Path.append p3 p4)
  · rw [← Multiset.coe_add, ← Multiset.coe_add, ← Multiset.coe_add, q1, q3]
    rfl

end SymmVenn
