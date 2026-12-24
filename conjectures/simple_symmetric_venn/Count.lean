import conjectures.simple_symmetric_venn.Grow

/-! The growing walk creates every set once, up to shifts. -/

open Finset

namespace SymmVenn

/-- `X` has at least two blocks, the first is `1, ..., y`, and it is the one asked for by `El`. -/
def IsCh (n : ℕ) (El : ℕ → Finset ℕ → Prop) (Y : ℕ) (X : Finset ℕ) : Prop :=
  ∃ x y P, 1 ≤ x ∧ x + 1 ≤ y ∧ y ≤ Y ∧ P ⊆ Icc (y + 2) (n - 1) ∧ El y P ∧ X = seg x ∪ insert (y + 1) P

section
variable {n : ℕ} {El : ℕ → Finset ℕ → Prop}
  (hb : ∀ y P, 2 ≤ y → y + 2 ≤ n - 1 → P ⊆ Icc (y + 3) (n - 1) → (El y P ↔ El y (insert (y + 2) P)))
  (ha : ∀ y P, 2 ≤ y → y + 2 ≤ n - 1 → P ⊆ Icc (y + 3) (n - 1) → El y P → El (y + 1) P)

lemma split_filter (Q : Finset ℕ) (Y : ℕ) : Q.filter (Y + 2 ≤ ·) = Q.filter (Y + 3 ≤ ·) ∨
    Q.filter (Y + 2 ≤ ·) = insert (Y + 2) (Q.filter (Y + 3 ≤ ·)) := by
  by_cases h : Y + 2 ∈ Q
  · right
    ext a; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : a = Y + 2
      · exact Or.inl h3
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨h, le_rfl⟩
      · exact ⟨h1, by omega⟩
  · left
    ext a; simp only [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have : a ≠ Y + 2 := by rintro rfl; exact h h1
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

include hb ha in
lemma climb {y : ℕ} {P : Finset ℕ} (hy : 2 ≤ y) (hP : P ⊆ Icc (y + 2) (n - 1)) (h : El y P) {Y : ℕ} (hY : y ≤ Y)
    (hn : Y + 1 ≤ n - 1) : El Y (P.filter (Y + 2 ≤ ·)) := by
  induction Y, hY using Nat.le_induction with
  | base =>
    have : P.filter (y + 2 ≤ ·) = P := by
      apply Finset.filter_true_of_mem
      intro a haP; exact (mem_Icc.1 (hP haP)).1
    rwa [this]
  | succ Y hY ih =>
    have h1 := ih (by omega)
    have h2 : P.filter (Y + 3 ≤ ·) ⊆ Icc (Y + 3) (n - 1) := by
      intro a haP
      rw [mem_filter] at haP
      exact mem_Icc.2 ⟨haP.2, (mem_Icc.1 (hP haP.1)).2⟩
    refine ha Y _ (by omega) (by omega) h2 ?_
    rcases split_filter P Y with h3 | h3
    · rwa [h3] at h1
    · rw [h3] at h1; exact (hb Y _ (by omega) (by omega) h2).2 h1

lemma IsCh.filter {Y : ℕ} {x y : ℕ} {P : Finset ℕ} (hx : x + 1 ≤ y) (hy : y ≤ Y) :
    (seg x ∪ insert (y + 1) P).filter (Y + 2 ≤ ·) = P.filter (Y + 2 ≤ ·) := by
  ext a; simp only [mem_filter, mem_union, mem_Icc, mem_insert]
  constructor
  · rintro ⟨h1 | h1 | h1, h2⟩
    · omega
    · omega
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨Or.inr (Or.inr h1), h2⟩

lemma mem_chain {y : ℕ} {P X : Finset ℕ} : X ∈ chain y P ↔ ∃ x, 1 ≤ x ∧ x + 1 ≤ y ∧ X = seg x ∪ insert (y + 1) P := by
  unfold chain
  simp only [Multiset.mem_map, Finset.mem_val, mem_Icc]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨x, h1, by omega, rfl⟩
  · rintro ⟨x, h1, h2, rfl⟩; exact ⟨x, ⟨h1, by omega⟩, rfl⟩

lemma nodup_chain {y : ℕ} {P : Finset ℕ} (hP : P ⊆ Icc (y + 2) (n - 1)) : (chain y P).Nodup := by
  refine Multiset.Nodup.map_on ?_ (Icc 1 (y - 1)).nodup
  have key : ∀ x ∈ (Icc 1 (y - 1)).val, ∀ x' ∈ (Icc 1 (y - 1)).val,
      seg x ∪ insert (y + 1) P = seg x' ∪ insert (y + 1) P → x' ≤ x := by
    intro x hx x' hx' h
    have hx := mem_Icc.1 (show x ∈ Icc _ _ from hx)
    have hx' := mem_Icc.1 (show x' ∈ Icc _ _ from hx')
    have h1 : x' ∈ seg x ∪ insert (y + 1) P := by
      rw [h]; exact mem_union_left _ (mem_Icc.2 ⟨hx'.1, le_rfl⟩)
    simp only [mem_union, mem_Icc, mem_insert] at h1
    rcases h1 with h1 | h1 | h1
    · exact h1.2
    · omega
    · have := mem_Icc.1 (hP h1); omega
  intro x hx x' hx' h
  exact le_antisymm (key x' hx' x hx h.symm) (key x hx x' hx' h)

include hb ha in
/-- What the walk creates. -/
lemma mem_made {Y : ℕ} (hY : Y + 1 ≤ n - 1) {P : Finset ℕ} (hP : P ⊆ Icc (Y + 2) (n - 1)) (hE : El Y P) :
    (made El Y P).Nodup ∧ ∀ X, X ∈ made El Y P ↔ IsCh n El Y X ∧ X.filter (Y + 2 ≤ ·) = P := by
  induction Y generalizing P with
  | zero =>
    refine ⟨by simp [made], fun X => ?_⟩
    simp only [made, Multiset.notMem_zero, false_iff, not_and]
    rintro ⟨x, y, P, h1, h2, h3, -⟩
    omega
  | succ Y ih =>
    have hP2 : Y + 2 ∉ P := fun h => by have := mem_Icc.1 (hP h); omega
    have hPs : P ⊆ Icc (Y + 2) (n - 1) := fun a h => by
      have := mem_Icc.1 (hP h); exact mem_Icc.2 ⟨by omega, this.2⟩
    have hPs' : insert (Y + 2) P ⊆ Icc (Y + 2) (n - 1) := by
      intro a h
      rcases mem_insert.1 h with rfl | h
      · exact mem_Icc.2 ⟨le_rfl, by omega⟩
      · exact hPs h
    have hcf : ∀ X ∈ chain (Y + 1) P, IsCh n El (Y + 1) X ∧ X.filter (Y + 1 + 2 ≤ ·) = P := by
      intro X hX
      obtain ⟨x, h1, h2, rfl⟩ := mem_chain.1 hX
      refine ⟨⟨x, Y + 1, P, h1, h2, le_rfl, hP, hE, rfl⟩, ?_⟩
      rw [IsCh.filter h2 le_rfl]
      apply Finset.filter_true_of_mem
      intro a haP; exact (mem_Icc.1 (hP haP)).1
    by_cases hs : 2 ≤ Y ∧ El Y P
    · have hE' : El Y (insert (Y + 2) P) := (hb Y P hs.1 (by omega) hP).1 hs.2
      obtain ⟨n1, m1⟩ := ih (by omega) hPs hs.2
      obtain ⟨n2, m2⟩ := ih (by omega) hPs' hE'
      rw [made, ite_eq_left hs]
      have d1 : ∀ X ∈ chain (Y + 1) P, ¬ IsCh n El Y X := by
        rintro X hX ⟨x', y', P', g1, g2, g3, g4, -, g5⟩
        obtain ⟨x, h1, h2, rfl⟩ := mem_chain.1 hX
        have e1 : y' + 1 ∈ seg x ∪ insert (Y + 1 + 1) P := by rw [g5]; simp
        have e2 : y' ∉ seg x ∪ insert (Y + 1 + 1) P := by
          rw [g5]
          simp only [mem_union, mem_Icc, mem_insert, not_or]
          refine ⟨by omega, by omega, fun h => ?_⟩
          have := mem_Icc.1 (g4 h); omega
        simp only [mem_union, mem_Icc, mem_insert, not_or] at e1 e2
        rcases e1 with e1 | e1 | e1
        · omega
        · omega
        · have := mem_Icc.1 (hP e1); omega
      constructor
      · rw [Multiset.nodup_add]
        refine ⟨nodup_chain hP, ?_, ?_⟩
        · rw [Multiset.nodup_add]
          refine ⟨n1, n2, ?_⟩
          rw [Multiset.disjoint_left]
          intro X h1 h2
          have e1 := ((m1 X).1 h1).2
          have e2 := ((m2 X).1 h2).2
          apply hP2
          rw [← e1, e2]; exact mem_insert_self _ _
        · rw [Multiset.disjoint_left]
          intro X h1 h2
          rw [Multiset.mem_add, m1, m2] at h2
          rcases h2 with h2 | h2 <;> exact d1 X h1 h2.1
      · intro X
        rw [Multiset.mem_add, Multiset.mem_add, m1, m2]
        constructor
        · rintro (h | ⟨⟨x, y, Q, g1, g2, g3, g4, g5, g6⟩, h⟩ | ⟨⟨x, y, Q, g1, g2, g3, g4, g5, g6⟩, h⟩)
          · exact hcf X h
          · refine ⟨⟨x, y, Q, g1, g2, by omega, g4, g5, g6⟩, ?_⟩
            rcases split_filter X Y with h3 | h3
            · rw [← h, h3]
            · rw [h] at h3; exact absurd (h3 ▸ mem_insert_self _ _) hP2
          · refine ⟨⟨x, y, Q, g1, g2, by omega, g4, g5, g6⟩, ?_⟩
            have : X.filter (Y + 1 + 2 ≤ ·) = (X.filter (Y + 2 ≤ ·)).filter (Y + 3 ≤ ·) := by
              ext a; simp only [mem_filter]
              constructor
              · rintro ⟨k1, k2⟩; exact ⟨⟨k1, by omega⟩, k2⟩
              · rintro ⟨⟨k1, -⟩, k2⟩; exact ⟨k1, k2⟩
            rw [this, h]
            ext a; simp only [mem_filter, mem_insert]
            constructor
            · rintro ⟨rfl | k1, k2⟩
              · omega
              · exact k1
            · intro k; exact ⟨Or.inr k, (mem_Icc.1 (hP k)).1⟩
        · rintro ⟨⟨x, y, Q, g1, g2, g3, g4, g5, g6⟩, h⟩
          rcases g3.eq_or_lt with g3 | g3
          · left
            subst g3
            rw [g6, IsCh.filter g2 le_rfl, Finset.filter_true_of_mem fun a haP => (mem_Icc.1 (g4 haP)).1] at h
            rw [← h]
            exact mem_chain.2 ⟨x, g1, g2, g6⟩
          · right
            have g7 : IsCh n El Y X := ⟨x, y, Q, g1, g2, by omega, g4, g5, g6⟩
            rcases split_filter X Y with h3 | h3
            · left; exact ⟨g7, by rw [h3]; exact h⟩
            · right; exact ⟨g7, by rw [h3]; congr 1⟩
    · rw [made, ite_eq_right hs, add_zero]
      refine ⟨nodup_chain hP, fun X => ⟨hcf X, ?_⟩⟩
      rintro ⟨⟨x, y, Q, g1, g2, g3, g4, g5, g6⟩, h⟩
      rcases g3.eq_or_lt with g3 | g3
      · subst g3
        rw [g6, IsCh.filter g2 le_rfl, Finset.filter_true_of_mem fun a haP => (mem_Icc.1 (g4 haP)).1] at h
        rw [← h]
        exact mem_chain.2 ⟨x, g1, g2, g6⟩
      · exfalso
        apply hs
        refine ⟨by omega, ?_⟩
        have k1 := climb hb ha (by omega) g4 g5 (Y := Y) (by omega) (by omega)
        have h' : Q.filter (Y + 3 ≤ ·) = P := by
          rw [← h, g6, IsCh.filter g2 (by omega)]
        rcases split_filter Q Y with h3 | h3
        · rwa [h3, h'] at k1
        · rw [h3, h'] at k1
          exact (hb Y P (by omega) (by omega) hP).2 k1

end

end SymmVenn
