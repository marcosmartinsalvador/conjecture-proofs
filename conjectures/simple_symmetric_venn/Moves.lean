import conjectures.simple_symmetric_venn.Rule

/-! What happens to a list of gaps when the point moves on by one, and why the point stays the picked one. -/

open List

namespace SymmVenn

/-- The list `(Y | Q)` becomes `(Y' | Q')`. -/
def Moves (Y : ℕ) (Q : List ℕ) (Y' : ℕ) (Q' : List ℕ) : Prop :=
  (Q = [] ∧ Y' = Y ∧ Q' = []) ∨
  (∃ b R, Q = b :: R ∧ 4 ≤ b ∧ Y' = Y + 1 ∧ Q' = (b - 1) :: R) ∨
  (∃ k s R, Q = 3 :: (fours k ++ s :: R) ∧ 3 ≤ s ∧ Y' = Y + 1 ∧ Q' = fours k ++ (s + 2) :: R) ∨
  (∃ k s R, Q = 3 :: (fours k ++ s :: R) ∧ 5 ≤ s ∧ Y' = Y + 1 ∧ Q' = 4 :: (fours k ++ (s - 2) :: R)) ∨
  (∃ k, Q = 3 :: fours k ∧ Y' = Y + 3 ∧ Q' = fours k) ∨
  (∃ k, Q = 3 :: fours k ∧ 4 ≤ Y ∧ Y' = Y - 1 ∧ Q' = 4 :: fours k)

lemma fours_append_ne {k a : ℕ} {T U : List ℕ} (ha : a ≠ 3) : fours k ++ a :: T ≠ 3 :: U := by
  rcases k with _ | k
  · simp [ha]
  · simp [replicate_succ]

lemma fours_ne {k : ℕ} {U : List ℕ} : fours k ≠ 3 :: U := by
  rcases k with _ | k <;> simp [replicate_succ]

lemma sure_of_moves {Y Y' : ℕ} {Q Q' : List ℕ} (hodd : Odd (Y + Q.sum)) (h7 : Y + Q.sum ≠ 7)
    (h4 : ∃ a ∈ Q ++ [Y], 4 ≤ a) (hw : Win Y Q) (hm : Moves Y Q Y' Q') : Sure Y' Q' := by
  -- the largest gap comes before the point when the next gap is 3
  have hal : ∀ {U}, Q = 3 :: U → Allowed Y Q := by
    intro U hU
    rcases hw with ⟨y5, ⟨k, R, e, hR⟩ | ⟨k, R, e, hR⟩ | ⟨k, R, e, hR⟩⟩ | h
    · exact absurd (e.symm.trans hU) (fours_append_ne (by omega))
    · exact absurd (e.symm.trans hU) (fours_append_ne (by omega))
    · constructor
      · intro a ha
        rw [e] at ha
        simp only [mem_append, mem_replicate, mem_cons] at ha
        rcases ha with h | h | h | h | h
        · omega
        · omega
        · omega
        · omega
        · exact (hR a h).le
      · intro j R' e'
        rw [e, cons.injEq] at e'
        obtain ⟨-, -, e2⟩ := (append_cons_inj_of_notMem (x₁ := fours k) (z₁ := 3 :: R) (a₁ := Y) (a₂ := Y)
          (not_mem_fours (by omega)) (by rw [mem_cons, not_or]; exact ⟨by omega, hR.notMem⟩)).1 e'.2
        exact ⟨R, e2.symm⟩
    · exact h.1
  have hY4 : (∀ a ∈ Q, a ≤ Y) → 4 ≤ Y := by
    intro h
    obtain ⟨a, h1, h2⟩ := h4
    rw [mem_append, mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact h2.trans (h a h1)
    · omega
  rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨b, R, rfl, hb, rfl, rfl⟩ | ⟨k, s, R, e, hs, rfl, rfl⟩ | ⟨k, s, R, e, hs, rfl, rfl⟩ |
    ⟨k, e, rfl, rfl⟩ | ⟨k, e, hY, rfl, rfl⟩
  · exact Or.inr ⟨by simp [Lt], by simp⟩
  · -- the next gap is at least 4
    rcases hw with ⟨y5, ⟨k, R', e, hR⟩ | ⟨k, R', e, hR⟩ | ⟨k, R', e, hR⟩⟩ | ⟨⟨h1, -⟩, h2⟩
    · -- (C)
      rcases k with _ | k
      · simp only [replicate_zero, nil_append, cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine Or.inr ⟨?_, ?_⟩
        · intro a ha
          rw [mem_cons] at ha
          rcases ha with h | h
          · omega
          · have := hR a h; omega
        · rintro ⟨-, R', j, h, -⟩
          rw [cons.injEq] at h; omega
      · simp only [replicate_succ, cons_append, cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine Or.inr ⟨?_, ?_⟩
        · intro a ha
          simp only [mem_append, mem_replicate, mem_cons] at ha
          rcases ha with h | h | h | h
          · omega
          · omega
          · omega
          · have := hR a h; omega
        · rintro ⟨-, R1, j, h, hR1⟩
          rw [cons.injEq, Nat.add_sub_cancel] at h
          rw [Nat.add_sub_cancel] at hR1
          obtain ⟨-, -, e2⟩ := (append_cons_inj_of_notMem (x₁ := fours k) (z₁ := R') (a₁ := Y) (a₂ := Y)
            (not_mem_fours (by omega)) hR.notMem).1 h.2
          subst e2
          simp only [sum_append, sum_cons, sum_fours] at hodd
          obtain ⟨t, ht⟩ := hodd; omega
    · -- (B)
      rcases k with _ | k
      · simp only [replicate_zero, nil_append, cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        refine Or.inr ⟨?_, ?_⟩
        · intro a ha
          simp only [mem_cons] at ha
          rcases ha with h | h | h
          · omega
          · omega
          · have := hR a h; omega
        · rintro ⟨-, R', j, h, -⟩
          rw [cons.injEq] at h; omega
      · simp only [replicate_succ, cons_append, cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact Or.inl ⟨by omega, Or.inr (Or.inr ⟨k, R', rfl, fun a h => by have := hR a h; omega⟩)⟩
    · rw [cons.injEq] at e; omega
    · refine Or.inr ⟨?_, ?_⟩
      · intro a ha
        rw [mem_cons] at ha
        rcases ha with h | h
        · have := h1 b (by simp); omega
        · have := h1 a (by simp [h]); omega
      · rintro ⟨y6, R1, j, h, hR1⟩
        rw [cons.injEq, Nat.add_sub_cancel] at h
        rw [Nat.add_sub_cancel] at hR1
        have hb4 : b = 4 := by omega
        refine h2 (b :: R1) Y (fours j) (by rw [h.2]; simp) ⟨by omega, Or.inl ⟨j, b :: R1, rfl, ?_⟩⟩
        intro a ha
        rw [mem_cons] at ha
        rcases ha with h | h
        · omega
        · exact hR1 a h
  · -- 3, fours, s with s + 2
    obtain ⟨h1, h2⟩ := hal e
    have y4 := hY4 h1
    have hsY : s ≤ Y := h1 s (by rw [e]; simp)
    have hR : ∀ a ∈ R, a ≤ Y := fun a h => h1 a (by rw [e]; simp [h])
    rcases Nat.lt_or_ge (s + 1) Y with h | h
    · refine Or.inr ⟨?_, ?_⟩
      · intro a ha
        simp only [mem_append, mem_replicate, mem_cons] at ha
        rcases ha with h | h | h
        · omega
        · omega
        · have := hR a h; omega
      · rintro ⟨-, R1, j, h, -⟩
        exact fours_append_ne (by omega) h
    · rcases Nat.lt_or_ge s Y with h' | h'
      · refine Or.inl ⟨by omega, Or.inl ⟨k, R, ?_, fun a h => by have := hR a h; omega⟩⟩
        congr 2; omega
      · obtain rfl : s = Y := by omega
        obtain ⟨R', rfl⟩ := h2 k R e
        exact Or.inl ⟨by omega, Or.inr (Or.inl ⟨k, R', rfl, fun a h => by have := hR a (by simp [h]); omega⟩)⟩
  · obtain ⟨h1, h2⟩ := hal e
    have y4 := hY4 h1
    have hsY : s ≤ Y := h1 s (by rw [e]; simp)
    have hR : ∀ a ∈ R, a ≤ Y := fun a h => h1 a (by rw [e]; simp [h])
    refine Or.inr ⟨?_, ?_⟩
    · intro a ha
      simp only [mem_append, mem_replicate, mem_cons] at ha
      rcases ha with h | h | h | h
      · omega
      · omega
      · omega
      · have := hR a h; omega
    · rintro ⟨-, R1, j, h, -⟩
      rw [cons.injEq] at h; omega
  · have y4 := hY4 (hal e).1
    refine Or.inr ⟨?_, ?_⟩
    · intro a ha
      have := (mem_replicate.1 ha).2; omega
    · rintro ⟨-, R1, j, h, -⟩
      exact fours_ne h
  · obtain ⟨h1, h2⟩ := hal e
    subst e
    simp only [sum_cons, sum_fours] at hodd h7
    have y6 : 6 ≤ Y := by
      by_contra h
      have hY4 : Y = 4 := by obtain ⟨t, ht⟩ := hodd; omega
      subst hY4
      rcases k with _ | k
      · omega
      · obtain ⟨R', h⟩ := h2 0 (fours k) (by simp [replicate_succ])
        exact fours_ne h
    refine Or.inr ⟨?_, ?_⟩
    · intro a ha
      simp only [mem_replicate, mem_cons] at ha
      omega
    · rintro ⟨-, R1, j, h, -⟩
      rw [cons.injEq] at h; omega

end SymmVenn
