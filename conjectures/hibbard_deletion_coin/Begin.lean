import conjectures.hibbard_deletion_coin.Count

/-! The first key after a place `z` that need not hold a key. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- What is known when the search from `p` has ended after `z` steps. -/
structure Leaf0 (p : ℤ) (b : Bool) (A' : Fin n → Finset (Fin M)) (z : ℕ) : Prop where
  one : 1 ≤ z
  lt : z < n * M
  ne : ∀ i, (A' i).Nonempty
  land : A' (slot n (p + sg b * z)) = {lev n M (p + sg b * z)}
  swept : ∀ y : ℕ, 1 ≤ y → y < z → lev n M (p + sg b * y) ∉ A' (slot n (p + sg b * y))

lemma begin_mono_aux (hn : 2 ≤ n) {p : ℤ} {b : Bool} {A0 : Fin n → Finset (Fin M)}
    {F G : (Fin n → Finset (Fin M)) → ℕ → ℝ}
    (h : ∀ A' z, Leaf0 p b A' z → F A' z ≤ G A' z) (k : ℕ) :
    ∀ (z : ℕ) (A : Fin n → Finset (Fin M)), z + k = n * M + 1 → 1 ≤ z →
      (∀ i, A i ⊆ A0 i) → (∀ i, (A i).Nonempty) →
      (∀ y : ℕ, 1 ≤ y → y < z → lev n M (p + sg b * y) ∉ A (slot n (p + sg b * y))) →
      srch p (sg b) k z A F ≤ srch p (sg b) k z A G := by
  have hNpos : 0 < n * M := Nat.mul_pos (Nat.pos_of_neZero n) (Nat.pos_of_neZero M)
  induction k with
  | zero =>
    intro z A hz h1 hs hne hsw
    exfalso
    obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ slot n p := by
      haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne _
    obtain ⟨a, ha⟩ := hne i
    obtain ⟨y, y1, y2, y3, y4⟩ := exists_step p b i a (fun h => hi h.1)
    have := hsw y y1 (by omega)
    rw [y3, y4] at this
    exact this ha
  | succ k ih =>
    intro z A hz h1 hs hne hsw
    rw [srch, srch]
    split_ifs with hq
    · have hz2 : z < n * M := by
        by_contra h2
        obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ slot n p := by
          haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
          exact exists_ne _
        obtain ⟨a, ha⟩ := hne i
        obtain ⟨y, y1, y2, y3, y4⟩ := exists_step p b i a (fun h => hi h.1)
        have := hsw y y1 (by omega)
        rw [y3, y4] at this
        exact this ha
      have hcard : 1 ≤ (A (slot n (p + sg b * z))).card := card_pos.2 ⟨_, hq⟩
      have hcard' : (1 : ℝ) ≤ (A (slot n (p + sg b * z))).card := by exact_mod_cast hcard
      refine add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_left (h _ _ ⟨h1, hz2, ?_, by simp, ?_⟩)
          (by positivity)
        · intro i
          by_cases hi : i = slot n (p + sg b * z)
          · subst hi; simp
          · simpa [hi] using hne i
        · intro y y1 y2
          by_cases hi : slot n (p + sg b * y) = slot n (p + sg b * z)
          · rw [hi, update_self, mem_singleton]
            intro h3
            exact hsw y y1 y2 (by rw [h3, hi]; exact hq)
          · rw [update_of_ne hi]; exact hsw y y1 y2
      · rcases hcard.eq_or_lt with hc | hc
        · rw [← hc]; simp
        · refine mul_le_mul_of_nonneg_left (ih _ _ (by omega) (by omega) ?_ ?_ ?_) ?_
          · intro i
            by_cases hi : i = slot n (p + sg b * z)
            · subst hi; simpa using (erase_subset _ _).trans (hs _)
            · simpa [hi] using hs i
          · intro i
            by_cases hi : i = slot n (p + sg b * z)
            · subst hi
              rw [update_self, ← card_pos, card_erase_of_mem hq]; omega
            · simpa [hi] using hne i
          · intro y y1 y2
            by_cases hy : y = z
            · subst hy; simp
            by_cases hi : slot n (p + sg b * y) = slot n (p + sg b * z)
            · rw [hi, update_self, mem_erase]
              rintro ⟨_, h3⟩
              exact hsw y y1 (by omega) (by rw [hi]; exact h3)
            · rw [update_of_ne hi]; exact hsw y y1 (by omega)
          · rw [sub_nonneg, div_le_one (by positivity)]; exact hcard'
    · refine ih _ _ (by omega) (by omega) hs hne ?_
      intro y y1 y2
      by_cases hy : y = z
      · subst hy; exact hq
      · exact hsw y y1 (by omega)

lemma begin_mono (hn : 2 ≤ n) {p : ℤ} {b : Bool} {A : Fin n → Finset (Fin M)}
    (hA : ∀ i, (A i).Nonempty) {F G : (Fin n → Finset (Fin M)) → ℕ → ℝ}
    (h : ∀ A' z, Leaf0 p b A' z → F A' z ≤ G A' z) : hopE p b A F ≤ hopE p b A G :=
  begin_mono_aux hn h _ _ _ (by omega) le_rfl (fun _ => subset_rfl) hA (by omega)

end Coin
