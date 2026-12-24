import conjectures.hibbard_deletion_coin.Far3

/-! During a hop only the places that were passed are ruled out. -/

namespace Coin

open Finset Function

variable {n M : ℕ} [NeZero n] [NeZero M]

/-- What is known after a hop, with nothing more than that ruled out. -/
structure Leaf' (p : ℤ) (b : Bool) (A A' : Fin n → Finset (Fin M)) (z : ℕ) : Prop extends
    Leaf p b A A' z where
  keep : ∀ i ≠ slot n (p + sg b * z), ∀ l ∈ A i, l ∉ A' i → ∃ y : ℕ, 1 ≤ y ∧ y < z ∧
    slot n (p + sg b * y) = i ∧ lev n M (p + sg b * y) = l

lemma srch_mono_keep (hn : 2 ≤ n) {p : ℤ} {b : Bool} {A0 : Fin n → Finset (Fin M)}
    (h0 : A0 (slot n p) = {lev n M p}) {F G : (Fin n → Finset (Fin M)) → ℕ → ℝ}
    (h : ∀ A' z, Leaf' p b A0 A' z → F A' z ≤ G A' z) (k : ℕ) :
    ∀ (z : ℕ) (A : Fin n → Finset (Fin M)), z + k = n * M + 1 → 1 ≤ z →
      (∀ i, A i ⊆ A0 i) → (∀ i, (A i).Nonempty) →
      (∀ y : ℕ, 1 ≤ y → y < z → lev n M (p + sg b * y) ∉ A (slot n (p + sg b * y))) →
      (∀ i, ∀ l ∈ A0 i, l ∉ A i → ∃ y : ℕ, 1 ≤ y ∧ y < z ∧ slot n (p + sg b * y) = i ∧
        lev n M (p + sg b * y) = l) →
      srch p (sg b) k z A F ≤ srch p (sg b) k z A G := by
  have hNpos : 0 < n * M := Nat.mul_pos (Nat.pos_of_neZero n) (Nat.pos_of_neZero M)
  induction k with
  | zero =>
    intro z A hz h1 hs hne hsw hkp
    exfalso
    have h2 := hsw (n * M) hNpos (by omega)
    have h3 : p + sg b * ((n * M : ℕ) : ℤ) = p + n * M * sg b := by push_cast; ring
    rw [h3, slot_add_mul, lev_add_mul, sub_singleton (hs _) h0 (hne _)] at h2
    simp at h2
  | succ k ih =>
    intro z A hz h1 hs hne hsw hkp
    rw [srch, srch]
    split_ifs with hq
    · have hown : slot n (p + sg b * z) ≠ slot n p := by
        intro h2
        have h3 := hs _ hq
        rw [h2, h0, mem_singleton] at h3
        have h4 := dvd_of_slot_lev h2 h3
        have h5 : p + sg b * z - p = sg b * z := by ring
        rw [h5] at h4
        have h6 := Nat.le_of_dvd (by omega) (dvd_step h4)
        have h7 : z = n * M := by omega
        obtain ⟨i, hi⟩ : ∃ i : Fin n, i ≠ slot n p := by
          haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
          exact exists_ne _
        obtain ⟨a, ha⟩ := hne i
        obtain ⟨y, y1, y2, y3, y4⟩ := exists_step p b i a (fun h => hi h.1)
        have := hsw y y1 (by omega)
        rw [y3, y4] at this
        exact this ha
      have hz2 : z < n * M := by
        by_contra h2
        have h7 : z = n * M := by omega
        apply hown
        have h3 : p + sg b * (z : ℤ) = p + n * M * sg b := by rw [h7]; push_cast; ring
        rw [h3, slot_add_mul]
      have hcard : 1 ≤ (A (slot n (p + sg b * z))).card := card_pos.2 ⟨_, hq⟩
      have hcard' : (1 : ℝ) ≤ (A (slot n (p + sg b * z))).card := by exact_mod_cast hcard
      refine add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_left (h _ _ ⟨⟨h1, hz2, ?_, ?_, hown, by simp, hs _ hq, ?_⟩, ?_⟩)
          (by positivity)
        · intro i
          by_cases hi : i = slot n (p + sg b * z)
          · subst hi; simpa using hs _ hq
          · simpa [hi] using hs i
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
        · intro i hi l hl hl'
          rw [update_of_ne hi] at hl'
          exact hkp i l hl hl'
      · rcases hcard.eq_or_lt with hc | hc
        · rw [← hc]; simp
        · refine mul_le_mul_of_nonneg_left (ih _ _ (by omega) (by omega) ?_ ?_ ?_ ?_) ?_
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
          · intro i l hl hl'
            by_cases hi : i = slot n (p + sg b * z)
            · subst hi
              rw [update_self, mem_erase, not_and'] at hl'
              by_cases hl2 : l ∈ A (slot n (p + sg b * z))
              · exact ⟨z, h1, by omega, rfl, (not_not.1 (hl' hl2)).symm⟩
              · obtain ⟨y, y1, y2, y3⟩ := hkp _ l hl hl2
                exact ⟨y, y1, by omega, y3⟩
            · rw [update_of_ne hi] at hl'
              obtain ⟨y, y1, y2, y3⟩ := hkp i l hl hl'
              exact ⟨y, y1, by omega, y3⟩
          · rw [sub_nonneg, div_le_one (by positivity)]; exact hcard'
    · refine ih _ _ (by omega) (by omega) hs hne ?_ fun i l hl hl' => by
        obtain ⟨y, y1, y2, y3⟩ := hkp i l hl hl'
        exact ⟨y, y1, by omega, y3⟩
      intro y y1 y2
      by_cases hy : y = z
      · subst hy; exact hq
      · exact hsw y y1 (by omega)

/-- To compare two averages over a hop, compare them for every end of the hop. -/
lemma hopE_mono' (hn : 2 ≤ n) {p : ℤ} {b : Bool} {A : Fin n → Finset (Fin M)}
    (hA : ∀ i, (A i).Nonempty) (h0 : A (slot n p) = {lev n M p})
    {F G : (Fin n → Finset (Fin M)) → ℕ → ℝ}
    (h : ∀ A' z, Leaf' p b A A' z → F A' z ≤ G A' z) : hopE p b A F ≤ hopE p b A G :=
  srch_mono_keep hn h0 h _ _ _ (by omega) le_rfl (fun _ => subset_rfl) hA (by omega)
    fun _ _ h1 h2 => absurd h1 h2

/-- The places that were ruled out in all slots. -/
lemma Leaf'.sum_card {p : ℤ} {b : Bool} {A A' : Fin n → Finset (Fin M)} {z : ℕ}
    (h : Leaf' p b A A' z) :
    ∑ i ∈ univ.erase (slot n (p + sg b * z)), (A i \ A' i).card ≤ z := by
  classical
  rw [← card_sigma]
  have h1 : ((univ.erase (slot n (p + sg b * z))).sigma fun i => A i \ A' i) ⊆
      (range z).image fun y : ℕ => (⟨slot n (p + sg b * y), lev n M (p + sg b * y)⟩ :
        (_ : Fin n) × Fin M) := by
    rintro ⟨i, l⟩ hi
    rw [mem_sigma, mem_erase, mem_sdiff] at hi
    obtain ⟨y, -, y2, y3, y4⟩ := h.keep i hi.1.1 l hi.2.1 hi.2.2
    exact mem_image.2 ⟨y, mem_range.2 y2, by rw [y3, y4]⟩
  exact (card_le_card h1).trans (card_image_le.trans (card_range z).le)

/-- The places that were ruled out in one slot. -/
lemma Leaf'.card_le {p : ℤ} {b : Bool} {A A' : Fin n → Finset (Fin M)} {z : ℕ}
    (h : Leaf' p b A A' z) {i : Fin n} (hi : i ≠ slot n (p + sg b * z)) :
    (A i \ A' i).card ≤ z / n + 1 := by
  classical
  have h1 : A i \ A' i ⊆ ((range z).filter fun y : ℕ => slot n (p + sg b * y) = i).image
      fun y : ℕ => lev n M (p + sg b * y) := by
    intro l hl
    rw [mem_sdiff] at hl
    obtain ⟨y, -, y2, y3, y4⟩ := h.keep i hi l hl.1 hl.2
    exact mem_image.2 ⟨y, mem_filter.2 ⟨mem_range.2 y2, y3⟩, y4⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  rw [← card_range (z / n + 1)]
  refine card_le_card_of_injOn (fun y => y / n) ?_ ?_
  · intro y hy
    rw [mem_coe, mem_filter, mem_range] at hy
    rw [mem_coe, mem_range]
    have := Nat.div_le_div_right (c := n) hy.1.le
    exact Nat.lt_succ_of_le this
  · intro y hy y' hy' he
    rw [mem_coe, mem_filter] at hy hy'
    have h2 : slot n (p + sg b * y) = slot n (p + sg b * y') := by rw [hy.2, hy'.2]
    rw [slot_eq_iff] at h2
    have h3 : p + sg b * y - (p + sg b * y') = sg b * ((y : ℤ) - y') := by ring
    rw [h3] at h2
    have h4 : (n : ℤ) ∣ (y : ℤ) - y' := by
      cases b
      · rw [dvd_sub_comm]; simpa [sg] using h2
      · simpa [sg] using h2
    have h5 : (y : ℤ) % n = y' % n :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h4)
    have h6 : y % n = y' % n := by exact_mod_cast h5
    have he' : y / n = y' / n := he
    rw [← Nat.div_add_mod y n, ← Nat.div_add_mod y' n, h6, he']

end Coin
