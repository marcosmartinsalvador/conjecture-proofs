import conjectures.hibbard_deletion_coin.Unif2

/-! A key that is far from a walker has little influence on its mean later place. -/

namespace Coin

open Finset Function

section
variable {n M : ℕ} [NeZero n] [NeZero M]

lemma D_univ_le {S S' : Finset (Fin n)} {j : Fin n} (A : Fin n → Finset (Fin M))
    (h : ∀ i ∈ S, i ≠ j → i ∈ S') : D S' (update A j univ) ≤ D S A := by
  have h1 : D S' (update A j univ) = ∑ i ∈ (S')ᶜ.erase j, cj A i := by
    unfold D
    by_cases hm : j ∈ (S')ᶜ
    · rw [← add_sum_erase _ _ hm, cj_univ, zero_add]
      exact sum_congr rfl fun k hk => cj_update_ne A _ (ne_of_mem_erase hk)
    · rw [erase_eq_of_notMem hm]
      exact sum_congr rfl fun k hk => cj_update_ne A _ fun h' => hm (h' ▸ hk)
  rw [h1]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => cj_nonneg A i
  intro i hi
  rw [mem_erase, mem_compl] at hi
  rw [mem_compl]
  exact fun h2 => hi.2 (h i h2 hi.1)

lemma srch_mono' (p e : ℤ) {F G : (Fin n → Finset (Fin M)) → ℕ → ℝ} (z0 : ℕ)
    (h : ∀ A w, z0 ≤ w → F A w ≤ G A w) (k : ℕ) :
    ∀ (z : ℕ) (A : Fin n → Finset (Fin M)), z0 ≤ z → srch p e k z A F ≤ srch p e k z A G := by
  induction k with
  | zero => intro z A hz; exact h A z hz
  | succ k ih =>
    intro z A hz
    rw [srch, srch]
    split_ifs with hq
    · have hc : (1 : ℝ) ≤ (A (slot n (p + e * z))).card := by exact_mod_cast card_pos.2 ⟨_, hq⟩
      have h1 : 1 / ((A (slot n (p + e * z))).card : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hc
      refine add_le_add (mul_le_mul_of_nonneg_left (h _ _ hz) (by positivity))
        (mul_le_mul_of_nonneg_left (ih _ _ (by omega)) (by linarith))
    · exact ih _ _ (by omega)

/-- Two searches that see the same until `z0`. -/
lemma srch_pair (p e : ℤ) (u : Fin n) (Y Y' : Finset (Fin M)) (z0 : ℕ) (c0 : ℝ)
    {F1 F2 G1 G2 : (Fin n → Finset (Fin M)) → ℕ → ℝ}
    (hu : ∀ w : ℕ, w < z0 → slot n (p + e * w) = u →
      lev n M (p + e * w) ∉ Y ∧ lev n M (p + e * w) ∉ Y')
    (h2 : ∀ A w, w < z0 → slot n (p + e * w) ≠ u →
      F1 (update A u Y) w ≤ F2 (update A u Y') w + G1 (update A u Y) w)
    (h3 : ∀ A w, z0 ≤ w → F1 A w ≤ c0 + G1 A w) (h3' : ∀ A w, z0 ≤ w → c0 ≤ F2 A w + G2 A w)
    (h4 : ∀ A w, 0 ≤ G2 A w) (k : ℕ) :
    ∀ (z : ℕ) (A : Fin n → Finset (Fin M)), z0 ≤ z + k →
      srch p e k z (update A u Y) F1 ≤ srch p e k z (update A u Y') F2 +
        (srch p e k z (update A u Y) G1 + srch p e k z (update A u Y') G2) := by
  have hG : ∀ k z (A : Fin n → Finset (Fin M)), 0 ≤ srch p e k z A G2 := by
    intro k z A
    have := srch_mono' p e (F := fun _ _ => (0 : ℝ)) (G := G2) 0 (fun A w _ => h4 A w) k z A
      (by omega)
    rwa [srch_const] at this
  have far : ∀ k z (A : Fin n → Finset (Fin M)), z0 ≤ z →
      srch p e k z (update A u Y) F1 ≤ srch p e k z (update A u Y') F2 +
        (srch p e k z (update A u Y) G1 + srch p e k z (update A u Y') G2) := by
    intro k z A hz
    have a1 := srch_mono' p e (F := F1) (G := fun A w => (fun _ _ => c0) A w + G1 A w) z0
      (fun A w hw => h3 A w hw) k z (update A u Y) hz
    have a2 := srch_mono' p e (F := fun _ _ => c0) (G := fun A w => F2 A w + G2 A w) z0
      (fun A w hw => h3' A w hw) k z (update A u Y') hz
    rw [srch_add, srch_const] at a1
    rw [srch_add, srch_const] at a2
    linarith
  induction k with
  | zero => intro z A hz; exact far 0 z A (by omega)
  | succ k ih =>
    intro z A hz
    by_cases hz0 : z0 ≤ z
    · exact far _ z A hz0
    push Not at hz0
    rw [srch, srch, srch, srch]
    by_cases hs : slot n (p + e * z) = u
    · obtain ⟨b1, b2⟩ := hu z hz0 hs
      rw [if_neg (by rw [hs, update_self]; exact b1), if_neg (by rw [hs, update_self]; exact b2),
        if_neg (by rw [hs, update_self]; exact b1), if_neg (by rw [hs, update_self]; exact b2)]
      exact ih _ _ (by omega)
    · simp only [update_of_ne hs]
      by_cases hq : lev n M (p + e * z) ∈ A (slot n (p + e * z))
      · simp only [if_pos hq]
        have hc : (1 : ℝ) ≤ (A (slot n (p + e * z))).card := by exact_mod_cast card_pos.2 ⟨_, hq⟩
        have h1 : 1 / ((A (slot n (p + e * z))).card : ℝ) ≤ 1 := by
          rw [div_le_one (by linarith)]; exact hc
        have h0 : 0 ≤ 1 / ((A (slot n (p + e * z))).card : ℝ) := by positivity
        set θ := 1 / ((A (slot n (p + e * z))).card : ℝ)
        have c1 := h2 (update A (slot n (p + e * z)) {lev n M (p + e * z)}) z hz0 hs
        have c2 := ih (z + 1) (update A (slot n (p + e * z))
          ((A (slot n (p + e * z))).erase (lev n M (p + e * z)))) (by omega)
        have c3 := h4 (update (update A (slot n (p + e * z)) {lev n M (p + e * z)}) u Y') z
        simp only [update_comm hs] at c1 c2 c3 ⊢
        have d1 := mul_le_mul_of_nonneg_left c1 h0
        have d2 := mul_le_mul_of_nonneg_left c2 (sub_nonneg.2 h1)
        have d3 := mul_nonneg h0 c3
        linarith
      · simp only [if_neg hq]
        exact ih _ _ (by omega)

/-- All places in slot `u` with a level in `Y` are far from `x`. -/
def FarS (L : ℝ) (x : ℤ) (u : Fin n) (Y : Finset (Fin M)) : Prop :=
  ∀ q : ℤ, slot n q = u → lev n M q ∈ Y → L * M ≤ |(q : ℝ) - x|

/-- A leaf of one search is a leaf of the other. -/
lemma Leaf.swap {p : ℤ} {b : Bool} {A A' : Fin n → Finset (Fin M)} {z : ℕ} {u : Fin n}
    {Y Y' : Finset (Fin M)} (h : Leaf p b (update A u Y) (update A' u Y) z) (hY' : Y'.Nonempty)
    (hu : slot n (p + sg b * z) ≠ u)
    (hs : ∀ y : ℕ, 1 ≤ y → y < z → slot n (p + sg b * y) = u → lev n M (p + sg b * y) ∉ Y') :
    Leaf p b (update A u Y') (update A' u Y') z where
  one := h.one
  lt := h.lt
  sub i := by
    by_cases hi : i = u
    · subst hi; simp
    · have := h.sub i
      rwa [update_of_ne hi, update_of_ne hi] at this ⊢
  ne i := by
    by_cases hi : i = u
    · subst hi; simpa using hY'
    · have := h.ne i
      rwa [update_of_ne hi] at this ⊢
  own := h.own
  land := by
    have := h.land
    rwa [update_of_ne hu] at this ⊢
  mem := by
    have := h.mem
    rwa [update_of_ne hu] at this ⊢
  swept y h1 h2 := by
    by_cases hi : slot n (p + sg b * y) = u
    · rw [hi, update_self]; exact hs y h1 h2 hi
    · have := h.swept y h1 h2
      rwa [update_of_ne hi] at this ⊢

end

end Coin
