import conjectures.white_genus.RowOp

/-!
# The colouring that `Sys.rowOp` needs, from positions

In a row that is one cycle `f`, start at the symbol `y 0`; the symbols `y j`, `2 ≤ j ≤ δ + 1`,
sit at the positions `K j`. If each `K j` is even after one adds the number of smaller
positions `K i`, and no two of them are consecutive, then going round the row and colouring
the other symbols alternately gives the colouring asked for in `Sys.rowOp`.
-/

namespace WhiteGenus

open Function

/-- How many of the positions `K 2, …, K (δ + 1)` are smaller than `i`. -/
def dcnt (δ : ℕ) (K : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((Finset.range (δ + 2)).filter (fun j => 2 ≤ j ∧ K j < i)).card

theorem dcnt_succ_of_not (δ : ℕ) (K : ℕ → ℕ) (i : ℕ)
    (h : ∀ j, 2 ≤ j → j ≤ δ + 1 → K j ≠ i) : dcnt δ K (i + 1) = dcnt δ K i := by
  unfold dcnt
  congr 1
  apply Finset.filter_congr
  intro j hj
  rw [Finset.mem_range] at hj
  constructor
  · rintro ⟨h1, h2⟩; have := h j h1 (by omega); exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

theorem dcnt_succ (δ : ℕ) (K : ℕ → ℕ) (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ δ + 1)
    (h : ∀ i, 2 ≤ i → i ≤ δ + 1 → K i = K j → i = j) :
    dcnt δ K (K j + 1) = dcnt δ K (K j) + 1 := by
  unfold dcnt
  rw [← Finset.card_insert_of_notMem (s := (Finset.range (δ + 2)).filter
    (fun i => 2 ≤ i ∧ K i < K j)) (a := j) (by simp)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨h3, h4, h5⟩
    by_cases h6 : K i = K j
    · left; exact h i h4 (by omega) h6
    · right; exact ⟨h3, h4, by omega⟩
  · rintro (rfl | ⟨h3, h4, h5⟩)
    · exact ⟨by omega, h2, by omega⟩
    · exact ⟨h3, h4, by omega⟩

theorem dcnt_all (δ : ℕ) (K : ℕ → ℕ) (s : ℕ) (h : ∀ j, 2 ≤ j → j ≤ δ + 1 → K j < s) :
    dcnt δ K s = δ := by
  unfold dcnt
  have : (Finset.range (δ + 2)).filter (fun j => 2 ≤ j ∧ K j < s) = Finset.Ico 2 (δ + 2) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h j h1 (by omega)⟩
  rw [this, Nat.card_Ico]; omega

theorem dcnt_zero (δ : ℕ) (K : ℕ → ℕ) : dcnt δ K 0 = 0 := by
  unfold dcnt; simp

/-- Positions in a cycle. -/
theorem cyc_idx {σ : Type} [Fintype σ] (f : σ → σ) (hc : ∀ u v : σ, ∃ i : ℕ, f^[i] u = v)
    (y₀ : σ) : ∃ idx : σ → ℕ, (∀ v, idx v < Fintype.card σ ∧ f^[idx v] y₀ = v) ∧
      ∀ i, i < Fintype.card σ → idx (f^[i] y₀) = i := by
  classical
  have hpos : 0 < Fintype.card σ := Fintype.card_pos_iff.2 ⟨y₀⟩
  have hper := rop_period f hc y₀
  let φ : Fin (Fintype.card σ) → σ := fun i => f^[i.val] y₀
  have hsurj : Surjective φ := by
    intro v
    obtain ⟨i, hi⟩ := hc y₀ v
    refine ⟨⟨i % Fintype.card σ, Nat.mod_lt _ hpos⟩, ?_⟩
    show f^[i % Fintype.card σ] y₀ = v
    have hp : IsPeriodicPt f (Fintype.card σ) y₀ := hper
    rw [hp.iterate_mod_apply]; exact hi
  have hbij : Bijective φ := (Fintype.bijective_iff_surjective_and_card φ).2 ⟨hsurj, by simp⟩
  choose g hg using hsurj
  refine ⟨fun v => (g v).val, fun v => ⟨(g v).isLt, hg v⟩, fun i hi => ?_⟩
  have := hbij.1 (hg (φ ⟨i, hi⟩))
  exact congrArg Fin.val this

/-- **The colouring from positions.** -/
theorem row_colour {σ : Type} [Fintype σ] (f : σ → σ) (hc : ∀ u v : σ, ∃ i : ℕ, f^[i] u = v)
    (δ : ℕ) (hs : (Fintype.card σ + δ) % 2 = 0) (y : ℕ → σ) (K : ℕ → ℕ)
    (hK1 : ∀ j, 2 ≤ j → j ≤ δ + 1 → 0 < K j ∧ K j < Fintype.card σ ∧ f^[K j] (y 0) = y j)
    (hK2 : ∀ j, 2 ≤ j → j ≤ δ + 1 → (K j + dcnt δ K (K j)) % 2 = 0)
    (hK3 : ∀ j, 2 ≤ j → j ≤ δ + 1 → ∀ i, 2 ≤ i → i ≤ δ + 1 → K i ≠ K j + 1)
    (hK4 : ∀ j, 2 ≤ j → j ≤ δ + 1 → ∀ i, 2 ≤ i → i ≤ δ + 1 → K i = K j → i = j) :
    ∃ E : σ → Prop, E (y 0) ∧
    (∀ j, 2 ≤ j → j ≤ δ + 1 → ¬ E (y j)) ∧
    (∀ u, E u → ¬ E (f u) ∧ ∀ j, 2 ≤ j → j ≤ δ + 1 → f u ≠ y j) ∧
    (∀ u, ¬ E u → (∀ j, 2 ≤ j → j ≤ δ + 1 → u ≠ y j) →
      E (f u) ∨ ∃ j, 2 ≤ j ∧ j ≤ δ + 1 ∧ f u = y j) ∧
    (∀ j, 2 ≤ j → j ≤ δ + 1 → E (f (y j))) := by
  classical
  obtain ⟨idx, h1, h2⟩ := cyc_idx f hc (y 0)
  set s := Fintype.card σ with hsd
  have hpos : 0 < s := by have := (h1 (y 0)).1; omega
  have h0 : idx (y 0) = 0 := h2 0 hpos
  have hD : ∀ j, 2 ≤ j → j ≤ δ + 1 → idx (y j) = K j := by
    intro j hj hj'
    obtain ⟨-, h3, h4⟩ := hK1 j hj hj'
    rw [← h4]; exact h2 _ h3
  have hDv : ∀ v j, 2 ≤ j → j ≤ δ + 1 → idx v = K j → v = y j := by
    intro v j hj hj' h3
    rw [← (h1 v).2, h3]; exact (hK1 j hj hj').2.2
  have hn1 : ∀ v, idx v + 1 < s → idx (f v) = idx v + 1 := by
    intro v hv
    have := h2 (idx v + 1) hv
    rwa [iterate_succ_apply', (h1 v).2] at this
  have hn2 : ∀ v, idx v + 1 = s → f v = y 0 := by
    intro v hv
    have := rop_period f hc (y 0)
    rwa [← hsd, ← hv, iterate_succ_apply', (h1 v).2] at this
  have hall := dcnt_all δ K s (fun j h3 h4 => (hK1 j h3 h4).2.1)
  let E : σ → Prop := fun v => (∀ j, 2 ≤ j → j ≤ δ + 1 → K j ≠ idx v) ∧
    (idx v + dcnt δ K (idx v)) % 2 = 0
  have hE0 : E (y 0) := by
    refine ⟨fun j h3 h4 => ?_, ?_⟩
    · rw [h0]; have := (hK1 j h3 h4).1; omega
    · rw [h0, dcnt_zero]
  refine ⟨E, hE0, ?_, ?_, ?_, ?_⟩
  · intro j h3 h4 h5; exact h5.1 j h3 h4 (hD j h3 h4).symm
  · rintro u ⟨h3, h4⟩
    have h5 := dcnt_succ_of_not δ K (idx u) h3
    have hlt := (h1 u).1
    rcases Nat.lt_or_ge (idx u + 1) s with h6 | h6
    · have h7 := hn1 u h6
      constructor
      · rintro ⟨-, h8⟩; rw [h7, h5] at h8; omega
      · intro j hj hj' h8
        have h9 := hK2 j hj hj'
        have h10 := hD j hj hj'
        rw [← h8, h7] at h10
        rw [← h10, h5] at h9; omega
    · exfalso
      rw [show idx u + 1 = s by omega, hall] at h5
      omega
  · intro u h3 h4
    have h3' : ∀ j, 2 ≤ j → j ≤ δ + 1 → K j ≠ idx u :=
      fun j hj hj' h5 => h4 j hj hj' (hDv u j hj hj' h5.symm)
    have h5 := dcnt_succ_of_not δ K (idx u) h3'
    have h6 : (idx u + dcnt δ K (idx u)) % 2 ≠ 0 := fun h => h3 ⟨h3', h⟩
    have hlt := (h1 u).1
    rcases Nat.lt_or_ge (idx u + 1) s with h7 | h7
    · have h8 := hn1 u h7
      by_cases h9 : ∃ j, 2 ≤ j ∧ j ≤ δ + 1 ∧ K j = idx u + 1
      · obtain ⟨j, hj, hj', h9⟩ := h9
        right; exact ⟨j, hj, hj', hDv _ j hj hj' (by rw [h8, h9])⟩
      · left
        refine ⟨fun j hj hj' h10 => h9 ⟨j, hj, hj', by rw [h10, h8]⟩, ?_⟩
        rw [h8, h5]; omega
    · left; rw [hn2 u (by omega)]; exact hE0
  · intro j hj hj'
    have h3 := hD j hj hj'
    have hlt := (h1 (y j)).1
    have h5 := dcnt_succ δ K j hj hj' (hK4 j hj hj')
    have h6 := hK2 j hj hj'
    rcases Nat.lt_or_ge (idx (y j) + 1) s with h7 | h7
    · have h8 := hn1 (y j) h7
      rw [h3] at h8
      refine ⟨fun i hi hi' h9 => hK3 j hj hj' i hi hi' (by rw [h9, h8]), ?_⟩
      rw [h8, h5]; omega
    · rw [hn2 _ (by omega)]; exact hE0

end WhiteGenus
