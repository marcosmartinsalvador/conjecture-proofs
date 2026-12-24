import conjectures.planar_layout_area.PayA
import conjectures.planar_layout_area.Near

/-! The steps that leave a set of cells, shared among its parts. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {L ζ U : ℝ}

/-- small rectangles have few wires -/
theorem X_small (hC : 0 ≤ C0) {T : Rct} (hT : T.x0 < T.x1 ∧ T.y0 < T.y1) (h : T.lg ≤ 30) : (P.X T.cells : ℝ) ≤ 124 * C0 := by
  obtain ⟨R, hR⟩ : ∃ R : Rct, R = ⟨T.x0 - 1, T.x1 + 1, T.y0 - 1, T.y1 + 1⟩ := ⟨_, rfl⟩
  have sub : T.cells ⊆ R.cells := by
    intro x hx
    have := Rct.mem_cells.1 hx
    rw [hR, Rct.mem_cells]; simp only; omega
  have h0 : ∑ x ∈ T.cells, xb P R x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    unfold xb
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro t ht ⟨a1, a2⟩
    apply a2
    have h1 : GridStep t.2.1 t.2.2 := P.step t.1 _ _ ht
    have := Rct.mem_cells.1 hx
    rw [a1] at h1
    rw [hR, Rct.mem_cells]; unfold GridStep at h1; simp only; omega
  have w1 : T.wd ≤ 30 := (le_max_left _ _).trans h
  have w2 : T.ht ≤ 30 := (le_max_right _ _).trans h
  have sm : ∀ (f : ℤ → ℝ) (a b : ℤ), a < b → (b : ℝ) - a ≤ 30 → (∀ y, f y ≤ 1) → C0 * (∑ y ∈ Finset.Ico a b, f y + 1) ≤ 31 * C0 := by
    intro f a b hab h1 h2
    have h3 : ∑ y ∈ Finset.Ico a b, f y ≤ 30 := by
      refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => h2 y).trans ?_
      rw [Int.card_Ico, nsmul_eq_mul, mul_one]
      have : (((b - a).toNat : ℤ) : ℝ) = (b - a : ℤ) := by rw [Int.toNat_of_nonneg (by omega)]
      push_cast at this
      rw [show ((b - a).toNat : ℝ) = b - a from this]; exact h1
    nlinarith
  have v : ∀ i, (P.vx i T.y0 T.y1 : ℝ) ≤ 31 * C0 := fun i => (P.ver i _ _ hT.2.le).trans (sm _ _ _ hT.2 w2 fun y => P.w1 _)
  have v' : ∀ i, (P.swap.vx i T.x0 T.x1 : ℝ) ≤ 31 * C0 := fun i => (P.swap.ver i _ _ hT.1.le).trans (sm _ _ _ hT.1 w1 fun y => P.swap.w1 _)
  have h1 := Xi_le (P := P) sub (Λ := 31 * C0) (by positivity) (fun _ => v _) (fun _ => v _) (fun _ => v' _) (fun _ => v' _)
  have h2 := Xi_X (P := P) (R := R) T.cells
  rw [h0] at h2
  push_cast at h2
  linarith

theorem sz_le {B : Finset Itm} {I : Itm} (h : I ∈ B) : I.sz P ≤ bN P B := Finset.single_le_sum (f := fun I : Itm => I.sz P) (fun I _ => I.sz_nonneg) h

theorem Xb_le {B : Finset Itm} {I : Itm} (h : I ∈ B) : (P.X I.cells : ℝ) + 1 ≤ bG P B :=
  Finset.single_le_sum (f := fun I : Itm => (P.X I.cells : ℝ) + 1) (fun I _ => by positivity) h

/-- the steps that leave `Z0` from `Z` -/
def xs (P : Pic G C0) (Z0 Z : Finset Cell) : ℕ := (P.St.filter fun t => t.2.1 ∈ Z ∧ t.2.2 ∉ Z0).card

theorem xs_self (Z : Finset Cell) : xs P Z Z = P.X Z := rfl

theorem xs_le {Z0 Z : Finset Cell} (h : Z ⊆ Z0) : xs P Z0 Z ≤ P.X Z :=
  Finset.card_le_card fun t ht => by
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨h1, h2, fun h4 => h3 (h h4)⟩

theorem xs_sum {ι : Type*} (Z0 : Finset Cell) (B : Finset ι) (f : ι → Finset Cell) (h : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (f i) (f j)) : ∑ i ∈ B, xs P Z0 (f i) = xs P Z0 (B.biUnion f) := by
  unfold xs
  rw [← Finset.card_biUnion]
  · congr 1
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, h1, h2, h3⟩; exact ⟨h1, ⟨i, hi, h2⟩, h3⟩
    · rintro ⟨h1, ⟨i, hi, h2⟩, h3⟩; exact ⟨i, hi, h1, h2, h3⟩
  · intro i hi j hj hne
    refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    exact Finset.disjoint_left.1 (h i hi j hj hne) (Finset.mem_filter.1 h1).2.1 (Finset.mem_filter.1 h2).2.1

theorem xs_xb (R : Rct) (Z : Finset Cell) : xs P R.cells Z = ∑ x ∈ Z, xb P R x := by
  unfold xs xb
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.1) (t := Z) fun t ht => (Finset.mem_filter.1 ht).2.1]
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
  · rintro ⟨h1, h4, h3⟩; exact ⟨⟨h1, by rw [h4]; exact hx, h3⟩, h4⟩

/-- **New wires.** Each part has at most the new wires more than its share. -/
theorem new_X [Fintype N] {J : Finset Itm} {I : Itm} (hJ : Bag P L ζ U J) (hc : J.biUnion Itm.cells = I.cells) (hI : I.cells.Nonempty) {w : ℝ} (h : bG P J ≤ P.X I.cells + 1 + w) :
    (P.X I.cells : ℝ) + 1 ≤ bG P J ∧ ∀ K ∈ J, (P.X K.cells : ℝ) ≤ xs P I.cells K.cells + w := by
  have ne : J.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    rw [← hc, Finset.biUnion_empty] at hI
    exact absurd hI Finset.not_nonempty_empty
  have c1 : (1 : ℝ) ≤ J.card := by exact_mod_cast ne.card_pos
  have e1 : bG P J = ∑ K ∈ J, (P.X K.cells : ℝ) + J.card := by unfold bG; rw [Finset.sum_add_distrib]; simp
  have e2 : (P.X I.cells : ℝ) ≤ ∑ K ∈ J, (P.X K.cells : ℝ) := by
    have := X_union (P := P) J Itm.cells
    rw [hc] at this; exact_mod_cast this
  refine ⟨by rw [e1]; linarith, fun K hK => ?_⟩
  have e3 : ∑ K ∈ J, (xs P I.cells K.cells : ℝ) = P.X I.cells := by
    have := xs_sum (P := P) I.cells J Itm.cells hJ.dj
    rw [hc, xs_self] at this; exact_mod_cast this
  have h1 : (P.X K.cells : ℝ) - xs P I.cells K.cells ≤ ∑ K ∈ J, ((P.X K.cells : ℝ) - xs P I.cells K.cells) := by
    refine Finset.single_le_sum (f := fun K : Itm => (P.X K.cells : ℝ) - xs P I.cells K.cells) (fun K hK => ?_) hK
    have : xs P I.cells K.cells ≤ P.X K.cells := xs_le (hc ▸ Finset.subset_biUnion_of_mem Itm.cells hK)
    have : (xs P I.cells K.cells : ℝ) ≤ P.X K.cells := by exact_mod_cast this
    linarith
  rw [Finset.sum_sub_distrib, e3] at h1
  rw [e1] at h
  linarith

end PlanarLayout
