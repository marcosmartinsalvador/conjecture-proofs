import conjectures.planar_layout_area.Zone

/-! Uneven squares pay: if small tasks cover a set of disjoint bad squares, then the potential falls. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

/-- the number of columns with a place in an interval -/
theorem cnt_up {l : ℝ} (hl : 0 < l) {x0 x1 : ℤ} (hx : x0 < x1) {α β : ℝ} (hab : α ≤ β) : (((Finset.Ico x0 x1).filter fun a => α ≤ ps l x0 x1 a ∧ ps l x0 x1 a < β).card : ℝ) ≤ (β - α) * (x1 - x0) / l + 1 := by
  obtain ⟨b0, b1, h1, h2⟩ := rows hl hx α β
  have e : ((Finset.Ico x0 x1).filter fun a => α ≤ ps l x0 x1 a ∧ ps l x0 x1 a < β) = Finset.Ico b0 b1 := by
    ext a; rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]; exact (h2 a).symm
  have h0 : (0 : ℝ) < x1 - x0 := by
    have : (x0 : ℝ) < x1 := by exact_mod_cast hx
    linarith
  rw [e, Int.card_Ico]
  have h3 : ((b1 - b0).toNat : ℝ) = b1 - b0 := by
    have : ((b1 - b0).toNat : ℤ) = b1 - b0 := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast this
  rw [h3]
  rcases h1.eq_or_lt with h | h
  · rw [h, sub_self]; have : 0 ≤ β - α := by linarith
    positivity
  · have a1 := ((h2 b0).1 ⟨le_rfl, h⟩).2.1
    have a2 := ((h2 (b1 - 1)).1 ⟨by omega, by omega⟩).2.2
    have a3 : ps l x0 x1 (b1 - 1) - ps l x0 x1 b0 = (b1 - 1 - b0) * (l / (x1 - x0)) := by unfold ps; push_cast; ring
    have a4 : ((b1 : ℝ) - 1 - b0) * (l / (x1 - x0)) ≤ β - α := by linarith
    rw [mul_div_assoc', div_le_iff₀ h0] at a4
    have : (b1 : ℝ) - 1 - b0 ≤ (β - α) * (x1 - x0) / l := by rw [le_div_iff₀ hl]; exact a4
    linarith

theorem cnt_lo {l : ℝ} (hl : 0 < l) {x0 x1 : ℤ} (hx : x0 < x1) {α β : ℝ} (h0 : 0 ≤ α) (hab : α ≤ β) (h1 : β ≤ l) : (β - α) * (x1 - x0) / l - 2 ≤ (((Finset.Ico x0 x1).filter fun a => α ≤ ps l x0 x1 a ∧ ps l x0 x1 a < β).card : ℝ) := by
  have a1 := cnt_up hl hx h0
  have a2 := cnt_up hl hx h1
  have a3 : (Finset.Ico x0 x1) ⊆ ((Finset.Ico x0 x1).filter fun a => 0 ≤ ps l x0 x1 a ∧ ps l x0 x1 a < α) ∪ (((Finset.Ico x0 x1).filter fun a => α ≤ ps l x0 x1 a ∧ ps l x0 x1 a < β) ∪ ((Finset.Ico x0 x1).filter fun a => β ≤ ps l x0 x1 a ∧ ps l x0 x1 a < l)) := by
    intro a ha
    have h2 := (ps_in hl hx).1 (Finset.mem_Ico.1 ha)
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    by_cases c1 : ps l x0 x1 a < α
    · exact Or.inl ⟨ha, h2.1, c1⟩
    · by_cases c2 : ps l x0 x1 a < β
      · exact Or.inr (Or.inl ⟨ha, not_lt.1 c1, c2⟩)
      · exact Or.inr (Or.inr ⟨ha, not_lt.1 c2, h2.2⟩)
  have a4 := (Finset.card_le_card a3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Int.card_Ico] at a4
  have h3 : ((x1 - x0).toNat : ℝ) = x1 - x0 := by
    have : ((x1 - x0).toNat : ℤ) = x1 - x0 := Int.toNat_of_nonneg (by linarith)
    exact_mod_cast this
  have a5 : ((x1 - x0).toNat : ℝ) ≤ ((Finset.Ico x0 x1).filter fun a => 0 ≤ ps l x0 x1 a ∧ ps l x0 x1 a < α).card + (((Finset.Ico x0 x1).filter fun a => α ≤ ps l x0 x1 a ∧ ps l x0 x1 a < β).card + ((Finset.Ico x0 x1).filter fun a => β ≤ ps l x0 x1 a ∧ ps l x0 x1 a < l).card) := by exact_mod_cast a4
  rw [h3] at a5
  have a6 : (β - α) * ((x1 : ℝ) - x0) / l = (x1 - x0) - (α - 0) * (x1 - x0) / l - (l - β) * (x1 - x0) / l := by field_simp; ring
  linarith

/-- the cells with a place in a window -/
def wn (R : Rct) (l : ℝ) (a b s : ℝ) : Finset Cell := R.cells.filter fun x => (a ≤ (pos R l x).1 ∧ (pos R l x).1 < a + s) ∧ b ≤ (pos R l x).2 ∧ (pos R l x).2 < b + s

theorem wn_card (R : Rct) (l a b s : ℝ) : (wn R l a b s).card = ((Finset.Ico R.x0 R.x1).filter fun c => a ≤ ps l R.x0 R.x1 c ∧ ps l R.x0 R.x1 c < a + s).card * ((Finset.Ico R.y0 R.y1).filter fun c => b ≤ ps l R.y0 R.y1 c ∧ ps l R.y0 R.y1 c < b + s).card := by
  rw [← Finset.card_product]
  congr 1
  ext x
  unfold wn pos Rct.cells
  simp only [Finset.mem_filter, Finset.mem_product]
  tauto

theorem wn_up {R : Rct} (hR : R.Ok) {l : ℝ} (hl : 0 < l) {a b s η : ℝ} (hs : 0 ≤ s) (hη : 0 ≤ η) (h1 : l ≤ η * s * R.wd) (h2 : l ≤ η * s * R.ht) : ((wn R l a b s).card : ℝ) ≤ (1 + η) ^ 2 * (s / l) ^ 2 * R.ar := by
  have hw := hR.wd_pos
  have hh := hR.ht_pos
  have a1 := cnt_up hl hR.hx (α := a) (β := a + s) (by linarith)
  have a2 := cnt_up hl hR.hy (α := b) (β := b + s) (by linarith)
  have b1 : (a + s - a) * ((R.x1 : ℝ) - R.x0) / l + 1 ≤ (1 + η) * (s / l) * R.wd := by
    have : 1 ≤ η * s * R.wd / l := by rw [le_div_iff₀ hl]; linarith
    have e : (1 + η) * (s / l) * R.wd = (a + s - a) * ((R.x1 : ℝ) - R.x0) / l + η * s * R.wd / l := by unfold Rct.wd; ring
    linarith
  have b2 : (b + s - b) * ((R.y1 : ℝ) - R.y0) / l + 1 ≤ (1 + η) * (s / l) * R.ht := by
    have : 1 ≤ η * s * R.ht / l := by rw [le_div_iff₀ hl]; linarith
    have e : (1 + η) * (s / l) * R.ht = (b + s - b) * ((R.y1 : ℝ) - R.y0) / l + η * s * R.ht / l := by unfold Rct.ht; ring
    linarith
  rw [wn_card]; push_cast
  calc _ ≤ ((1 + η) * (s / l) * R.wd) * ((1 + η) * (s / l) * R.ht) := mul_le_mul (a1.trans b1) (a2.trans b2) (Nat.cast_nonneg _) (by positivity)
    _ = _ := by unfold Rct.ar; ring

theorem wn_lo {R : Rct} (hR : R.Ok) {l : ℝ} (hl : 0 < l) {a b s η : ℝ} (hs : 0 ≤ s) (hη' : 2 * η ≤ 1) (h1 : l ≤ η * s * R.wd) (h2 : l ≤ η * s * R.ht) (ha : 0 ≤ a ∧ a + s ≤ l) (hb : 0 ≤ b ∧ b + s ≤ l) :
    (1 - 2 * η) ^ 2 * (s / l) ^ 2 * R.ar ≤ ((wn R l a b s).card : ℝ) := by
  have hw := hR.wd_pos
  have hh := hR.ht_pos
  have a1 := cnt_lo hl hR.hx ha.1 (β := a + s) (by linarith) ha.2
  have a2 := cnt_lo hl hR.hy hb.1 (β := b + s) (by linarith) hb.2
  have b1 : (1 - 2 * η) * (s / l) * R.wd ≤ (a + s - a) * ((R.x1 : ℝ) - R.x0) / l - 2 := by
    have : 1 ≤ η * s * R.wd / l := by rw [le_div_iff₀ hl]; linarith
    have e : (1 - 2 * η) * (s / l) * R.wd = (a + s - a) * ((R.x1 : ℝ) - R.x0) / l - 2 * (η * s * R.wd / l) := by unfold Rct.wd; ring
    linarith
  have b2 : (1 - 2 * η) * (s / l) * R.ht ≤ (b + s - b) * ((R.y1 : ℝ) - R.y0) / l - 2 := by
    have : 1 ≤ η * s * R.ht / l := by rw [le_div_iff₀ hl]; linarith
    have e : (1 - 2 * η) * (s / l) * R.ht = (b + s - b) * ((R.y1 : ℝ) - R.y0) / l - 2 * (η * s * R.ht / l) := by unfold Rct.ht; ring
    linarith
  have c1 : 0 ≤ 1 - 2 * η := by linarith
  rw [wn_card]; push_cast
  calc (1 - 2 * η) ^ 2 * (s / l) ^ 2 * R.ar = ((1 - 2 * η) * (s / l) * R.wd) * ((1 - 2 * η) * (s / l) * R.ht) := by unfold Rct.ar; ring
    _ ≤ _ := mul_le_mul (b1.trans a1) (b2.trans a2) (by positivity) (Nat.cast_nonneg _)

/-- a set with a wrong size: the relative sizes `r` are not near 1 -/
theorem dev {ι : Type*} {F : Finset ι} {A r : ι → ℝ} {q δ x : ℝ} (hA : ∀ i ∈ F, 0 ≤ A i) (hr : ∀ i ∈ F, 0 ≤ r i) (h0 : 0 < δ) (h1 : δ ≤ 1) (hq : 0 ≤ q) (h2 : ∑ i ∈ F, A i ≤ 2 * q) (hx : δ / 2 * q ≤ |∑ i ∈ F, A i * (1 - r i ^ 2)|) :
    δ ^ 2 / 100 * q ≤ ∑ i ∈ F, A i * (1 - r i) ^ 2 := by
  have key : ∀ i ∈ F, |A i * (1 - r i ^ 2)| ≤ δ / 8 * A i + (1 + 8 / δ) * (A i * (1 - r i) ^ 2) := by
    intro i hi
    have a0 := hA i hi
    have r0 := hr i hi
    have e : |1 - r i ^ 2| ≤ δ / 8 + (1 + 8 / δ) * (1 - r i) ^ 2 := by
      have e1 : 0 ≤ δ / 8 * (1 - 8 / δ * (1 - r i)) ^ 2 := by positivity
      have e2 : 0 ≤ δ / 8 * (1 + 8 / δ * (1 - r i)) ^ 2 := by positivity
      have e3 : δ / 8 * (1 - 8 / δ * (1 - r i)) ^ 2 = δ / 8 - 2 * (1 - r i) + 8 / δ * (1 - r i) ^ 2 := by field_simp; ring
      have e4 : δ / 8 * (1 + 8 / δ * (1 - r i)) ^ 2 = δ / 8 + 2 * (1 - r i) + 8 / δ * (1 - r i) ^ 2 := by field_simp; ring
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (1 - r i)]
    rw [abs_mul, abs_of_nonneg a0]
    calc A i * |1 - r i ^ 2| ≤ A i * (δ / 8 + (1 + 8 / δ) * (1 - r i) ^ 2) := mul_le_mul_of_nonneg_left e a0
      _ = _ := by ring
  have h3 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum key)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
  have h4 : δ / 8 * ∑ i ∈ F, A i ≤ δ / 8 * (2 * q) := mul_le_mul_of_nonneg_left h2 (by positivity)
  obtain ⟨V, hV⟩ : ∃ V, V = ∑ i ∈ F, A i * (1 - r i) ^ 2 := ⟨_, rfl⟩
  rw [← hV] at h3 ⊢
  have h5 : δ / 4 * q ≤ (1 + 8 / δ) * V := by linarith
  have h7 : δ * (δ / 4 * q) ≤ (δ + 8) * V := by
    have := mul_le_mul_of_nonneg_left h5 h0.le
    have e : δ * ((1 + 8 / δ) * V) = (δ + 8) * V := by field_simp
    linarith
  have V0 : 0 ≤ V := by rw [hV]; exact Finset.sum_nonneg fun i hi => mul_nonneg (hA i hi) (sq_nonneg _)
  nlinarith

end PlanarLayout
