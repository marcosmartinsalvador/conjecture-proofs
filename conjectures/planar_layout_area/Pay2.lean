import conjectures.planar_layout_area.Pay
import conjectures.planar_layout_area.Pot
import conjectures.planar_layout_area.Fine

/-! Tasks that meet a bad square, and what they pay. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l η : ℝ} {F : Finset Rct} {U : Dq}

/-- the tasks that meet a square, and the tasks inside -/
def mt (R : Rct) (l : ℝ) (F : Finset Rct) (U : Dq) : Finset Rct := F.filter fun S => ∃ x ∈ S.cells, U.Mem l (pos R l x)
def ii (R : Rct) (l : ℝ) (F : Finset Rct) (U : Dq) : Finset Rct := F.filter fun S => ∀ x ∈ S.cells, U.Mem l (pos R l x)

/-- the tasks near a square are small -/
structure Sml (R : Rct) (l η : ℝ) (F : Finset Rct) (U : Dq) : Prop where
  ins : U.Ins
  hw : l ≤ η * U.sd l * R.wd
  hh : l ≤ η * U.sd l * R.ht
  w : ∀ S ∈ mt R l F U, S.wd * l ≤ η * U.sd l * R.wd
  h : ∀ S ∈ mt R l F U, S.ht * l ≤ η * U.sd l * R.ht

theorem ps_near {l : ℝ} (hl : 0 < l) {x0 x1 : ℤ} (hx : (x0 : ℝ) < x1) {a b u v : ℤ} {t : ℝ} (ha : u ≤ a ∧ a < v) (hb : u ≤ b ∧ b < v) (h : ((v : ℝ) - u) * l ≤ t * (x1 - x0)) : ps l x0 x1 a < ps l x0 x1 b + t := by
  have h0 : 0 < (x1 : ℝ) - x0 := by linarith
  have e : ps l x0 x1 a - ps l x0 x1 b = ((a : ℝ) - b) * l / (x1 - x0) := by unfold ps; field_simp; ring
  have h1 : ((a : ℝ) - b) * l / (x1 - x0) < t := by
    rw [div_lt_iff₀ h0]
    refine lt_of_lt_of_le ?_ h
    have : (a : ℝ) - b < v - u := by
      have h2 : a - b < v - u := by omega
      exact_mod_cast h2
    nlinarith
  linarith

/-- cells of a task near a square are near each other -/
theorem Sml.near (D : Sml R l η F U) (hR : R.Ok) (hl : 0 < l) {S : Rct} (hS : S ∈ mt R l F U) {x y : Cell} (hx : x ∈ S.cells) (hy : y ∈ S.cells) :
    (pos R l x).1 < (pos R l y).1 + η * U.sd l ∧ (pos R l x).2 < (pos R l y).2 + η * U.sd l := by
  have h1 := Rct.mem_cells.1 hx
  have h2 := Rct.mem_cells.1 hy
  have hx0 : (R.x0 : ℝ) < R.x1 := by exact_mod_cast hR.hx
  have hy0 : (R.y0 : ℝ) < R.y1 := by exact_mod_cast hR.hy
  exact ⟨ps_near hl hx0 h1.1 h2.1 (D.w S hS), ps_near hl hy0 h1.2 h2.2 (D.h S hS)⟩

theorem part_card {Z : Finset Cell} (hF : Part Z F) {F' : Finset Rct} (h : F' ⊆ F) : ((F'.biUnion Rct.cells).card : ℝ) = ∑ S ∈ F', S.ar := by
  rw [Finset.card_biUnion fun S hS S' hS' hne => hF.dj S (h hS) S' (h hS') hne]
  push_cast
  exact Finset.sum_congr rfl fun S hS => Rct.card_cells' (hF.ne S (h hS))

theorem part_sum {Z : Finset Cell} (hF : Part Z F) {F' : Finset Rct} (h : F' ⊆ F) (f : Cell → ℝ) : ∑ x ∈ F'.biUnion Rct.cells, f x = ∑ S ∈ F', ∑ x ∈ S.cells, f x :=
  Finset.sum_biUnion fun S hS S' hS' hne => hF.dj S (h hS) S' (h hS') hne

theorem mt_sub : mt R l F U ⊆ F := Finset.filter_subset _ _
theorem ii_sub (hF : Part R.cells F) : ii R l F U ⊆ mt R l F U := by
  intro S hS
  have := Finset.mem_filter.1 hS
  have h := Rct.ne_cells (hF.ne S this.1)
  exact Finset.mem_filter.2 ⟨this.1, _, h, this.2 _ h⟩

theorem find (hF : Part R.cells F) {x : Cell} (hx : x ∈ R.cells) : ∃ S ∈ F, x ∈ S.cells := by
  rw [← hF.un] at hx; exact Finset.mem_biUnion.1 hx

theorem nc_mt (hF : Part R.cells F) : nc R l U ⊆ (mt R l F U).biUnion Rct.cells := by
  intro x hx
  have h := Finset.mem_filter.1 hx
  obtain ⟨S, hS, h1⟩ := find hF h.1
  exact Finset.mem_biUnion.2 ⟨S, Finset.mem_filter.2 ⟨hS, x, h1, h.2⟩, h1⟩

theorem ii_nc (hF : Part R.cells F) : (ii R l F U).biUnion Rct.cells ⊆ nc R l U := by
  intro x hx
  obtain ⟨S, hS, h1⟩ := Finset.mem_biUnion.1 hx
  have h := Finset.mem_filter.1 hS
  exact Finset.mem_filter.2 ⟨hF.sub h.1 h1, h.2 x h1⟩

theorem mt_sum (hF : Part R.cells F) {f : Cell → ℝ} (h0 : ∀ x, 0 ≤ f x) : ∑ x ∈ nc R l U, f x ≤ ∑ S ∈ mt R l F U, ∑ x ∈ S.cells, f x := by
  rw [← part_sum hF mt_sub]; exact Finset.sum_le_sum_of_subset_of_nonneg (nc_mt hF) fun x _ _ => h0 x
theorem ii_sum (hF : Part R.cells F) {f : Cell → ℝ} (h0 : ∀ x, 0 ≤ f x) : ∑ S ∈ ii R l F U, ∑ x ∈ S.cells, f x ≤ ∑ x ∈ nc R l U, f x := by
  rw [← part_sum hF ((ii_sub hF).trans mt_sub)]; exact Finset.sum_le_sum_of_subset_of_nonneg (ii_nc hF) fun x _ _ => h0 x

theorem Sml.up (D : Sml R l η F U) (hR : R.Ok) (hl : 0 < l) (hF : Part R.cells F) (h0 : 0 ≤ η) : ∑ S ∈ mt R l F U, S.ar ≤ (1 + η) ^ 2 * (1 + 2 * η) ^ 2 * (U.sd l / l) ^ 2 * R.ar := by
  have hs := sd_pos hl U
  have e0 : 0 ≤ η * U.sd l := by positivity
  have h1 : (mt R l F U).biUnion Rct.cells ⊆ wn R l (U.X l - η * U.sd l) (U.Y l - η * U.sd l) ((1 + 2 * η) * U.sd l) := by
    intro x hx
    obtain ⟨S, hS, h1⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨hS', y, hy, h2⟩ := Finset.mem_filter.1 hS
    have a1 := D.near hR hl hS h1 hy
    have a2 := D.near hR hl hS hy h1
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := h2
    exact Finset.mem_filter.2 ⟨hF.sub hS' h1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [← part_card hF mt_sub]
  refine (Nat.cast_le.2 (Finset.card_le_card h1)).trans ((wn_up hR hl (by positivity) h0 (D.hw.trans ?_) (D.hh.trans ?_)).trans (le_of_eq (by ring)))
  · have := hR.wd_pos; gcongr; nlinarith
  · have := hR.ht_pos; gcongr; nlinarith

theorem Ins.box (hl : 0 < l) (h : U.Ins) : (0 ≤ U.X l ∧ U.X l + U.sd l ≤ l) ∧ 0 ≤ U.Y l ∧ U.Y l + U.sd l ≤ l := by
  have hs := sd_pos hl U
  have key : ∀ i : ℕ, i < 2 ^ U.j → (0 : ℝ) ≤ i * U.sd l ∧ i * U.sd l + U.sd l ≤ l := by
    intro i hi
    have h1 : (i : ℝ) + 1 ≤ 2 ^ U.j := by exact_mod_cast hi
    have h2 : (2 : ℝ) ^ U.j * U.sd l = l := by unfold sd; field_simp
    exact ⟨by positivity, by nlinarith⟩
  exact ⟨key _ h.1, key _ h.2⟩

theorem Sml.lo (D : Sml R l η F U) (hR : R.Ok) (hl : 0 < l) (hF : Part R.cells F) (h1 : 2 * η ≤ 1) : (1 - 2 * η) ^ 2 * (U.sd l / l) ^ 2 * R.ar ≤ ∑ S ∈ mt R l F U, S.ar := by
  have hs := sd_pos hl U
  have hb := Ins.box hl D.ins
  rw [← part_card hF mt_sub]
  refine (wn_lo hR hl hs.le h1 D.hw D.hh hb.1 hb.2).trans (Nat.cast_le.2 (Finset.card_le_card (Finset.Subset.trans (fun x hx => ?_) (nc_mt hF))))
  exact Finset.mem_filter.2 (Finset.mem_filter.1 hx)

theorem Sml.li (D : Sml R l η F U) (hR : R.Ok) (hl : 0 < l) (hF : Part R.cells F) (h0 : 0 ≤ η) (h1 : 4 * η ≤ 1) : (1 - 4 * η) ^ 2 * (1 - 2 * η) ^ 2 * (U.sd l / l) ^ 2 * R.ar ≤ ∑ S ∈ ii R l F U, S.ar := by
  have hs := sd_pos hl U
  have hb := Ins.box hl D.ins
  have e0 : 0 ≤ η * U.sd l := by positivity
  have e1 : 2 * (η * U.sd l) ≤ U.sd l := by nlinarith
  have h2 : wn R l (U.X l + η * U.sd l) (U.Y l + η * U.sd l) ((1 - 2 * η) * U.sd l) ⊆ (ii R l F U).biUnion Rct.cells := by
    intro x hx
    obtain ⟨hx', ⟨c1, c2⟩, c3, c4⟩ := Finset.mem_filter.1 hx
    obtain ⟨S, hS, h1⟩ := find hF hx'
    have hS' : S ∈ mt R l F U := Finset.mem_filter.2 ⟨hS, x, h1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    refine Finset.mem_biUnion.2 ⟨S, Finset.mem_filter.2 ⟨hS, fun y hy => ?_⟩, h1⟩
    have a1 := D.near hR hl hS' h1 hy
    have a2 := D.near hR hl hS' hy h1
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [← part_card hF ((ii_sub hF).trans mt_sub)]
  have h3 : η ≤ 2 * η * (1 - 2 * η) := by nlinarith
  refine le_trans (le_of_eq (by ring)) ((wn_lo (η := 2 * η) hR hl (by nlinarith) (by linarith) (D.hw.trans ?_) (D.hh.trans ?_) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).trans (Nat.cast_le.2 (Finset.card_le_card h2)))
  · have := hR.wd_pos
    calc η * U.sd l * R.wd ≤ (2 * η * (1 - 2 * η)) * U.sd l * R.wd := by gcongr
      _ = _ := by ring
  · have := hR.ht_pos
    calc η * U.sd l * R.ht ≤ (2 * η * (1 - 2 * η)) * U.sd l * R.ht := by gcongr
      _ = _ := by ring

end PlanarLayout
