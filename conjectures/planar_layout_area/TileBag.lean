import conjectures.planar_layout_area.Fall2
import conjectures.planar_layout_area.Ms
import conjectures.planar_layout_area.Stage
import conjectures.planar_layout_area.TileNum

/-! The bags of the tiles of a stage. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ θ K Λ : ℝ} {m : ℕ} {B : Finset Dq} [Fintype (Tl l g B)] {bx : Tl l g B → Rct} {F : Tl l g B → Finset Rct}

/-- the steps that leave `R` from a tile -/
def xw (P : Pic G C0) (R : Rct) (bx : Tl l g B → Rct) (W : Tl l g B) : ℝ := ((∑ x ∈ wt R bx W, xb P R x : ℕ) : ℝ)

omit [Fintype N] in
theorem xw_nonneg (W : Tl l g B) : 0 ≤ xw P R bx W := Nat.cast_nonneg _

omit [Fintype N] in
/-- all tiles are smaller than the chip -/
theorem Stg.half (S : Stg P R l g δ lam κc ρ m B) (W : Tl l g B) : W.1.sd l ≤ l / 2 := by
  have hj := S.tj W
  have hl := S.l0
  unfold Dq.sd
  refine div_le_div_of_nonneg_left hl.le (by norm_num) ?_
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hj

namespace Bxs

variable (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx)
include S H

omit [Fintype N] in
theorem xw_le (hκ : 0 ≤ κc) (W : Tl l g B) : xw P R bx W ≤ 9 * κc * W.1.sd l := by
  refine S.c_win W hκ fun x hx => ?_
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := H.inw S W (H.wt_box S hx)
  have w0 := W.1.sd_pos S.l0
  obtain ⟨u0, u1⟩ := unit_le S.hm w0
  exact ⟨h1, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

omit [Fintype N] in
theorem xw_sum : ∑ W, xw P R bx W = P.X R.cells := by
  unfold xw
  rw [← xb_sum R, ← Nat.cast_sum]
  congr 1
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨W, hW⟩; exact (Finset.mem_filter.1 hW).1
    · intro hx
      obtain ⟨W, hW⟩ := H.own_some S hx
      exact ⟨W, Finset.mem_filter.2 ⟨hx, hW⟩⟩
  · intro W _ W' _ hne
    refine Finset.disjoint_left.2 fun x h h' => hne ?_
    exact Option.some.inj ((Finset.mem_filter.1 h).2.symm.trans (Finset.mem_filter.1 h').2)

variable (hF : ∀ W, Tsk P R bx θ K Λ W (F W))
include hF

/-- the nodes of a tile are the nodes of its bag -/
theorem sn_eq (W : Tl l g B) : sn P bx W = bnd P (rs (F W)) := by
  unfold bnd
  rw [rs_cells, (hF W).part.un]
  ext u
  unfold sn Pic.nd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine Finset.mem_filter.2 ⟨?_, h⟩
    by_contra hx
    rw [H.own_none S hx] at h
    exact absurd h (by simp)
  · intro h; exact (Finset.mem_filter.1 h).2

omit [Fintype N] S H in
theorem bNF (W : Tl l g B) : bN P (rs (F W)) = P.n (wt R bx W) := (bN_rs _).trans ((hF W).part.sum P.m)

omit [Fintype N] in
theorem bNsum : ∑ W, bN P (rs (F W)) = P.n R.cells := by
  obtain ⟨h1, h2⟩ := tasks_part S H hF
  have := h2 fun T => P.n T.cells
  simp only [bN_rs]
  rw [← this]
  exact h1.sum P.m

omit [Fintype N] S H in
theorem bGF (W : Tl l g B) : bG P (rs (F W)) ≤ K * Λ * W.1.sd l + xw P R bx W := (bG_rs _).trans_le (hF W).X

omit [Fintype N] H in
/-- the parts are small -/
theorem ar_F (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2) (W : Tl l g B) {T : Rct} (hT : T ∈ F W) : T.ar ≤ R.ar / 4 := by
  have hl := S.l0
  have hw := S.half W
  have w0 := W.1.sd_pos hl
  have r1 := S.ok.wd_pos
  have r2 := S.ok.ht_pos
  have t1 := ((hF W).ok T hT).wd_pos
  have t2 := ((hF W).ok T hT).ht_pos
  have e : 2 * θ * W.1.sd l ≤ l / 2 := by nlinarith
  have k1 : T.wd ≤ R.wd / 2 := by
    refine le_of_mul_le_mul_right ?_ hl
    calc T.wd * l ≤ _ := (hF W).smx T hT
      _ ≤ l / 2 * R.wd := by gcongr
      _ = _ := by ring
  have k2 : T.ht ≤ R.ht / 2 := by
    refine le_of_mul_le_mul_right ?_ hl
    calc T.ht * l ≤ _ := (hF W).smy T hT
      _ ≤ l / 2 * R.ht := by gcongr
      _ = _ := by ring
  unfold Rct.ar
  calc T.wd * T.ht ≤ (R.wd / 2) * (R.ht / 2) := by gcongr
    _ = _ := by ring

omit [Fintype N] S H in
theorem bagF {L ζ U : ℝ} (hU : P.n R.cells ≤ U) (W : Tl l g B) : Bag P L ζ U (rs (F W)) :=
  Bag.of_part (hF W).part (hF W).ok fun _ hT => (P.n_mono (((hF W).part.sub hT).trans (Finset.filter_subset _ _))).trans hU

omit [Fintype N] in
/-- the measure of the bag of a tile -/
theorem ms_F (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2) (W : Tl l g B) : ∑ T ∈ F W, T.ar ^ 2 < R.ar ^ 2 := by
  have h1 : ∑ T ∈ F W, T.ar ≤ R.ar := by
    have e : ∑ T ∈ F W, T.ar = ((wt R bx W).card : ℝ) := by
      rw [← (hF W).part.un, Finset.card_biUnion fun T hT T' hT' hne => (hF W).part.dj T hT T' hT' hne, Nat.cast_sum]
      exact Finset.sum_congr rfl fun T hT => (Rct.card_cells ((hF W).ok T hT)).symm
    rw [e, ← Rct.card_cells S.ok]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have a1 := S.ok.ar_pos
  calc ∑ T ∈ F W, T.ar ^ 2 ≤ ∑ T ∈ F W, R.ar / 4 * T.ar := Finset.sum_le_sum fun T hT => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_right (ar_F S hF θ0 θ1 W hT) (by linarith [((hF W).ok T hT).ar_pos])
    _ = R.ar / 4 * ∑ T ∈ F W, T.ar := by rw [Finset.mul_sum]
    _ ≤ R.ar / 4 * R.ar := by gcongr
    _ < _ := by nlinarith

omit [Fintype N] in
/-- **The bag of a tile together with the rest of the bag.** -/
theorem rest {L ζ U : ℝ} {Bg : Finset Itm} (h : Bag P L ζ U Bg) (hR : Itm.r R ∈ Bg) (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2) (W : Tl l g B) :
    Bag P L ζ U (rs (F W) ∪ Bg.erase (.r R)) ∧ Disjoint (rs (F W)) (Bg.erase (.r R)) ∧ ms (rs (F W) ∪ Bg.erase (.r R)) < ms Bg ∧ ms (rs (F W)) < ms Bg := by
  have bF := bagF hF (L := L) (ζ := ζ) (h.ok _ hR).2 W
  have m0 : ms (rs (F W)) < (Itm.r R).ms := by
    have b1 : (ms (rs (F W)) : ℝ) = 2 * ∑ S ∈ F W, S.ar ^ 2 := by
      unfold ms; push_cast
      rw [rs_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      unfold Itm.ms; push_cast
      rw [add_zero]
      change 2 * (S.cells.card : ℝ) ^ 2 = _
      rw [Rct.card_cells ((hF W).ok S hS)]
    have b2 : ((Itm.r R).ms : ℝ) = 2 * R.ar ^ 2 := by
      unfold Itm.ms; push_cast
      rw [add_zero]
      change 2 * (R.cells.card : ℝ) ^ 2 = _
      rw [Rct.card_cells S.ok]
    have : (ms (rs (F W)) : ℝ) < (Itm.r R).ms := by rw [b1, b2]; linarith [ms_F S H hF θ0 θ1 W]
    exact_mod_cast this
  obtain ⟨h1, h2, h3⟩ := h.repl0 hR bF (fun K hK => by
    obtain ⟨T, hT, rfl⟩ := mem_rs.1 hK
    exact ((hF W).part.sub hT).trans (Finset.filter_subset _ _)) m0
  rw [Finset.union_comm] at h1 h3
  refine ⟨h1, h2.symm, h3, lt_of_le_of_lt ?_ h3⟩
  unfold ms; exact Finset.sum_le_sum_of_subset Finset.subset_union_left

end Bxs

end PlanarLayout
