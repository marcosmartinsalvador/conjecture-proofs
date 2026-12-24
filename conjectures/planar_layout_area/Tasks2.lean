import conjectures.planar_layout_area.Tasks

/-! The tasks of a tile: small rectangles, few steps between them. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ : ℝ} {m : ℕ} {B : Finset Dq} [Fintype (Tl l g B)]

/-- the parts of the grid of all lines near `W` that belong to `W` -/
def pp (R : Rct) (bx : Tl l g B → Rct) (W : Tl l g B) : Finset Rct :=
  (((lx bx W ×ˢ lx bx W) ×ˢ (ly bx W ×ˢ ly bx W)).image fun a => (⟨a.1.1, a.1.2, a.2.1, a.2.2⟩ : Rct)).filter fun T => Gp (lx bx W) T.x0 T.x1 ∧ Gp (ly bx W) T.y0 T.y1 ∧ ∃ x ∈ T.cells, x ∈ wt R bx W

/-- the tasks of a tile -/
structure Tsk (P : Pic G C0) (R : Rct) (bx : Tl l g B → Rct) (θ K Λ : ℝ) (W : Tl l g B) (F : Finset Rct) : Prop where
  part : Part (wt R bx W) F
  ok : ∀ S ∈ F, S.Ok
  smx : ∀ S ∈ F, S.wd * l ≤ 2 * θ * W.1.sd l * R.wd
  smy : ∀ S ∈ F, S.ht * l ≤ 2 * θ * W.1.sd l * R.ht
  X : ∑ S ∈ F, ((P.X S.cells : ℝ) + 1) ≤ K * Λ * W.1.sd l + (∑ x ∈ wt R bx W, xb P R x : ℕ)

namespace Bxs

variable {Λ : ℝ} {bx : Tl l g B → Rct} (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx)
include S H

theorem mem_pp {W : Tl l g B} {T : Rct} (h : T ∈ pp R bx W) : (T.x0 ∈ lx bx W ∧ T.x1 ∈ lx bx W) ∧ (T.y0 ∈ ly bx W ∧ T.y1 ∈ ly bx W) ∧ Gp (lx bx W) T.x0 T.x1 ∧ Gp (ly bx W) T.y0 T.y1 ∧ ∃ x ∈ T.cells, x ∈ wt R bx W := by
  obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 h
  obtain ⟨⟨⟨a, b⟩, c, d⟩, h5, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨h6, h7⟩ := Finset.mem_product.1 h5
  exact ⟨Finset.mem_product.1 h6, Finset.mem_product.1 h7, h2, h3, h4⟩

theorem pp_card (W : Tl l g B) : ((pp R bx W).card : ℝ) ≤ 2 ^ 28 := by
  obtain ⟨h1, h2⟩ := H.lines_card S W
  have h3 : (pp R bx W).card ≤ (128 * 128) * (128 * 128) := by
    refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_product, Finset.card_product]
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) (Nat.mul_le_mul h2 h2)
  calc ((pp R bx W).card : ℝ) ≤ ((128 * 128) * (128 * 128) : ℕ) := by exact_mod_cast h3
    _ = 2 ^ 28 := by norm_num

/-- a part lies in the box -/
theorem pp_box {W : Tl l g B} {T : Rct} (h : T ∈ pp R bx W) : ((bx W).x0 ≤ T.x0 ∧ T.x1 ≤ (bx W).x1) ∧ (bx W).y0 ≤ T.y0 ∧ T.y1 ≤ (bx W).y1 := by
  obtain ⟨-, -, h3, h4, x, h5, h6⟩ := H.mem_pp S h
  have hs := self_nb (bx := bx) (W := W) (H.ne S W)
  have h7 := Rct.mem_cells.1 (H.wt_box S h6)
  have h8 := Rct.mem_cells.1 h5
  have a1 := h3.2 _ (mem_lx.2 ⟨W, hs, Or.inl rfl⟩)
  have a2 := h3.2 _ (mem_lx.2 ⟨W, hs, Or.inr rfl⟩)
  have a3 := h4.2 _ (mem_ly.2 ⟨W, hs, Or.inl rfl⟩)
  have a4 := h4.2 _ (mem_ly.2 ⟨W, hs, Or.inr rfl⟩)
  omega

theorem pp_sub {W : Tl l g B} {T : Rct} (h : T ∈ pp R bx W) {y : Cell} (hy : y ∈ T.cells) : y ∈ (bx W).cells := by
  have h1 := H.pp_box S h
  rw [Rct.mem_cells] at hy ⊢; omega

theorem pp_wt {W : Tl l g B} {T : Rct} (h : T ∈ pp R bx W) {y : Cell} (hy : y ∈ T.cells) : y ∈ wt R bx W := by
  obtain ⟨-, -, h3, h4, x, h5, h6⟩ := H.mem_pp S h
  have hxb := H.pp_sub S h h5
  have hyb := H.pp_sub S h hy
  refine Finset.mem_filter.2 ⟨H.sub_R S W hyb, ?_⟩
  rw [← (Finset.mem_filter.1 h6).2]
  have key : ∀ x y, x ∈ T.cells → y ∈ T.cells → x ∈ (bx W).cells → ∀ V, x ∈ (bx V).cells → y ∈ (bx V).cells := by
    intro x y h1 h2 h7 V h8
    have hV : V ∈ nb bx W := Finset.mem_filter.2 ⟨Finset.mem_univ _, x, h8, h7⟩
    have a1 := h3.2 _ (mem_lx.2 ⟨V, hV, Or.inl rfl⟩)
    have a2 := h3.2 _ (mem_lx.2 ⟨V, hV, Or.inr rfl⟩)
    have a3 := h4.2 _ (mem_ly.2 ⟨V, hV, Or.inl rfl⟩)
    have a4 := h4.2 _ (mem_ly.2 ⟨V, hV, Or.inr rfl⟩)
    rw [Rct.mem_cells] at h1 h2 h8 ⊢; omega
  exact own_congr fun V => ⟨key y x hy h5 hyb V, key x y h5 hy hxb V⟩

/-- the parts are a partition -/
theorem pp_part (W : Tl l g B) : Part (wt R bx W) (pp R bx W) := by
  have hs := self_nb (bx := bx) (W := W) (H.ne S W)
  refine ⟨?_, ?_, fun T hT => ?_⟩
  · ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨T, hT, hx⟩; exact H.pp_wt S hT hx
    · intro hx
      have h7 := Rct.mem_cells.1 (H.wt_box S hx)
      obtain ⟨u, hu, v, hv, g1, u1, v1⟩ := gap (lx bx W) (mem_lx.2 ⟨W, hs, Or.inl rfl⟩) (mem_lx.2 ⟨W, hs, Or.inr rfl⟩) h7.1.1 h7.1.2
      obtain ⟨u', hu', v', hv', g2, u2, v2⟩ := gap (ly bx W) (mem_ly.2 ⟨W, hs, Or.inl rfl⟩) (mem_ly.2 ⟨W, hs, Or.inr rfl⟩) h7.2.1 h7.2.2
      have hx' : x ∈ (⟨u, v, u', v'⟩ : Rct).cells := Rct.mem_cells.2 ⟨⟨u1, v1⟩, u2, v2⟩
      exact ⟨⟨u, v, u', v'⟩, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨((u, v), u', v'), Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, Finset.mem_product.2 ⟨hu', hv'⟩⟩, rfl⟩, g1, g2, x, hx', hx⟩, hx'⟩
  · intro T hT T' hT' hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨a1, a2, a3, a4, -⟩ := H.mem_pp S hT
    obtain ⟨b1, b2, b3, b4, -⟩ := H.mem_pp S hT'
    rw [Rct.mem_cells] at h1 h2
    have c1 := a3.uniq b3 a1.1 a1.2 b1.1 b1.2 h1.1 h2.1
    have c2 := a4.uniq b4 a2.1 a2.2 b2.1 b2.2 h1.2 h2.2
    exact hne (Rct.ext c1.1 c1.2 c2.1 c2.2)
  · obtain ⟨-, -, a3, a4, -⟩ := H.mem_pp S hT
    exact ⟨a3.1, a4.1⟩

/-- few steps leave a part -/
theorem pp_X (hΛ : 0 ≤ Λ) {W : Tl l g B} {T : Rct} (h : T ∈ pp R bx W) : (P.X T.cells : ℝ) ≤ 8 * (Λ * W.1.sd l) + (∑ x ∈ T.cells, xb P R x : ℕ) := by
  have w0 := W.1.sd_pos S.l0
  have u := unit_le S.hm w0
  have hb := H.pp_box S h
  obtain ⟨a1, a2, a3, a4, -⟩ := H.mem_pp S h
  have lW := H.locx S W
  have lW' := H.locy S W
  have hsub : T.cells ⊆ R.cells := fun y hy => H.sub_R S W (H.pp_sub S h hy)
  refine (Xi_X (R := R) T.cells).trans (add_le_add_left ?_ _)
  have g3 := a3.1
  have g4 := a4.1
  have rx : ∀ V ∈ nb bx W, ∀ b, T.x0 ≤ b → b < T.x1 → (R.x0 ≤ b ∧ b < R.x1) ∧ V.1.X l - 5 * V.1.sd l ≤ ps l R.x0 R.x1 b ∧ ps l R.x0 R.x1 b < V.1.X l + V.1.sd l + 5 * V.1.sd l := by
    intro V hV b b1 b2
    have n := H.nb_near S hV
    have b3 := (ps_le S.l0 S.ok.hx).2 (hb.1.1.trans b1)
    have b4 := (ps_lt S.l0 S.ok.hx).2 (lt_of_lt_of_le b2 hb.1.2)
    exact ⟨⟨by omega, by omega⟩, by linarith [lW.2.1.1, n.1.1, n.2.2.1.1], by linarith [lW.2.2.2, n.1.1, n.2.2.1.2]⟩
  have ry : ∀ V ∈ nb bx W, ∀ b, T.y0 ≤ b → b < T.y1 → (R.y0 ≤ b ∧ b < R.y1) ∧ V.1.Y l - 5 * V.1.sd l ≤ ps l R.y0 R.y1 b ∧ ps l R.y0 R.y1 b < V.1.Y l + V.1.sd l + 5 * V.1.sd l := by
    intro V hV b b1 b2
    have n := H.nb_near S hV
    have b3 := (ps_le S.l0 S.ok.hy).2 (hb.2.1.trans b1)
    have b4 := (ps_lt S.l0 S.ok.hy).2 (lt_of_lt_of_le b2 hb.2.2)
    exact ⟨⟨by omega, by omega⟩, by linarith [lW'.2.1.1, n.1.1, n.2.2.2.1], by linarith [lW'.2.2.2, n.1.1, n.2.2.2.2]⟩
  have big : ∀ V ∈ nb bx W, Λ * V.1.sd l ≤ 2 * (Λ * W.1.sd l) := fun V hV => by
    have := mul_le_mul_of_nonneg_left (H.nb_near S hV).1.2 hΛ
    linarith
  refine (Xi_le hsub (Λ := 2 * (Λ * W.1.sd l)) (by positivity) ?_ ?_ ?_ ?_).trans (by linarith) <;> rintro ⟨x, hx, e⟩ <;> rw [Rct.mem_cells] at hx
  · obtain ⟨V, hV, hV'⟩ := mem_lx.1 a1.1
    rcases H.gx V _ hV' with h | h | h
    · omega
    · omega
    · exact (h _ _ (ry V hV)).trans (big V hV)
  · obtain ⟨V, hV, hV'⟩ := mem_lx.1 a1.2
    rcases H.gx V _ hV' with h | h | h
    · omega
    · omega
    · exact (h _ _ (ry V hV)).trans (big V hV)
  · obtain ⟨V, hV, hV'⟩ := mem_ly.1 a2.1
    rcases H.gy V _ hV' with h | h | h
    · omega
    · omega
    · exact (h _ _ (rx V hV)).trans (big V hV)
  · obtain ⟨V, hV, hV'⟩ := mem_ly.1 a2.2
    rcases H.gy V _ hV' with h | h | h
    · omega
    · omega
    · exact (h _ _ (rx V hV)).trans (big V hV)

/-- the area of the cells of a tile -/
theorem wt_ar (W : Tl l g B) : ((wt R bx W).card : ℝ) ≤ 121 / 100 * (W.1.sd l * R.wd / l) * (W.1.sd l * R.ht / l) := by
  have hl := S.l0
  have w0 := W.1.sd_pos hl
  have u := unit_le S.hm w0
  have lW := H.locx S W
  have lW' := H.locy S W
  have wd0 := S.ok.wd_pos
  have ht0 := S.ok.ht_pos
  have h1 : ((wt R bx W).card : ℝ) ≤ (bx W).ar := by
    rw [← Rct.card_cells' (H.ne S W)]
    exact_mod_cast Finset.card_le_card fun x hx => H.wt_box S hx
  have h2 := Rct.side_pos (H.ne S W)
  have key : ∀ (a0 a1 u v : ℤ) (d p : ℝ), d = a1 - a0 → 0 < d → p - 115 * (W.1.sd l / 2 ^ m) ≤ ps l a0 a1 u → ps l a0 a1 v ≤ p + W.1.sd l + 115 * (W.1.sd l / 2 ^ m) → ((v : ℝ) - u) ≤ 11 / 10 * (W.1.sd l * d / l) := by
    intro a0 a1 u v d p hd d0 h3 h4
    have h5 : ps l a0 a1 v - ps l a0 a1 u = (v - u) * (l / d) := by unfold ps; rw [hd]; ring
    have h6 : (v - u) * (l / d) ≤ 11 / 10 * W.1.sd l := by rw [← h5]; linarith
    rw [mul_div_assoc', div_le_iff₀ d0] at h6
    rw [mul_div_assoc', le_div_iff₀ hl]; linarith
  have h3 : (bx W).wd ≤ 11 / 10 * (W.1.sd l * R.wd / l) := key R.x0 R.x1 _ _ R.wd (W.1.X l) rfl (by linarith) lW.2.1.1 lW.2.2.2
  have h4 : (bx W).ht ≤ 11 / 10 * (W.1.sd l * R.ht / l) := key R.y0 R.y1 _ _ R.ht (W.1.Y l) rfl (by linarith) lW'.2.1.1 lW'.2.2.2
  refine h1.trans ?_
  unfold Rct.ar
  calc (bx W).wd * (bx W).ht ≤ (11 / 10 * (W.1.sd l * R.wd / l)) * (11 / 10 * (W.1.sd l * R.ht / l)) := mul_le_mul h3 h4 (by linarith) (by positivity)
    _ = _ := by ring

/-- **The tasks.** -/
theorem tasks (hC : 1 ≤ C0) {θ : ℝ} (θ0 : 0 < θ) (hθ : θ ≤ 1 / 2 / 2 ^ m) (hθ' : 12 ≤ θ * ρ) (hΛ : ∀ W : Tl l g B, C0 * (968 / θ * P.s R.cells * W.1.sd l / (l * R.wd) + 1) ≤ Λ * W.1.sd l ∧ C0 * (968 / θ * P.s R.cells * W.1.sd l / (l * R.ht) + 1) ≤ Λ * W.1.sd l) (W : Tl l g B) :
    ∃ F, Tsk P R bx θ (2 ^ 32 + 33 / θ ^ 2) Λ W F := by
  have hl := S.l0
  have w0 := W.1.sd_pos hl
  have wd0 := S.ok.wd_pos
  have ht0 := S.ok.ht_pos
  have hs0 := P.s_nonneg R.cells
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = W.1.sd l := ⟨_, rfl⟩
  rw [← hσ] at w0
  obtain ⟨M, hM⟩ : ∃ M, M = min R.wd R.ht := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by rw [hM]; exact le_min wd0 ht0
  have Mw : M ≤ R.wd := by rw [hM]; exact min_le_left _ _
  have Mh : M ≤ R.ht := by rw [hM]; exact min_le_right _ _
  have MA : R.wd * R.ht ≤ 3 * M ^ 2 := by
    rcases le_total R.wd R.ht with h | h
    · have e : M = R.wd := by rw [hM]; exact min_eq_left h
      rw [e]; nlinarith [S.ok.ht_le]
    · have e : M = R.ht := by rw [hM]; exact min_eq_right h
      rw [e]; nlinarith [S.ok.wd_le]
  have hΛ1 : C0 * (968 / θ * P.s R.cells * σ / (l * M) + 1) ≤ Λ * σ := by
    rcases min_choice R.wd R.ht with h | h
    · rw [hM, h, hσ]; exact (hΛ W).1
    · rw [hM, h, hσ]; exact (hΛ W).2
  have Λ1 : 1 ≤ Λ * σ := by
    refine le_trans ?_ hΛ1
    have : 0 ≤ 968 / θ * P.s R.cells * σ / (l * M) := by positivity
    nlinarith
  have Λ0 : 0 ≤ Λ := by by_contra hh; nlinarith [not_le.1 hh]
  have hres : ρ * l ≤ σ * M := by
    rcases min_choice R.wd R.ht with h | h
    · rw [hM, h, hσ]; exact (S.res W).1
    · rw [hM, h, hσ]; exact (S.res W).2
  obtain ⟨t, ht⟩ : ∃ t, t = θ * (σ * M / l) := ⟨_, rfl⟩
  have t12 : 12 ≤ t := by
    rw [ht]
    refine hθ'.trans (mul_le_mul_of_nonneg_left ?_ θ0.le)
    rw [le_div_iff₀ hl]; exact hres
  have t0 : 0 < t := by linarith
  -- the short sides
  have side : ∀ (a0 a1 u v : ℤ) (d : ℝ), d = a1 - a0 → M ≤ d → σ / 2 / 2 ^ m ≤ ps l a0 a1 v - ps l a0 a1 u → t ≤ v - u := by
    intro a0 a1 u v d hd d0 h3
    have d1 : 0 < d := by linarith
    have h5 : ps l a0 a1 v - ps l a0 a1 u = (v - u) * (l / d) := by unfold ps; rw [hd]; ring
    rw [h5, mul_div_assoc', le_div_iff₀ d1] at h3
    rw [ht, mul_div_assoc', div_le_iff₀ hl]
    refine le_trans ?_ h3
    have : θ * σ ≤ σ / 2 / 2 ^ m := by
      calc θ * σ ≤ 1 / 2 / 2 ^ m * σ := mul_le_mul_of_nonneg_right hθ w0.le
        _ = _ := by ring
    calc θ * (σ * M) = θ * σ * M := by ring
      _ ≤ σ / 2 / 2 ^ m * d := mul_le_mul this d0 (by linarith) (by positivity)
  have hex : ∀ T ∈ pp R bx W, ∃ F, Part T.cells F ∧ (∀ S ∈ F, S.ar ≤ t ^ 2 ∧ S.Ok) ∧ ∑ S ∈ F, (P.X S.cells : ℝ) ≤ P.X T.cells + 2 * (F.card - 1) * (C0 * (4 * P.s T.cells / t + 1)) ∧ (F.card : ℝ) ≤ max 1 (3 * T.ar / t ^ 2) := by
    intro T hT
    obtain ⟨a1, a2, a3, a4, -⟩ := H.mem_pp S hT
    have s1 := H.sepx S a1.1 a1.2 a3.1
    have s2 := H.sepy S a2.1 a2.2 a4.1
    rw [← hσ] at s1 s2
    exact fine (by linarith) t12 ⟨a3.1, a4.1⟩ (Or.inr ⟨t, t0.le, side _ _ _ _ R.wd rfl Mw s1, side _ _ _ _ R.ht rfl Mh s2, by nlinarith⟩)
  haveI : Nonempty (Finset Rct) := ⟨∅⟩
  choose! f hf using hex
  have hP := H.pp_part S W
  obtain ⟨b1, b2⟩ := hP.bind (f := f) fun T hT => (hf T hT).1
  have hin : ∀ S' ∈ (pp R bx W).biUnion f, S'.ar ≤ t ^ 2 ∧ S'.Ok := by
    intro S' hS'
    obtain ⟨T, hT, hS'⟩ := Finset.mem_biUnion.1 hS'
    exact (hf T hT).2.1 S' hS'
  have sm : ∀ (e : ℝ), M ≤ e → ∀ S' ∈ (pp R bx W).biUnion f, S'.lg * l ≤ 2 * θ * σ * e := by
    intro e he S' hS'
    have h1 := Rct.lg_le (hin S' hS').2 (hin S' hS').1 t0.le
    have h2 : t * l = θ * σ * M := by rw [ht]; field_simp
    calc S'.lg * l ≤ 2 * t * l := mul_le_mul_of_nonneg_right h1 hl.le
      _ = 2 * (θ * σ * M) := by rw [← h2]; ring
      _ ≤ 2 * (θ * σ * e) := by have : 0 ≤ θ * σ := by positivity
                                nlinarith
      _ = _ := by ring
  refine ⟨_, b1, fun S' hS' => (hin S' hS').2, fun S' hS' => ?_, fun S' hS' => ?_, ?_⟩
  · rw [← hσ]; exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hl.le).trans (sm _ Mw S' hS')
  · rw [← hσ]; exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hl.le).trans (sm _ Mh S' hS')
  · rw [b2, ← hσ]
    have h1 : ∀ T ∈ pp R bx W, ∑ S' ∈ f T, ((P.X S'.cells : ℝ) + 1) ≤ 8 * (Λ * σ) + (∑ x ∈ T.cells, xb P R x : ℕ) + 3 * (1 + 3 * T.ar / t ^ 2) * (Λ * σ) := by
      intro T hT
      obtain ⟨-, -, c3, c4⟩ := hf T hT
      have c5 := H.pp_X S Λ0 hT
      rw [← hσ] at c5
      have c6 : P.s T.cells ≤ 242 * P.s R.cells * (σ / l) ^ 2 := by
        rw [hσ]
        refine S.s_win W fun x hx => ?_
        have hw := W.1.sd_pos hl
        obtain ⟨d1, d2, d3⟩ := H.inw S W (H.pp_sub S hT hx)
        have u := unit_le S.hm hw
        exact ⟨d1, ⟨by linarith [d2.1], by linarith [d2.2]⟩, by linarith [d3.1], by linarith [d3.2]⟩
      have c7 : C0 * (4 * P.s T.cells / t + 1) ≤ Λ * σ := by
        refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left ?_ 1) (by linarith)) hΛ1
        calc 4 * P.s T.cells / t ≤ 4 * (242 * P.s R.cells * (σ / l) ^ 2) / t := div_le_div_of_nonneg_right (by linarith) t0.le
          _ = 968 / θ * P.s R.cells * σ / (l * M) := by rw [ht]; field_simp; ring
      have c8 : (0 : ℝ) ≤ C0 * (4 * P.s T.cells / t + 1) := by
        have := P.s_nonneg T.cells
        have : 0 ≤ C0 := by linarith
        positivity
      have c9 : ((f T).card : ℝ) ≤ 1 + 3 * T.ar / t ^ 2 := by
        have : 0 ≤ 3 * T.ar / t ^ 2 := by
          have := Rct.ar_pos' (hP.ne T hT)
          positivity
        exact c4.trans (max_le (by linarith) (by linarith))
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have e1 : 2 * ((f T).card - 1 : ℝ) * (C0 * (4 * P.s T.cells / t + 1)) ≤ 2 * (f T).card * (Λ * σ) := by
        calc 2 * ((f T).card - 1 : ℝ) * (C0 * (4 * P.s T.cells / t + 1)) ≤ 2 * (f T).card * (C0 * (4 * P.s T.cells / t + 1)) := mul_le_mul_of_nonneg_right (by linarith) c8
          _ ≤ _ := mul_le_mul_of_nonneg_left c7 (by positivity)
      have e2 : ((f T).card : ℝ) ≤ (f T).card * (Λ * σ) := le_mul_of_one_le_right (Nat.cast_nonneg _) Λ1
      have e3 : ((f T).card : ℝ) * (Λ * σ) ≤ (1 + 3 * T.ar / t ^ 2) * (Λ * σ) := mul_le_mul_of_nonneg_right c9 (by linarith)
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    have h2 : ∑ T ∈ pp R bx W, T.ar = ((wt R bx W).card : ℝ) := by
      have := hP.sum fun _ => (1 : ℝ)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
      rw [← this]
      exact Finset.sum_congr rfl fun T hT => (Rct.card_cells' (hP.ne T hT)).symm
    have h3 : ∑ T ∈ pp R bx W, ((∑ x ∈ T.cells, xb P R x : ℕ) : ℝ) = (∑ x ∈ wt R bx W, xb P R x : ℕ) := by
      push_cast; exact hP.sum _
    have h4 : ∑ T ∈ pp R bx W, (8 * (Λ * σ) + (∑ x ∈ T.cells, xb P R x : ℕ) + 3 * (1 + 3 * T.ar / t ^ 2) * (Λ * σ)) = (pp R bx W).card * (11 * (Λ * σ)) + (∑ x ∈ wt R bx W, xb P R x : ℕ) + 9 * (Λ * σ) / t ^ 2 * (wt R bx W).card := by
      rw [← h2, ← h3, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_right (H.pp_card S W) (by linarith : (0 : ℝ) ≤ 11 * (Λ * σ))
    have h6 : 9 * (Λ * σ) / t ^ 2 * (wt R bx W).card ≤ 33 / θ ^ 2 * (Λ * σ) := by
      have a1 := H.wt_ar S W
      rw [← hσ] at a1
      have a2 : 121 / 100 * (σ * R.wd / l) * (σ * R.ht / l) ≤ 363 / 100 * (t ^ 2 / θ ^ 2) := by
        have : t ^ 2 / θ ^ 2 = (σ / l) ^ 2 * M ^ 2 := by rw [ht]; field_simp
        rw [this]
        calc 121 / 100 * (σ * R.wd / l) * (σ * R.ht / l) = 121 / 100 * (σ / l) ^ 2 * (R.wd * R.ht) := by ring
          _ ≤ 121 / 100 * (σ / l) ^ 2 * (3 * M ^ 2) := mul_le_mul_of_nonneg_left MA (by positivity)
          _ = _ := by ring
      calc 9 * (Λ * σ) / t ^ 2 * (wt R bx W).card ≤ 9 * (Λ * σ) / t ^ 2 * (363 / 100 * (t ^ 2 / θ ^ 2)) := mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity)
        _ = 3267 / 100 / θ ^ 2 * (Λ * σ) := by field_simp; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h7 : (2 : ℝ) ^ 28 * (11 * (Λ * σ)) ≤ 2 ^ 32 * (Λ * σ) := by nlinarith
    have h8 : (2 ^ 32 + 33 / θ ^ 2) * Λ * σ = 2 ^ 32 * (Λ * σ) + 33 / θ ^ 2 * (Λ * σ) := by ring
    linarith

end Bxs

end PlanarLayout
