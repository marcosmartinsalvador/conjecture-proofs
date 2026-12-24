import conjectures.planar_layout_area.Near

/-! The set of cells owned by a tile: size, and the steps between different owners. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ : ℝ} {m : ℕ} {B : Finset Dq}

theorem two_m {m : ℕ} (hm : 14 ≤ m) : (16384 : ℝ) ≤ 2 ^ m := by
  calc (16384 : ℝ) = 2 ^ 14 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hm

/-- the unit of a tile is small -/
theorem unit_le {m : ℕ} (hm : 14 ≤ m) {s : ℝ} (hs : 0 < s) : 0 < s / 2 ^ m ∧ 16384 * (s / 2 ^ m) ≤ s := by
  have h := two_m hm
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

/-- one step in the grid is short -/
theorem Stg.step (S : Stg P R l g δ lam κc ρ m B) (W : Tl l g B) {x y : Cell} (h : GridStep x y) : pd (pos R l x) (pos R l y) ≤ W.1.sd l / 2 ^ m := by
  have hl := S.l0
  have s0 := W.1.sd_pos hl
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  have key : ∀ (a0 a1 a b : ℤ), a0 < a1 → ρ * l ≤ W.1.sd l * (a1 - a0) → (a = b ∨ b = a + 1 ∨ a = b + 1) → |ps l a0 a1 a - ps l a0 a1 b| ≤ W.1.sd l / 2 ^ m := by
    intro a0 a1 a b h1 h2 h3
    have h4 : (0 : ℝ) < a1 - a0 := by have : (a0 : ℝ) < a1 := by exact_mod_cast h1
                                      linarith
    have h5 : l / (a1 - a0) ≤ W.1.sd l / 2 ^ m := by
      rw [div_le_div_iff₀ h4 hm]
      have := mul_le_mul_of_nonneg_right S.hρ hl.le
      nlinarith [mul_pos hl hm]
    have h6 : 0 < l / ((a1 : ℝ) - a0) := div_pos hl h4
    rcases h3 with rfl | rfl | rfl
    · rw [sub_self, abs_zero]; positivity
    · have : ps l a0 a1 a - ps l a0 a1 (a + 1) = -(l / (a1 - a0)) := by unfold ps; push_cast; ring
      rw [this, abs_neg, abs_of_pos h6]; exact h5
    · have : ps l a0 a1 (b + 1) - ps l a0 a1 b = l / (a1 - a0) := by unfold ps; push_cast; ring
      rw [this, abs_of_pos h6]; exact h5
  unfold GridStep at h
  refine max_le (key _ _ _ _ S.ok.hx (S.res W).1 (by omega)) (key _ _ _ _ S.ok.hy (S.res W).2 (by omega))

namespace Bxs

variable {Λ : ℝ} {bx : Tl l g B → Rct} (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx)
include S H

/-- a point of the tile near a cell of the box -/
theorem close (V : Tl l g B) {x : Cell} (hx : x ∈ (bx V).cells) : ∃ q, V.1.Mem l q ∧ pd q (pos R l x) ≤ 115 * (V.1.sd l / 2 ^ m) := by
  have h := H.inw S V hx
  have u := (unit_le S.hm (V.1.sd_pos S.l0)).1
  exact clamp S.l0 V.1 (by positivity) h.2.1 h.2.2

theorem sub_R (V : Tl l g B) : (bx V).cells ⊆ R.cells := fun _ hx => (H.inw S V hx).1

theorem ne (V : Tl l g B) : (bx V).x0 < (bx V).x1 ∧ (bx V).y0 < (bx V).y1 := by
  have s0 := V.1.sd_pos S.l0
  have h1 := H.locx S V
  have h2 := H.locy S V
  exact ⟨(ps_lt S.l0 S.ok.hx).1 (by linarith [h1.2.1.2, h1.2.2.1]), (ps_lt S.l0 S.ok.hy).1 (by linarith [h2.2.1.2, h2.2.2.1])⟩

variable [Fintype (Tl l g B)]

theorem own_some {x : Cell} (hx : x ∈ R.cells) : ∃ V, own bx x = some V :=
  own_ex (V := S.T.tl' ((pos_in S.l0 S.ok).1 hx)) (H.of_mem S _ (S.T.tl_mem ((pos_in S.l0 S.ok).1 hx)))

theorem own_none {x : Cell} (hx : x ∉ R.cells) : own bx x = none := by
  cases h : own bx x with
  | none => rfl
  | some V => exact absurd (H.sub_R S V (own_spec h).1) hx

/-- a box with a cell near the tile `W` belongs to a near tile -/
theorem nt_box {W V : Tl l g B} {p : ℝ × ℝ} (hp : W.1.Mem l p) {x : Cell} (hx : x ∈ (bx V).cells) (h : pd p (pos R l x) ≤ 11 / 10 * W.1.sd l) : V ∈ nt W 3 ∧ W.1.sd l ≤ 2 * V.1.sd l ∧ V.1.sd l ≤ 2 * W.1.sd l := by
  obtain ⟨q, h1, h2⟩ := H.close S V hx
  have w0 := W.1.sd_pos S.l0
  have v0 := V.1.sd_pos S.l0
  have u := unit_le S.hm v0
  have h3 := pd_tri p (pos R l x) q
  rw [pd_comm (pos R l x) q] at h3
  have h4 := S.T.cmp hp h1 (by linarith)
  exact ⟨nt_of S.T hp h1 (by linarith), h4⟩

omit [Fintype (Tl l g B)] in
/-- the steps over the sides of a box -/
theorem box_steps (hΛ : 0 ≤ Λ) (V : Tl l g B) : ((Xi P R (bx V).cells).card : ℝ) ≤ 4 * (Λ * V.1.sd l) := by
  have s0 := V.1.sd_pos S.l0
  have u := unit_le S.hm s0
  have h1 := H.locx S V
  have h2 := H.locy S V
  have hn := H.ne S V
  have ry : ∀ b, (bx V).y0 ≤ b → b < (bx V).y1 → (R.y0 ≤ b ∧ b < R.y1) ∧ V.1.Y l - 5 * V.1.sd l ≤ ps l R.y0 R.y1 b ∧ ps l R.y0 R.y1 b < V.1.Y l + V.1.sd l + 5 * V.1.sd l := by
    intro b b1 b2
    have b3 := (ps_le S.l0 S.ok.hy).2 b1
    have b4 := (ps_lt S.l0 S.ok.hy).2 b2
    exact ⟨⟨by omega, by omega⟩, by linarith [h2.2.1.1], by linarith [h2.2.2.2]⟩
  have rx : ∀ b, (bx V).x0 ≤ b → b < (bx V).x1 → (R.x0 ≤ b ∧ b < R.x1) ∧ V.1.X l - 5 * V.1.sd l ≤ ps l R.x0 R.x1 b ∧ ps l R.x0 R.x1 b < V.1.X l + V.1.sd l + 5 * V.1.sd l := by
    intro b b1 b2
    have b3 := (ps_le S.l0 S.ok.hx).2 b1
    have b4 := (ps_lt S.l0 S.ok.hx).2 b2
    exact ⟨⟨by omega, by omega⟩, by linarith [h1.2.1.1], by linarith [h1.2.2.2]⟩
  refine Xi_le (H.sub_R S V) (by positivity) ?_ ?_ ?_ ?_ <;> rintro ⟨x, hx, e⟩ <;> rw [Rct.mem_cells] at hx
  · rcases H.gx V _ (Or.inl rfl) with h | h | h
    · omega
    · omega
    · exact h _ _ ry
  · rcases H.gx V _ (Or.inr rfl) with h | h | h
    · omega
    · omega
    · exact h _ _ ry
  · rcases H.gy V _ (Or.inl rfl) with h | h | h
    · omega
    · omega
    · exact h _ _ rx
  · rcases H.gy V _ (Or.inr rfl) with h | h | h
    · omega
    · omega
    · exact h _ _ rx

omit [Fintype (Tl l g B)] in
/-- the same for steps into the box -/
theorem box_steps' (hΛ : 0 ≤ Λ) (V : Tl l g B) : (((Xi P R (bx V).cells).image fun t => (t.1, t.2.2, t.2.1)).card : ℝ) ≤ 4 * (Λ * V.1.sd l) :=
  (Nat.cast_le.2 Finset.card_image_le).trans (H.box_steps S hΛ V)

end Bxs

variable [Fintype (Tl l g B)]

/-- the steps near `W` that change the owner or leave `R` -/
def Sw (P : Pic G C0) (R : Rct) (bx : Tl l g B → Rct) (W : Tl l g B) : Finset (Sym2 N × Cell × Cell) :=
  P.St.filter fun t => InW R l W.1 (W.1.sd l) t.2.1 ∧ (t.2.2 ∉ R.cells ∨ own bx t.2.1 ≠ own bx t.2.2)

namespace Bxs

variable {Λ : ℝ} {bx : Tl l g B → Rct} (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx)
include S H

/-- **Few steps change the owner.** -/
theorem Sw_le (hΛ : 0 ≤ Λ) (hκ : 0 ≤ κc) (W : Tl l g B) : ((Sw P R bx W).card : ℝ) ≤ (1024 * Λ + 9 * κc) * W.1.sd l := by
  have w0 := W.1.sd_pos S.l0
  have u := unit_le S.hm w0
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = R.cells.filter fun x => InW R l W.1 (W.1.sd l) x := ⟨_, rfl⟩
  have h1 : Sw P R bx W ⊆ (Z.biUnion fun x => P.St.filter fun t => t.2.1 = x ∧ t.2.2 ∉ R.cells) ∪ (nt W 3).biUnion fun V => Xi P R (bx V).cells ∪ (Xi P R (bx V).cells).image fun t => (t.1, t.2.2, t.2.1) := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
    by_cases h : t.2.2 ∈ R.cells
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ?_)
      have h4 := h3.resolve_left (not_not.2 h)
      obtain ⟨V, hV⟩ := H.own_some S h2.1
      obtain ⟨V', hV'⟩ := H.own_some S h
      obtain ⟨p, p1, p2⟩ := clamp S.l0 W.1 w0.le h2.2.1 h2.2.2
      have hst : GridStep t.2.1 t.2.2 := P.step t.1 _ _ h1
      rcases own_step hV hV' (fun e => h4 (by rw [hV, hV', e])) with h5 | h5
      · exact ⟨V, (H.nt_box S p1 (own_spec hV).1 (by linarith)).1, Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h1, (own_spec hV).1, h5, h⟩)⟩
      · refine ⟨V', (H.nt_box S p1 (own_spec hV').1 ?_).1, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(t.1, t.2.2, t.2.1), Finset.mem_filter.2 ⟨P.symm _ _ _ h1, (own_spec hV').1, h5, h2.1⟩, rfl⟩)⟩
        have := pd_tri p (pos R l t.2.1) (pos R l t.2.2)
        have := S.step W hst
        linarith
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨_, by rw [hZ]; exact Finset.mem_filter.2 ⟨h2.1, h2⟩, Finset.mem_filter.2 ⟨h1, rfl, h⟩⟩)
  have h2 := (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le))
  have h3 : ((Sw P R bx W).card : ℝ) ≤ ((∑ x ∈ Z, xb P R x : ℕ) : ℝ) + ((∑ V ∈ nt W 3, (Xi P R (bx V).cells ∪ (Xi P R (bx V).cells).image fun t => (t.1, t.2.2, t.2.1)).card : ℕ) : ℝ) := by exact_mod_cast h2
  have h4 := S.c_win W hκ (Z := Z) (fun x hx => by rw [hZ] at hx; exact (Finset.mem_filter.1 hx).2)
  have h5 : ((∑ V ∈ nt W 3, (Xi P R (bx V).cells ∪ (Xi P R (bx V).cells).image fun t => (t.1, t.2.2, t.2.1)).card : ℕ) : ℝ) ≤ (nt W 3).card • (16 * Λ * W.1.sd l) := by
    push_cast
    refine Finset.sum_le_card_nsmul _ _ _ fun V hV => ?_
    have h6 : V.1.sd l ≤ 2 * W.1.sd l := by
      obtain ⟨-, U, hU, hV'⟩ := Finset.mem_filter.1 hV
      obtain ⟨hU, -⟩ := Finset.mem_filter.1 hU
      obtain ⟨⟨a, b⟩, h7, rfl⟩ := Finset.mem_image.1 hU
      obtain ⟨k1, k2⟩ := Finset.mem_product.1 h7
      have hs := sd_add (l := l) W.1 1 a b
      have key : ∀ i a : ℕ, a ∈ Finset.Ico (i * 2 ^ 1 - 3) (i * 2 ^ 1 + 2 ^ 1 + 3) → i * W.1.sd l - 3 / 2 * W.1.sd l ≤ a * (W.1.sd l / 2) ∧ a * (W.1.sd l / 2) < i * W.1.sd l + W.1.sd l + 3 / 2 * W.1.sd l := by
        intro i a ha
        rw [Finset.mem_Ico] at ha
        have a1 : (i : ℝ) * 2 ≤ a + 3 := by exact_mod_cast (by omega : i * 2 ≤ a + 3)
        have a2 : (a : ℝ) + 1 ≤ i * 2 + 2 + 3 := by exact_mod_cast (by omega : a + 1 ≤ i * 2 + 2 + 3)
        constructor <;> nlinarith
      obtain ⟨p, p1, p2⟩ := clamp S.l0 W.1 (d := 3 / 2 * W.1.sd l) (by positivity) (p := ((⟨W.1.j + 1, a, b⟩ : Dq).X l, (⟨W.1.j + 1, a, b⟩ : Dq).Y l)) (by
        have := key _ _ k1
        unfold X; rw [hs]; simp only; rw [pow_one]; exact this) (by
        have := key _ _ k2
        unfold Y; rw [hs]; simp only; rw [pow_one]; exact this)
      have v0 := V.1.sd_pos S.l0
      exact (S.T.cmp p1 hV' (by linarith)).2
    have h7 : (((Xi P R (bx V).cells ∪ (Xi P R (bx V).cells).image fun t => (t.1, t.2.2, t.2.1)).card : ℕ) : ℝ) ≤ (Xi P R (bx V).cells).card + ((Xi P R (bx V).cells).image fun t => (t.1, t.2.2, t.2.1)).card := by exact_mod_cast Finset.card_union_le _ _
    have h8 := H.box_steps S hΛ V
    have h9 := H.box_steps' S hΛ V
    have h10 : Λ * V.1.sd l ≤ Λ * (2 * W.1.sd l) := mul_le_mul_of_nonneg_left h6 hΛ
    linarith
  have h6 : ((nt W 3).card : ℝ) ≤ 64 := by exact_mod_cast nt_card S.T W 3
  rw [nsmul_eq_mul] at h5
  have h7 : ((nt W 3).card : ℝ) * (16 * Λ * W.1.sd l) ≤ 64 * (16 * Λ * W.1.sd l) := mul_le_mul_of_nonneg_right h6 (by positivity)
  linarith

/-- the cells of a tile -/
def _root_.PlanarLayout.wt (R : Rct) (bx : Tl l g B → Rct) (W : Tl l g B) : Finset Cell := R.cells.filter fun x => own bx x = some W

omit H in
theorem mem_wt {W : Tl l g B} {x : Cell} : x ∈ wt R bx W ↔ x ∈ R.cells ∧ own bx x = some W := by unfold wt; exact Finset.mem_filter

theorem wt_box {W : Tl l g B} {x : Cell} (hx : x ∈ wt R bx W) : x ∈ (bx W).cells := (own_spec (Finset.mem_filter.1 hx).2).1

/-- the middle of a tile belongs to it -/
theorem wt_core {W : Tl l g B} {x : Cell} (hx : InW R l W.1 (-(232 * (W.1.sd l / 2 ^ m))) x) : x ∈ wt R bx W := by
  have w0 := W.1.sd_pos S.l0
  have u := unit_le S.hm w0
  obtain ⟨h1, h2, h3⟩ := hx
  have hp : W.1.Mem l (pos R l x) := ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith [h3.1], by linarith [h3.2]⟩
  refine Finset.mem_filter.2 ⟨h1, own_only (H.of_mem S W hp) fun V hV => ?_⟩
  obtain ⟨-, h4, h5⟩ := H.nt_box S hp hV (by unfold pd; simp only [sub_self, abs_zero, max_self]; positivity)
  obtain ⟨q, q1, q2⟩ := H.close S V hV
  have e : V.1.sd l / 2 ^ m ≤ 2 * (W.1.sd l / 2 ^ m) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h5 (by positivity)
  have d1 := abs_le.1 ((le_max_left _ _).trans q2 : |q.1 - (pos R l x).1| ≤ _)
  have d2 := abs_le.1 ((le_max_right _ _).trans q2 : |q.2 - (pos R l x).2| ≤ _)
  exact V.uniq S.T q1 ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, by linarith [h3.1], by linarith [h3.2]⟩

/-- **The size of a tile.** -/
theorem wt_n (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (W : Tl l g B) : (1 - 464 / 2 ^ m) ^ 2 * (1 - δ) * W.1.sd l ^ 2 ≤ lam ^ 2 * P.n (wt R bx W) ∧ lam ^ 2 * P.n (wt R bx W) ≤ (1 + 230 / 2 ^ m) ^ 2 * (1 + δ) * W.1.sd l ^ 2 := by
  have hm : 16384 ≤ 2 ^ m := by exact_mod_cast two_m S.hm
  constructor
  · have := S.n_lo W hδ1 (r := 232) (by omega) (Z := wt R bx W) fun x hx => H.wt_core S (by push_cast at hx; exact hx)
    push_cast at this; norm_num at this ⊢; exact this
  · have := S.n_up W hδ (r := 115) (by omega) (Z := wt R bx W) fun x hx => by push_cast; exact H.inw S W (H.wt_box S hx)
    push_cast at this; norm_num at this ⊢; exact this

end Bxs

end PlanarLayout
