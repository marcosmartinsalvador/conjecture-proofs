import conjectures.planar_layout_area.Zone

/-! The boxes of the tiles: tiles moved outwards to good lines. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

/-- a good line for one side of a tile -/
theorem side_ex {N : Type*} {G : SimpleGraph N} {C0 : ℝ} (P : Pic G C0) (hC : 0 ≤ C0) {l : ℝ} (hl : 0 < l) {x0 x1 y0 y1 : ℤ} (hx : x0 < x1) (hy : y0 < y1) {s : ℝ} {m : ℕ} (hm : 14 ≤ m) {i k n : ℕ} (hi : i < n) (hn : n * s = l) (s0 : 0 < s)
    (hw : 8 * 2 ^ m * l ≤ s * (x1 - x0)) {α β M Λ : ℝ} (hM : ∀ Z : Finset Cell, (∀ x ∈ Z, ((x0 ≤ x.1 ∧ x.1 < x1) ∧ i * s - s ≤ ps l x0 x1 x.1 ∧ ps l x0 x1 x.1 < i * s + s + s) ∧ (y0 ≤ x.2 ∧ x.2 < y1) ∧ α ≤ ps l y0 y1 x.2 ∧ ps l y0 y1 x.2 < β) → P.s Z ≤ M)
    (hΛ : C0 * (2 * M * l * 2 ^ m / (s * (x1 - x0)) + 1) ≤ Λ) (r : Bool) :
    ∃ a, Zn l m x0 x1 s i k n r a ∧ (a = x0 ∨ a = x1 ∨ ∀ c d, (∀ b, c ≤ b → b < d → (y0 ≤ b ∧ b < y1) ∧ α ≤ ps l y0 y1 b ∧ ps l y0 y1 b < β) → (P.vx (a - 1) c d : ℝ) ≤ Λ) := by
  have hm0 : (0 : ℝ) < 2 ^ m := by positivity
  have hm1 : (16384 : ℝ) ≤ 2 ^ m := by
    calc (16384 : ℝ) = 2 ^ 14 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hm
  obtain ⟨b0, b1, hb, hb'⟩ := rows hl hy α β
  obtain ⟨w, hw'⟩ : ∃ w, w = s / 2 ^ m := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw']; positivity
  have ws : s = 2 ^ m * w := by rw [hw']; field_simp
  have ws' : 16384 * w ≤ s := by rw [ws]; nlinarith
  have z1 := zo_le k
  have zz : 100 * w ≤ zo k * w ∧ zo k * w ≤ 114 * w := ⟨by nlinarith, by nlinarith⟩
  have h8 : 8 * l ≤ w * (x1 - x0) := by
    rw [ws] at hw
    have : 2 ^ m * (8 * l) ≤ 2 ^ m * (w * (x1 - x0)) := by linarith
    exact le_of_mul_le_mul_left this hm0
  have fin : ∀ u, 0 < u → u + w ≤ l → i * s - s ≤ u → u + w ≤ i * s + s + s → ∃ a, (u ≤ ps l x0 x1 a ∧ ps l x0 x1 a < u + w) ∧ ∀ c d, (∀ b, c ≤ b → b < d → (y0 ≤ b ∧ b < y1) ∧ α ≤ ps l y0 y1 b ∧ ps l y0 y1 b < β) → (P.vx (a - 1) c d : ℝ) ≤ Λ := by
    intro u u0 u1 u2 u3
    obtain ⟨a, a1, a2, a3⟩ := zone P hC hl hx (u := u) (w := w) u0 u1 h8 hb (M := M) (fun Z hZ => hM Z fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hZ x hx
      exact ⟨⟨h1.1, by linarith [h1.2.1], by linarith [h1.2.2]⟩, (hb' _).1 ⟨h2, h3⟩⟩)
    refine ⟨a, ⟨a1, a2⟩, fun c d h => ?_⟩
    have e : 2 * M * l / (w * (x1 - x0)) = 2 * M * l * 2 ^ m / (s * (x1 - x0)) := by rw [ws]; field_simp
    rw [e] at a3
    refine le_trans ?_ (a3.trans hΛ)
    unfold Pic.vx
    refine Nat.cast_le.2 (Finset.card_le_card fun t ht => ?_)
    obtain ⟨t1, t2, t3, t4, t5⟩ := Finset.mem_filter.1 ht
    have := (hb' _).2 (h _ t4 t5)
    exact Finset.mem_filter.2 ⟨t1, t2, t3, this⟩
  have hn' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  cases r
  · by_cases h0 : i = 0
    · exact ⟨x0, Or.inl ⟨h0, rfl⟩, Or.inl rfl⟩
    · have h1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero h0
      have h2 : s ≤ i * s := by nlinarith
      have h3 : i * s + s ≤ l := by rw [← hn]; nlinarith
      obtain ⟨a, a1, a2⟩ := fin (i * s - (zo k + 1) * w) (by linarith) (by linarith) (by linarith) (by linarith)
      exact ⟨a, Or.inr ⟨Nat.pos_of_ne_zero h0, by rw [← hw']; exact a1.1, by rw [← hw']; linarith [a1.2]⟩, Or.inr (Or.inr a2)⟩
  · by_cases h0 : i + 1 = n
    · exact ⟨x1, Or.inl ⟨h0, rfl⟩, Or.inr (Or.inl rfl)⟩
    · have h1 : (i : ℝ) + 1 + 1 ≤ n := by exact_mod_cast (by omega : i + 1 + 1 ≤ n)
      have h2 : 0 ≤ i * s := by positivity
      have h3 : i * s + s + s ≤ l := by rw [← hn]; nlinarith
      obtain ⟨a, a1, a2⟩ := fin (i * s + s + zo k * w) (by linarith) (by linarith) (by linarith) (by linarith)
      exact ⟨a, Or.inr ⟨by omega, by rw [← hw']; exact a1.1, by rw [← hw']; linarith [a1.2]⟩, Or.inr (Or.inr a2)⟩

/-- where a line of a tile is -/
theorem Zn.loc {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 14 ≤ m) {x0 x1 : ℤ} (hx : x0 < x1) {s : ℝ} (s0 : 0 < s) {i k n : ℕ} (hn : n * s = l) (hi : i < n) {r : Bool} {a : ℤ} (h : Zn l m x0 x1 s i k n r a) :
    (x0 ≤ a ∧ a ≤ x1) ∧ (r = false → i * s - 115 * (s / 2 ^ m) ≤ ps l x0 x1 a ∧ ps l x0 x1 a ≤ i * s) ∧ (r = true → i * s + s ≤ ps l x0 x1 a ∧ ps l x0 x1 a ≤ i * s + s + 115 * (s / 2 ^ m)) := by
  have hm1 : (16384 : ℝ) ≤ 2 ^ m := by
    calc (16384 : ℝ) = 2 ^ 14 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hm
  obtain ⟨w, hw⟩ : ∃ w, w = s / 2 ^ m := ⟨_, rfl⟩
  have w0 : 0 < w := by rw [hw]; positivity
  have ws : s = 2 ^ m * w := by rw [hw]; field_simp
  have ws' : 16384 * w ≤ s := by rw [ws]; nlinarith
  have z1 := zo_le k
  have zz : 100 * w ≤ zo k * w ∧ zo k * w ≤ 114 * w := ⟨by nlinarith, by nlinarith⟩
  have hn' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have h3 : i * s + s ≤ l := by rw [← hn]; nlinarith
  have i0 : 0 ≤ i * s := by positivity
  have e0 := ps0 l x0 x1
  have e1 := ps1 l hx
  unfold Zn at h
  rw [← hw] at h ⊢
  have lo : ∀ b, 0 ≤ ps l x0 x1 b → x0 ≤ b := fun b h => (ps_le hl hx).1 (by rw [e0]; exact h)
  have hi' : ∀ b, ps l x0 x1 b ≤ l → b ≤ x1 := fun b h => (ps_le hl hx).1 (by rw [e1]; exact h)
  cases r
  · simp only at h
    rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h4⟩
    · refine ⟨⟨le_rfl, hx.le⟩, fun _ => ?_, fun h => by cases h⟩
      rw [e0]; push_cast; constructor <;> linarith
    · have h1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
      have h5 : s ≤ i * s := by nlinarith
      exact ⟨⟨lo _ (by linarith), hi' _ (by linarith)⟩, fun _ => ⟨by linarith, by linarith⟩, fun h => by cases h⟩
  · simp only at h
    rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, h4⟩
    · refine ⟨⟨hx.le, le_rfl⟩, fun h => (by cases h), fun _ => ?_⟩
      have h1 : (i : ℝ) + 1 = n := by exact_mod_cast h1
      have : i * s + s = l := by rw [← hn, ← h1]; ring
      rw [e1]; constructor <;> linarith
    · have h1 : (i : ℝ) + 1 + 1 ≤ n := by exact_mod_cast h1
      have h5 : i * s + s + s ≤ l := by rw [← hn]; nlinarith
      exact ⟨⟨lo _ (by linarith), hi' _ (by linarith)⟩, fun h => (by cases h), fun _ => ⟨by linarith, by linarith⟩⟩

variable {N : Type*} {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ : ℝ} {m : ℕ} {B : Finset Dq}

/-- **The boxes.** -/
structure Bxs (P : Pic G C0) (R : Rct) (l g : ℝ) (m : ℕ) (B : Finset Dq) (Λ : ℝ) (bx : Tl l g B → Rct) : Prop where
  zx : ∀ V, Zn l m R.x0 R.x1 (V.1.sd l) V.1.i V.1.k (2 ^ V.1.j) false (bx V).x0 ∧ Zn l m R.x0 R.x1 (V.1.sd l) V.1.i V.1.k (2 ^ V.1.j) true (bx V).x1
  zy : ∀ V, Zn l m R.y0 R.y1 (V.1.sd l) V.1.k V.1.i (2 ^ V.1.j) false (bx V).y0 ∧ Zn l m R.y0 R.y1 (V.1.sd l) V.1.k V.1.i (2 ^ V.1.j) true (bx V).y1
  gx : ∀ V a, a = (bx V).x0 ∨ a = (bx V).x1 → a = R.x0 ∨ a = R.x1 ∨ ∀ c d, (∀ b, c ≤ b → b < d → (R.y0 ≤ b ∧ b < R.y1) ∧ V.1.Y l - 5 * V.1.sd l ≤ ps l R.y0 R.y1 b ∧ ps l R.y0 R.y1 b < V.1.Y l + V.1.sd l + 5 * V.1.sd l) → (P.vx (a - 1) c d : ℝ) ≤ Λ * V.1.sd l
  gy : ∀ V a, a = (bx V).y0 ∨ a = (bx V).y1 → a = R.y0 ∨ a = R.y1 ∨ ∀ c d, (∀ b, c ≤ b → b < d → (R.x0 ≤ b ∧ b < R.x1) ∧ V.1.X l - 5 * V.1.sd l ≤ ps l R.x0 R.x1 b ∧ ps l R.x0 R.x1 b < V.1.X l + V.1.sd l + 5 * V.1.sd l) → (P.swap.vx (a - 1) c d : ℝ) ≤ Λ * V.1.sd l

theorem sd_mul (l : ℝ) (Q : Dq) : ((2 ^ Q.j : ℕ) : ℝ) * Q.sd l = l := by unfold sd; push_cast; field_simp

theorem Stg.boxes (S : Stg P R l g δ lam κc ρ m B) (hC : 0 ≤ C0) {Λ : ℝ} (hΛ : ∀ W : Tl l g B, C0 * (484 * 2 ^ m * P.s R.cells * W.1.sd l / (l * R.wd) + 1) ≤ Λ * W.1.sd l ∧ C0 * (484 * 2 ^ m * P.s R.cells * W.1.sd l / (l * R.ht) + 1) ≤ Λ * W.1.sd l) :
    ∃ bx, Bxs P R l g m B Λ bx := by
  have hl := S.l0
  have wd0 : (0 : ℝ) < R.x1 - R.x0 := lt_of_lt_of_le one_pos S.ok.wd_pos
  have ht0 : (0 : ℝ) < R.y1 - R.y0 := lt_of_lt_of_le one_pos S.ok.ht_pos
  have hx : ∀ V : Tl l g B, ∀ r, ∃ a, Zn l m R.x0 R.x1 (V.1.sd l) V.1.i V.1.k (2 ^ V.1.j) r a ∧ (a = R.x0 ∨ a = R.x1 ∨ ∀ c d, (∀ b, c ≤ b → b < d → (R.y0 ≤ b ∧ b < R.y1) ∧ V.1.Y l - 5 * V.1.sd l ≤ ps l R.y0 R.y1 b ∧ ps l R.y0 R.y1 b < V.1.Y l + V.1.sd l + 5 * V.1.sd l) → (P.vx (a - 1) c d : ℝ) ≤ Λ * V.1.sd l) := by
    intro V r
    have s0 := V.1.sd_pos hl
    refine side_ex P hC hl S.ok.hx S.ok.hy S.hm (V.ins S.T).1 (sd_mul l V.1) s0 ((mul_le_mul_of_nonneg_right S.hρ hl.le).trans (S.res V).1) (M := 242 * P.s R.cells * (V.1.sd l / l) ^ 2) (fun Z hZ => S.s_win V fun x hx => ?_) (le_trans (le_of_eq ?_) (hΛ V).1) r
    · obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hZ x hx
      refine ⟨Rct.mem_cells.2 ⟨h1, h4⟩, ⟨?_, ?_⟩, h5, h6⟩ <;> unfold X pos <;> simp only <;> linarith
    · have := s0.ne'; have := hl.ne'; have := wd0.ne'
      unfold Rct.wd; field_simp; ring
  have hy : ∀ V : Tl l g B, ∀ r, ∃ a, Zn l m R.y0 R.y1 (V.1.sd l) V.1.k V.1.i (2 ^ V.1.j) r a ∧ (a = R.y0 ∨ a = R.y1 ∨ ∀ c d, (∀ b, c ≤ b → b < d → (R.x0 ≤ b ∧ b < R.x1) ∧ V.1.X l - 5 * V.1.sd l ≤ ps l R.x0 R.x1 b ∧ ps l R.x0 R.x1 b < V.1.X l + V.1.sd l + 5 * V.1.sd l) → (P.swap.vx (a - 1) c d : ℝ) ≤ Λ * V.1.sd l) := by
    intro V r
    have s0 := V.1.sd_pos hl
    refine side_ex P.swap hC hl S.ok.hy S.ok.hx S.hm (V.ins S.T).2 (sd_mul l V.1) s0 ((mul_le_mul_of_nonneg_right S.hρ hl.le).trans (S.res V).2) (M := 242 * P.s R.cells * (V.1.sd l / l) ^ 2) (fun Z hZ => ?_) (le_trans (le_of_eq ?_) (hΛ V).2) r
    · have e : P.swap.s Z = P.s (Z.image Prod.swap) := by
        have := P.swap.swap_s Z
        rw [Pic.swap_swap] at this; exact this.symm
      rw [e]
      refine S.s_win V fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hZ y hy
      refine ⟨Rct.mem_cells.2 ⟨h4, h1⟩, ⟨h5, h6⟩, ?_, ?_⟩ <;> unfold Y pos <;> simp only [Prod.snd_swap] <;> linarith
    · have := s0.ne'; have := hl.ne'; have := ht0.ne'
      unfold Rct.ht; field_simp; ring
  choose fx hfx using hx
  choose fy hfy using hy
  refine ⟨fun V => ⟨fx V false, fx V true, fy V false, fy V true⟩, ⟨fun V => ⟨(hfx V false).1, (hfx V true).1⟩, fun V => ⟨(hfy V false).1, (hfy V true).1⟩, ?_, ?_⟩⟩
  · rintro V a (rfl | rfl)
    · exact (hfx V false).2
    · exact (hfx V true).2
  · rintro V a (rfl | rfl)
    · exact (hfy V false).2
    · exact (hfy V true).2

namespace Bxs

variable {Λ : ℝ} {bx : Tl l g B → Rct} (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx)
include S H

theorem locx (V : Tl l g B) : (R.x0 ≤ (bx V).x0 ∧ (bx V).x1 ≤ R.x1) ∧ (V.1.X l - 115 * (V.1.sd l / 2 ^ m) ≤ ps l R.x0 R.x1 (bx V).x0 ∧ ps l R.x0 R.x1 (bx V).x0 ≤ V.1.X l) ∧ V.1.X l + V.1.sd l ≤ ps l R.x0 R.x1 (bx V).x1 ∧ ps l R.x0 R.x1 (bx V).x1 ≤ V.1.X l + V.1.sd l + 115 * (V.1.sd l / 2 ^ m) := by
  have s0 := V.1.sd_pos S.l0
  have h1 := (H.zx V).1.loc S.l0 S.hm S.ok.hx s0 (sd_mul l V.1) (V.ins S.T).1
  have h2 := (H.zx V).2.loc S.l0 S.hm S.ok.hx s0 (sd_mul l V.1) (V.ins S.T).1
  exact ⟨⟨h1.1.1, h2.1.2⟩, h1.2.1 rfl, h2.2.2 rfl⟩

theorem locy (V : Tl l g B) : (R.y0 ≤ (bx V).y0 ∧ (bx V).y1 ≤ R.y1) ∧ (V.1.Y l - 115 * (V.1.sd l / 2 ^ m) ≤ ps l R.y0 R.y1 (bx V).y0 ∧ ps l R.y0 R.y1 (bx V).y0 ≤ V.1.Y l) ∧ V.1.Y l + V.1.sd l ≤ ps l R.y0 R.y1 (bx V).y1 ∧ ps l R.y0 R.y1 (bx V).y1 ≤ V.1.Y l + V.1.sd l + 115 * (V.1.sd l / 2 ^ m) := by
  have s0 := V.1.sd_pos S.l0
  have h1 := (H.zy V).1.loc S.l0 S.hm S.ok.hy s0 (sd_mul l V.1) (V.ins S.T).2
  have h2 := (H.zy V).2.loc S.l0 S.hm S.ok.hy s0 (sd_mul l V.1) (V.ins S.T).2
  exact ⟨⟨h1.1.1, h2.1.2⟩, h1.2.1 rfl, h2.2.2 rfl⟩

/-- the box contains the tile -/
theorem of_mem (V : Tl l g B) {x : Cell} (hx : V.1.Mem l (pos R l x)) : x ∈ (bx V).cells := by
  obtain ⟨-, ⟨-, h1⟩, h2, -⟩ := H.locx S V
  obtain ⟨-, ⟨-, h3⟩, h4, -⟩ := H.locy S V
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  unfold pos at a1 a2 a3 a4; simp only at a1 a2 a3 a4
  exact Rct.mem_cells.2 ⟨⟨(ps_le S.l0 S.ok.hx).1 (by linarith), (ps_lt S.l0 S.ok.hx).1 (by linarith)⟩, (ps_le S.l0 S.ok.hy).1 (by linarith), (ps_lt S.l0 S.ok.hy).1 (by linarith)⟩

/-- the box is not much larger than the tile -/
theorem inw (V : Tl l g B) {x : Cell} (hx : x ∈ (bx V).cells) : InW R l V.1 (115 * (V.1.sd l / 2 ^ m)) x := by
  obtain ⟨⟨h0, h0'⟩, ⟨h1, -⟩, -, h2⟩ := H.locx S V
  obtain ⟨⟨h5, h5'⟩, ⟨h3, -⟩, -, h4⟩ := H.locy S V
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := Rct.mem_cells.1 hx
  refine ⟨Rct.mem_cells.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> unfold pos <;> simp only
  · exact h1.trans ((ps_le S.l0 S.ok.hx).2 a1)
  · exact lt_of_lt_of_le ((ps_lt S.l0 S.ok.hx).2 a2) h2
  · exact h3.trans ((ps_le S.l0 S.ok.hy).2 a3)
  · exact lt_of_lt_of_le ((ps_lt S.l0 S.ok.hy).2 a4) h4

end Bxs

end PlanarLayout
