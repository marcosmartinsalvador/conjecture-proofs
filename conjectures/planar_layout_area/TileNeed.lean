import conjectures.planar_layout_area.TileBag

/-! The need of the bag of a tile. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

/-- the numbers of a stage are small -/
structure Tn (c δw k Γ M lam Λ κc K δ ε L CL U : ℝ) (m : ℕ) : Prop where
  c0 : 0 < c
  k0 : 0 ≤ k
  Λ0 : 0 ≤ Λ
  κ0 : 0 ≤ κc
  K0 : 0 ≤ K
  l0 : 0 < lam
  M0 : 0 ≤ M
  hL : 1 ≤ L
  hCL : 0 ≤ CL
  hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L
  Γ0 : 0 < Γ
  e0 : 0 < ε
  e1 : ε ≤ 1 / 1000
  e2 : 10 * ε ≤ δw
  e3 : ε ≤ c / 60
  v : Γ * (K * Λ + 9 * κc) ≤ ε
  q : 100 / c * (k + K * Λ + 9 * κc + Λ) ≤ ε / 2
  w : 400 / c ≤ ε * Γ
  g6 : 2 * 10 ^ 6 / c ^ 2 ≤ Γ
  lo : 1 - ε ≤ (1 - 464 / 2 ^ m) ^ 2 * (1 - δ)
  hi : (1 + 230 / 2 ^ m) ^ 2 * (1 + δ) ≤ 1 + ε
  p : M * (2 + 2 * CL) * √L ≤ ε * lam
  d0 : 0 ≤ δ
  d1 : δ ≤ 1

theorem hb_num {c ε b σ a : ℝ} (c0 : 0 < c) (e3 : ε ≤ c / 60) (s0 : 0 < σ) (hq : 100 / c * b ≤ ε * σ) (h : σ ^ 2 / 2 ≤ a) : b ≤ c ^ 2 / 2000 * √a := by
  have h1 : 7 / 10 * σ ≤ √a := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg σ])
  have h2 : b = c / 100 * (100 / c * b) := by field_simp
  have h3 : ε * σ ≤ c / 60 * σ := by gcongr
  have h4 : c ^ 2 / 2000 * (7 / 10 * σ) ≤ c ^ 2 / 2000 * √a := by gcongr
  have h5 : c / 100 * (100 / c * b) ≤ c / 100 * (c / 60 * σ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h6 : 0 < c ^ 2 * σ := by positivity
  rw [h2]; nlinarith

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ θ K Λ : ℝ} {m : ℕ} {B : Finset Dq} [Fintype (Tl l g B)] {bx : Tl l g B → Rct} {F : Tl l g B → Finset Rct}
  {c k δw Γ M ε L CL U c5 : ℝ}

/-- the bounds that both kinds of tiles need -/
theorem Tn.base (T : Tn c δw k Γ M lam Λ κc K δ ε L CL U m) (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx) (hF : ∀ W, Tsk P R bx θ K Λ W (F W)) (W : Tl l g B) (uR : P.n R.cells ≤ U) (one : 1 ≤ Λ * W.1.sd l) :
    (1 - ε) * W.1.sd l ^ 2 ≤ (lam * √(bN P (rs (F W)))) ^ 2 ∧ (lam * √(bN P (rs (F W)))) ^ 2 ≤ (1 + ε) * W.1.sd l ^ 2 ∧ Γ * bG P (rs (F W)) ≤ ε * W.1.sd l ∧ lam * M * bP P c5 L (rs (F W)) ≤ ε * (lam * √(bN P (rs (F W)))) ^ 2 ∧
      100 / c * (k * W.1.sd l + bG P (rs (F W)) + 1) ≤ ε / 2 * W.1.sd l := by
  have c0 := T.c0
  have Γ0 := T.Γ0
  have w0 := W.1.sd_pos S.l0
  obtain ⟨h1, h2⟩ := H.wt_n S T.d0 T.d1 W
  have e : (lam * √(bN P (rs (F W)))) ^ 2 = lam ^ 2 * bN P (rs (F W)) := by rw [mul_pow, Real.sq_sqrt (bN_nonneg _)]
  have hG : bG P (rs (F W)) ≤ (K * Λ + 9 * κc) * W.1.sd l := by linarith [Bxs.bGF hF W, H.xw_le S T.κ0 W]
  rw [e, Bxs.bNF hF W]
  refine ⟨le_trans (mul_le_mul_of_nonneg_right T.lo (by positivity)) h1, h2.trans (mul_le_mul_of_nonneg_right T.hi (by positivity)), ?_, ?_, ?_⟩
  · calc Γ * bG P (rs (F W)) ≤ Γ * ((K * Λ + 9 * κc) * W.1.sd l) := by gcongr
      _ = Γ * (K * Λ + 9 * κc) * W.1.sd l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right T.v w0.le
  · rw [← Bxs.bNF hF W]
    exact lamP_small T.hL T.hU T.hCL T.l0.le T.M0 T.p (Bxs.bagF hF (ζ := 0) uR W)
  · calc 100 / c * (k * W.1.sd l + bG P (rs (F W)) + 1) ≤ 100 / c * (k * W.1.sd l + (K * Λ + 9 * κc) * W.1.sd l + Λ * W.1.sd l) := by gcongr
      _ = 100 / c * (k + K * Λ + 9 * κc + Λ) * W.1.sd l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right T.q w0.le

/-- the bound for the need of a tile and its pieces, summed up later -/
def tb (P : Pic G C0) (R : Rct) (bx : Tl l g B → Rct) (F : Tl l g B → Finset Rct) (c k Γ lam M c5 L Λ K : ℝ) (W : Tl l g B) : ℝ :=
  lam ^ 2 * bN P (rs (F W)) + lam * M * bP P c5 L (rs (F W)) + (35 / 10 * Γ * (K * Λ) + 160 / c * (k + K * Λ + Λ)) * W.1.sd l ^ 2 + (35 / 10 * Γ + 160 / c) * (l / 2) * xw P R bx W

/-- the two forms of the bound -/
theorem tb_ge (T : Tn c δw k Γ M lam Λ κc K δ ε L CL U m) (S : Stg P R l g δ lam κc ρ m B) (hF : ∀ W, Tsk P R bx θ K Λ W (F W)) (W : Tl l g B) (one : 1 ≤ Λ * W.1.sd l) :
    (lam * √(bN P (rs (F W)))) ^ 2 + lam * M * bP P c5 L (rs (F W)) + 35 / 10 * W.1.sd l * (Γ * bG P (rs (F W))) + 16 / 10 * (100 / c * (k * W.1.sd l + bG P (rs (F W)) + 1)) * W.1.sd l ≤ tb P R bx F c k Γ lam M c5 L Λ K W := by
  have c0 := T.c0
  have Γ0 := T.Γ0
  have w0 := W.1.sd_pos S.l0
  have hh := S.half W
  have x0 := xw_nonneg (P := P) (R := R) (bx := bx) W
  have e : (lam * √(bN P (rs (F W)))) ^ 2 = lam ^ 2 * bN P (rs (F W)) := by rw [mul_pow, Real.sq_sqrt (bN_nonneg _)]
  have hG := Bxs.bGF hF W
  rw [e]
  have T1 := T.k0
  have T2 := T.Λ0
  have T3 := T.K0
  unfold tb
  obtain ⟨s, hs⟩ : ∃ s, W.1.sd l = s := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, xw P R bx W = x := ⟨_, rfl⟩
  rw [hs] at one w0 hh hG ⊢; rw [hx] at x0 hG ⊢
  have a1 : 35 / 10 * s * (Γ * bG P (rs (F W))) ≤ 35 / 10 * s * (Γ * (K * Λ * s + x)) := by gcongr
  have a2 : 16 / 10 * (100 / c * (k * s + bG P (rs (F W)) + 1)) * s ≤ 16 / 10 * (100 / c * (k * s + (K * Λ * s + x) + Λ * s)) * s := by gcongr
  have a3 : (35 / 10 * Γ + 160 / c) * s * x ≤ (35 / 10 * Γ + 160 / c) * (l / 2) * x := by gcongr
  have a4 : 16 / 10 * (100 / c * (k * s + (K * Λ * s + x) + Λ * s)) * s = 160 / c * (k + K * Λ + Λ) * s ^ 2 + 160 / c * s * x := by ring
  have a5 : 35 / 10 * s * (Γ * (K * Λ * s + x)) = 35 / 10 * Γ * (K * Λ) * s ^ 2 + 35 / 10 * Γ * s * x := by ring
  linarith

/-- **Tiles without a rider.** -/
theorem Tn.tileA (T : Tn c δw k Γ M lam Λ κc K δ ε L CL U m) (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx) (hF : ∀ W, Tsk P R bx θ K Λ W (F W)) {a gw : Tl l g B → ℝ} (W : Tl l g B) (ea : a W = need P Γ lam M c5 L (rs (F W))) (eg : gw W = bG P (rs (F W)))
    (uR : P.n R.cells ≤ U) (one : 1 ≤ Λ * W.1.sd l) :
    0 < a W ∧ k * W.1.sd l + gw W + 1 ≤ c ^ 2 / 2000 * √(a W) ∧ |yy c k a gw W - W.1.sd l ^ 2| ≤ δw * W.1.sd l ^ 2 ∧ yy c k a gw W ≤ tb P R bx F c k Γ lam M c5 L Λ K W ∧ lam ^ 2 * bN P (rs (F W)) ≤ yy c k a gw W := by
  have c0 := T.c0
  have Γ0 := T.Γ0
  have k0 := T.k0
  have w0 := W.1.sd_pos S.l0
  have G0 := bG_nonneg (P := P) (rs (F W))
  have p0 := bP_nonneg (P := P) (c5 := c5) T.hL (Bxs.bagF hF (L := L) (ζ := 0) uR W)
  have M0 := T.M0
  have l0 := T.l0
  have e0 := T.e0
  obtain ⟨h1, h2, h3, h4, h5⟩ := T.base (c5 := c5) S H hF W uR one
  have q0 : 0 ≤ 100 / c * (k * W.1.sd l + bG P (rs (F W)) + 1) := by positivity
  have h6 : 100 / c * (k * W.1.sd l + bG P (rs (F W)) + 1) ≤ ε * W.1.sd l := h5.trans (by nlinarith [mul_pos e0 w0])
  obtain ⟨t1, t2, t3, t4⟩ := tile_num w0 (by positivity) e0.le T.e1 h1 h2 (by positivity) h3 (by positivity) h4 q0 h6
  have tg := tb_ge (c5 := c5) T S hF W one
  have ey : yy c k a gw W = (lam * √(bN P (rs (F W))) + Γ * bG P (rs (F W))) ^ 2 + lam * M * bP P c5 L (rs (F W)) + 100 / c * (k * W.1.sd l + bG P (rs (F W)) + 1) * √((lam * √(bN P (rs (F W))) + Γ * bG P (rs (F W))) ^ 2 + lam * M * bP P c5 L (rs (F W))) := by
    unfold yy cutCost; rw [ea, eg]; rfl
  have s2 : 0 < W.1.sd l ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ea]; unfold need; linarith
  · rw [ea, eg]; exact hb_num c0 T.e3 w0 h6 t1
  · rw [ey]; exact t2.trans (mul_le_mul_of_nonneg_right T.e2 s2.le)
  · rw [ey]
    refine t3.trans (le_trans ?_ tg)
    have x1 : 0 ≤ W.1.sd l * (Γ * bG P (rs (F W))) := by positivity
    have x2 : 0 ≤ 100 / c * (k * W.1.sd l + bG P (rs (F W)) + 1) * W.1.sd l := by positivity
    linarith
  · rw [ey]; refine le_trans (le_of_eq ?_) t4
    rw [mul_pow, Real.sq_sqrt (bN_nonneg _)]

/-- **The corner tile with the rider `Z`.** -/
theorem Tn.tileB (T : Tn c δw k Γ M lam Λ κc K δ ε L CL U m) (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx) (hF : ∀ W, Tsk P R bx θ K Λ W (F W)) {Z : Finset Itm} {ζ : ℝ} (bZ : Bag P L ζ U Z) {a gw : Tl l g B → ℝ} (W : Tl l g B) (dj : Disjoint (rs (F W)) Z)
    (ea : a W = need P Γ lam M c5 L (rs (F W) ∪ Z)) (eg : gw W = bG P (rs (F W)) + 2 * bG P Z) (uR : P.n R.cells ≤ U) (one : 1 ≤ Λ * W.1.sd l) (hz : need P Γ lam M c5 L Z ≤ 3 / 10 * W.1.sd l ^ 2) :
    (0 < a W ∧ k * W.1.sd l + gw W + 1 ≤ c ^ 2 / 2000 * √(a W) ∧ W.1.sd l ^ 2 / 2 ≤ yy c k a gw W ∧ yy c k a gw W ≤ 25 / 10 * W.1.sd l ^ 2) ∧
      yy c k a gw W ≤ tb P R bx F c k Γ lam M c5 L Λ K W + (lam ^ 2 * bN P Z + (Γ * bG P Z) ^ 2 + lam * M * bP P c5 L Z) + 12 / 10 * l * (Γ * bG P Z) ∧ lam ^ 2 * bN P (rs (F W)) + lam ^ 2 * bN P Z ≤ yy c k a gw W ∧ bG P Z ≤ c ^ 2 / 10 ^ 6 * W.1.sd l := by
  have c0 := T.c0
  have Γ0 := T.Γ0
  have k0 := T.k0
  have w0 := W.1.sd_pos S.l0
  have G0 := bG_nonneg (P := P) (rs (F W))
  have GZ := bG_nonneg (P := P) Z
  have p0 := bP_nonneg (P := P) (c5 := c5) T.hL (Bxs.bagF hF (L := L) (ζ := 0) uR W)
  have pZ := bP_nonneg (P := P) (c5 := c5) T.hL bZ
  have M0 := T.M0
  have l0 := T.l0
  have e0 := T.e0
  have e1 := T.e1
  have n1 := bN_nonneg (P := P) (rs (F W))
  have n2 := bN_nonneg (P := P) Z
  obtain ⟨h1, h2, h3, h4, h5⟩ := T.base (c5 := c5) S H hF W uR one
  have s2 : 0 < W.1.sd l ^ 2 := by positivity
  have hw : Γ * bG P Z ≤ 548 / 1000 * W.1.sd l := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h7 : (Γ * bG P Z) ^ 2 ≤ (lam * √(bN P Z) + Γ * bG P Z) ^ 2 := by gcongr; linarith [mul_nonneg l0.le (Real.sqrt_nonneg (bN P Z))]
    have h8 : 0 ≤ lam * M * bP P c5 L Z := by positivity
    unfold need at hz
    rw [mul_pow]; linarith
  have q0 : 0 ≤ 100 / c * (k * W.1.sd l + (bG P (rs (F W)) + 2 * bG P Z) + 1) := by positivity
  have h9 : 200 / c * bG P Z ≤ ε / 2 * (Γ * bG P Z) := by
    calc 200 / c * bG P Z = 1 / 2 * (400 / c) * bG P Z := by ring
      _ ≤ 1 / 2 * (ε * Γ) * bG P Z := by have := T.w; gcongr
      _ = _ := by ring
  have eq0 : 100 / c * (k * W.1.sd l + (bG P (rs (F W)) + 2 * bG P Z) + 1) = 100 / c * (k * W.1.sd l + bG P (rs (F W)) + 1) + 200 / c * bG P Z := by ring
  have h10 : ε / 2 * (Γ * bG P Z) ≤ ε / 2 * W.1.sd l := by gcongr; linarith
  have h6 : 100 / c * (k * W.1.sd l + (bG P (rs (F W)) + 2 * bG P Z) + 1) ≤ ε * W.1.sd l := by rw [eq0]; linarith
  have hr : (lam * √(bN P (rs (F W)) + bN P Z)) ^ 2 = (lam * √(bN P (rs (F W)))) ^ 2 + (lam * √(bN P Z)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt n1, Real.sq_sqrt n2, Real.sq_sqrt (by linarith)]; ring
  obtain ⟨t1, t2, t3, t4⟩ := tile0_num w0 (by positivity) e0.le e1 h1 h2 (by positivity) h3 (by positivity) h4 q0 h6 (u := lam * √(bN P Z)) (w := Γ * bG P Z) (pz := lam * M * bP P c5 L Z) (by positivity) (by positivity) (by positivity) hz (by positivity) hr
  have tg := tb_ge (c5 := c5) T S hF W one
  have ey : a W = (lam * √(bN P (rs (F W)) + bN P Z) + (Γ * bG P (rs (F W)) + Γ * bG P Z)) ^ 2 + (lam * M * bP P c5 L (rs (F W)) + lam * M * bP P c5 L Z) := by
    rw [ea]; unfold need; rw [bN_union dj, bG_union dj, bP_union dj]; ring
  have ez : yy c k a gw W = (lam * √(bN P (rs (F W)) + bN P Z) + (Γ * bG P (rs (F W)) + Γ * bG P Z)) ^ 2 + (lam * M * bP P c5 L (rs (F W)) + lam * M * bP P c5 L Z) + 100 / c * (k * W.1.sd l + (bG P (rs (F W)) + 2 * bG P Z) + 1) * √((lam * √(bN P (rs (F W)) + bN P Z) + (Γ * bG P (rs (F W)) + Γ * bG P Z)) ^ 2 + (lam * M * bP P c5 L (rs (F W)) + lam * M * bP P c5 L Z)) := by
    unfold yy cutCost; rw [ey, eg]
  have en : (lam * √(bN P Z)) ^ 2 = lam ^ 2 * bN P Z := by rw [mul_pow, Real.sq_sqrt n2]
  have en' : (lam * √(bN P (rs (F W)))) ^ 2 = lam ^ 2 * bN P (rs (F W)) := by rw [mul_pow, Real.sq_sqrt n1]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [ey]; linarith
  · rw [eg]; rw [← ey] at t1; exact hb_num c0 T.e3 w0 h6 t1
  · rw [ez]
    exact t1.trans (le_add_of_nonneg_right (mul_nonneg q0 (Real.sqrt_nonneg _)))
  · rw [ez]; exact t2
  · rw [ez]
    refine t3.trans ?_
    rw [eq0, en]
    have hh := S.half W
    have x1 : 24 / 10 * W.1.sd l * (Γ * bG P Z) ≤ 24 / 10 * (l / 2) * (Γ * bG P Z) := by gcongr
    have x2 : 16 / 10 * (200 / c * bG P Z) * W.1.sd l ≤ 16 / 10 * (ε / 2 * (Γ * bG P Z)) * W.1.sd l := by gcongr
    have x3 : ε * (W.1.sd l * (Γ * bG P Z)) ≤ 1 / 1000 * (W.1.sd l * (Γ * bG P Z)) := by gcongr
    have x4 : 0 ≤ W.1.sd l * (Γ * bG P Z) := by positivity
    linarith
  · rw [ez, ← en, ← en']; exact t4
  · have h11 : 2 * 10 ^ 6 / c ^ 2 * bG P Z ≤ 548 / 1000 * W.1.sd l := (mul_le_mul_of_nonneg_right T.g6 GZ).trans hw
    have h12 : bG P Z = c ^ 2 / (2 * 10 ^ 6) * (2 * 10 ^ 6 / c ^ 2 * bG P Z) := by field_simp
    rw [h12]
    calc c ^ 2 / (2 * 10 ^ 6) * (2 * 10 ^ 6 / c ^ 2 * bG P Z) ≤ c ^ 2 / (2 * 10 ^ 6) * (548 / 1000 * W.1.sd l) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ c ^ 2 * W.1.sd l := by positivity
        linarith

end PlanarLayout
