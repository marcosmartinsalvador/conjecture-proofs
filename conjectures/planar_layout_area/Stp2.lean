import conjectures.planar_layout_area.Stp

/-! The step for a bag with a heavy rectangle. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct}
  {CL L c Γ lam M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g : ℝ} {m : ℕ} {η ζ ε2 U : ℝ}

theorem Cst.pos (Q : Cst C0 CL L c Γ lam M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g η ζ ε2 m) : 1 ≤ g ∧ θ ≤ 1 / 2 ∧ 0 < C1 ∧ 0 < K ∧ 0 < KL ∧ 0 < K2 := by
  have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have θ0 := Q.θ0
  have C01 := Q.C01
  have hg : 1 ≤ g := by rw [Q.hg]; linarith
  refine ⟨hg, Q.θ1.trans (div_le_self (by norm_num) h2), lt_of_lt_of_le (by positivity) Q.hC1, by rw [Q.hK]; positivity, by rw [Q.hKL]; positivity, by rw [Q.hK2]; positivity⟩

theorem Cst.θ3 (Q : Cst C0 CL L c Γ lam M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g η ζ ε2 m) : 691200 * θ ^ 2 ≤ 1 := by
  have h2 : (2 : ℝ) ^ 14 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) Q.hm
  have h3 : 1 / 2 / (2 : ℝ) ^ m ≤ 1 / 2 / 2 ^ 14 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  have h4 := Q.θ1.trans h3
  have h5 : θ ^ 2 ≤ (1 / 2 / 2 ^ 14) ^ 2 := pow_le_pow_left₀ Q.θ0.le h4 2
  norm_num at h5 ⊢; linarith

/-- the heavy rectangle is large -/
theorem Cst.big (Q : Cst C0 CL L c Γ lam M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g η ζ ε2 m) {n b : ℝ} (hn : 74 / 100 * b ≤ n) (hN : c6 * L < b) : cf * L < n ∧ c5 * L < n ∧ 10000 * L ≤ n ∧ 2600 ≤ θ ^ 2 * n ∧ 0 < n := by
  have θ0 := Q.θ0
  have hL := Q.hL
  have f1 := Q.f1
  have c50 := Q.c50
  have p0 : 0 < 2600 / θ ^ 2 := by positivity
  have h1 : 2 * (cf + c5 + 2600 / θ ^ 2 + 30000) * L ≤ c6 * L := mul_le_mul_of_nonneg_right Q.h6 (by linarith)
  have h2 : 0 < cf * L := by positivity
  have h3 : 0 < c5 * L := by positivity
  have h4 : 2600 / θ ^ 2 ≤ 2600 / θ ^ 2 * L := le_mul_of_one_le_right p0.le hL
  have h5 : 2600 / θ ^ 2 ≤ n := by linarith
  refine ⟨by linarith, by linarith, by linarith, ?_, by linarith⟩
  calc 2600 = θ ^ 2 * (2600 / θ ^ 2) := by field_simp
    _ ≤ _ := by gcongr

/-- **The chip is not split.** -/
theorem Cst.stepA (Q : Cst C0 CL L c Γ lam M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g η ζ ε2 m) {Bg : Finset Itm} (h : Bag P L ζ U Bg) (hR : Itm.r R ∈ Bg) (hn : 74 / 100 * bN P Bg ≤ P.n R.cells) (hN : c6 * L < bN P Bg)
    (hW : L0 * (Γ * bG P Bg) ≤ lam * √(bN P Bg)) (IH : ∀ B', Bag P L ζ U B' → ms B' < ms Bg → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B'))
    {l : ℝ} (hl : 0 < l) {J : ℕ} (hJ : Lev P R cf L J) (hs : ¬ Spl l g (bad P R l cf L δ (C1 * P.X R.cells / l) J) ⟨0, 0, 0⟩)
    {Z : Rct} (oZ : Z.Ok) (mZ : ∀ S : Rct, S.Ok → S.cells ⊆ R.cells → S.cells.card < Z.cells.card → P.n S.cells < P.n R.cells / 2) (big : R.ar < 691200 * Z.ar) : Fits (.plain G) c 11 11 ∅ (bnd P Bg) (need P Γ lam M c5 L Bg) := by
  obtain ⟨g1, θ2, C10, K0, KL0, K20⟩ := Q.pos
  obtain ⟨n1, n2, n3, n4, n5⟩ := Q.big hn hN
  have θ0 := Q.θ0
  have Γ0 : 0 < Γ := by linarith [Q.Γ1]
  have G0 := bG_nonneg (P := P) Bg
  unfold Spl at hs
  push_neg at hs
  obtain ⟨V, hU, h1⟩ := hs
  have oR : R.Ok := (h.ok _ hR).1
  have hUg : l ≤ g * V.sd l := by
    refine le_trans ?_ h1
    have e : (⟨0, 0, 0⟩ : Dq).sd l = l := by simp [Dq.sd]
    rw [e]; linarith [dc_nonneg (l := l) ⟨0, 0, 0⟩ V]
  have f1 := Q.f1
  have hW' : Γ * bG P Bg ≤ 1 / 10 * (lam * √(bN P Bg)) := by
    have : 10 * (Γ * bG P Bg) ≤ L0 * (Γ * bG P Bg) := mul_le_mul_of_nonneg_right Q.L1 (by positivity)
    linarith
  refine nodeA (κ := κ) (K2 := K2) (θ := θ) Q.C01 h Q.hL Γ0 Q.l0 Q.M0 θ0 θ2 Q.hK2 Q.l2 Q.M2 hR hn hW' (by linarith [Q.hL]) n4 oZ mZ big Q.θ3 (fun F hF sm hm => ?_) IH
  rw [Q.hκ]
  refine fallA (η := θ * g) hF oR hl g1 hJ hU hUg θ0 θ2 rfl sm Q.d0 Q.d1 ?_ Q.f2 (by linarith) ?_ Q.c50 Q.hL Q.hC1 n2 (by linarith [Q.hL]) hm
  · have := Q.hd; have : 0 ≤ θ * g := by positivity
    linarith
  · refine le_trans ?_ Q.hc5
    have : (4 * θ * g) ^ 2 = 16 * (θ * g) ^ 2 := by ring
    rw [this]
    have : 0 ≤ cf * (θ * g) ^ 2 := by positivity
    linarith

/-- the numbers of a stage -/
theorem Cst.tn (Q : Cst C0 CL L c Γ lam M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g η ζ ε2 m) (hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L) {Λ κc : ℝ} (Λ0 : 0 ≤ Λ) (κ0 : 0 ≤ κc) (h1 : Γ * Λ ≤ τ) (h2 : Γ * κc ≤ τ) :
    32 * (1024 * Λ + 9 * κc) ≤ k1 ∧ Tn c δw (32 * (1024 * Λ + 9 * κc)) Γ M lam Λ κc K δ ε L CL U m := by
  obtain ⟨g1, θ2, C10, K0, KL0, K20⟩ := Q.pos
  have Γ1 := Q.Γ1
  have a1 : Λ ≤ τ := le_trans (le_mul_of_one_le_left Λ0 Γ1) h1
  have a2 : κc ≤ τ := le_trans (le_mul_of_one_le_left κ0 Γ1) h2
  have t3 := Q.t3
  have c0 := Q.c0
  have a3 : K * Λ ≤ K * τ := by gcongr
  refine ⟨by linarith, c0, by positivity, Λ0, κ0, K0.le, Q.l0, Q.M0, Q.hL, by linarith [Q.hCL], hU, by linarith, Q.e0, Q.e1, Q.e2, Q.e3, ?_, ?_, Q.G3, Q.G4, Q.lo, Q.hi, Q.l3, Q.d0.le, Q.d1⟩
  · have : K * (Γ * Λ) ≤ K * τ := by gcongr
    have := Q.t1
    linarith
  · refine le_trans ?_ Q.t2
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith

/-- **The chip is split.** -/
theorem Cst.stepB (Q : Cst C0 CL L c Γ lam M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g η ζ ε2 m) (hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L) {Bg : Finset Itm} (h : Bag P L ζ U Bg) (hR : Itm.r R ∈ Bg) (hn : 74 / 100 * bN P Bg ≤ P.n R.cells) (hN : c6 * L < bN P Bg)
    (hW : L0 * (Γ * bG P Bg) ≤ lam * √(bN P Bg)) (IH : ∀ B', Bag P L ζ U B' → ms B' < ms Bg → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B'))
    {l : ℝ} (hl : 0 < l) (ll : l ^ 2 = lam ^ 2 * P.n R.cells) {J : ℕ} (hJ : Lev P R cf L J) (hs : Spl l g (bad P R l cf L δ (C1 * P.X R.cells / l) J) ⟨0, 0, 0⟩) : Fits (.plain G) c 11 11 ∅ (bnd P Bg) (need P Γ lam M c5 L Bg) := by
  obtain ⟨g1, θ2, C10, K0, KL0, K20⟩ := Q.pos
  obtain ⟨n1, n2, n3, n4, n5⟩ := Q.big hn hN
  have oR : R.Ok := (h.ok _ hR).1
  have θ0 := Q.θ0
  have lam0 := Q.l0
  have Γ0 : 0 < Γ := by linarith [Q.Γ1]
  have G0 := bG_nonneg (P := P) Bg
  have f1 := Q.f1
  have C00 : 0 ≤ C0 := by linarith [Q.C01]
  have X0 : (0 : ℝ) ≤ P.X R.cells := Nat.cast_nonneg _
  obtain ⟨w1, w2⟩ := wR_le (P := P) oR Q.hL
  have hW' : Γ * bG P Bg ≤ 1 / 10 * (lam * √(bN P Bg)) := by
    have : 10 * (Γ * bG P Bg) ≤ L0 * (Γ * bG P Bg) := mul_le_mul_of_nonneg_right Q.L1 (by positivity)
    linarith
  -- the small numbers
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = KL * wR P R L / (lam * P.n R.cells) := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have κ0 : 0 ≤ C1 * P.X R.cells / l := by positivity
  have h1 : Γ * Λ ≤ τ := by
    have e : Λ ≤ 2 * KL / lam := by
      rw [hΛ, div_le_div_iff₀ (by positivity) lam0]
      calc KL * wR P R L * lam ≤ KL * (2 * P.n R.cells) * lam := by gcongr
        _ = _ := by ring
    calc Γ * Λ ≤ Γ * (2 * KL / lam) := by gcongr
      _ = Γ * (2 * KL) / lam := by ring
      _ ≤ τ := by rw [div_le_iff₀ lam0]; exact Q.l1
  have h2 : Γ * (C1 * P.X R.cells / l) ≤ τ := by
    have XG : (P.X R.cells : ℝ) ≤ bG P Bg := by
      obtain ⟨-, -, e, -, -⟩ := h.pick hR c5
      rw [e]; linarith [bG_nonneg (P := P) (Bg.erase (.r R))]
    have e1 : lam * √(bN P Bg) ≤ 2 * l := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, mul_pow, Real.sq_sqrt (bN_nonneg _), ll]
      have := mul_le_mul_of_nonneg_left hn (sq_nonneg lam)
      have : 0 ≤ lam ^ 2 * P.n R.cells := by positivity
      linarith
    have L00 : 0 < L0 := by linarith [Q.L1]
    have e2 : L0 * (Γ * P.X R.cells) ≤ 2 * l := le_trans (by gcongr) (hW.trans e1)
    have e3 : 2 * C1 * (L0 * (Γ * P.X R.cells)) ≤ τ * L0 * (2 * l) := by
      have := Q.L2; have := Q.t0
      gcongr
    have e4 : Γ * (C1 * P.X R.cells / l) = Γ * (C1 * P.X R.cells) / l := by ring
    rw [e4, div_le_iff₀ hl]
    refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 2 * L0)
    linarith
  obtain ⟨kk, T⟩ := Q.tn hU Λ0 κ0 h1 h2
  -- the stage
  have S := mk_stg oR hl lam0 ll Q.hm Q.hg Q.hL (by linarith) hJ Q.r1 Q.r3 hs
  haveI := fin_tiles (δ := δ) (κc := C1 * P.X R.cells / l) hl Q.hg hJ
  letI := Fintype.ofFinite (Tl l g (bad P R l cf L δ (C1 * P.X R.cells / l) J))
  have hσ : ∀ W : Tl l g (bad P R l cf L δ (C1 * P.X R.cells / l) J), lam * √L ≤ W.1.sd l := fun W => tile_lam hl lam0 ll Q.hg Q.hL f1 hJ W (S.tj W)
  have big : ∀ W : Tl l g (bad P R l cf L δ (C1 * P.X R.cells / l) J), C0 * (968 / θ * P.s R.cells * W.1.sd l / (l * R.wd) + 1) ≤ Λ * W.1.sd l ∧ C0 * (968 / θ * P.s R.cells * W.1.sd l / (l * R.ht) + 1) ≤ Λ * W.1.sd l := by
    intro W
    have a1 := oR.wd_pos
    have a2 := oR.ht_pos
    have a3 := oR.wd_le
    have a4 := oR.ht_le
    rw [hΛ]
    exact ⟨lines_ok oR Q.hL C00 θ0 hl lam0 rfl n5 ll Q.hKL (hσ W) (by linarith) (by unfold Rct.ar; nlinarith), lines_ok oR Q.hL C00 θ0 hl lam0 rfl n5 ll Q.hKL (hσ W) (by linarith) (by unfold Rct.ar; nlinarith)⟩
  have s0 := P.s_nonneg R.cells
  have hm2 : (484 : ℝ) * 2 ^ m ≤ 968 / θ := by
    rw [le_div_iff₀ θ0]
    have p : (0 : ℝ) < 2 ^ m := by positivity
    have := mul_le_mul_of_nonneg_left Q.θ1 p.le
    have e : (2 : ℝ) ^ m * (1 / 2 / 2 ^ m) = 1 / 2 := by field_simp
    rw [e] at this; linarith
  obtain ⟨bx, H⟩ := S.boxes C00 (Λ := Λ) fun W => by
    have a1 := oR.wd_pos
    have a2 := oR.ht_pos
    have w0 := W.1.sd_pos hl
    obtain ⟨b1, b2⟩ := big W
    exact ⟨le_trans (by gcongr) b1, le_trans (by gcongr) b2⟩
  choose F hF using H.tasks S Q.C01 θ0 Q.θ1 Q.r2 big
  rw [← Q.hK] at hF
  have one : ∀ W : Tl l g (bad P R l cf L δ (C1 * P.X R.cells / l) J), 1 ≤ Λ * W.1.sd l := by
    intro W
    refine le_trans ?_ (big W).1
    have a1 := oR.wd_pos
    have w0 := W.1.sd_pos hl
    have : 0 ≤ 968 / θ * P.s R.cells * W.1.sd l / (l * R.wd) := by positivity
    nlinarith [Q.C01]
  obtain ⟨Kf, W, hKf⟩ := Q.wld _ T.k0 kk
  have D : Sta P R l g δ lam (C1 * P.X R.cells / l) ρ m _ Λ bx c A eps Kf (32 * (1024 * Λ + 9 * (C1 * P.X R.cells / l))) δw C :=
    ⟨S, H, W, hKf, Λ0, κ0, le_of_eq (by ring), fun V => by
      have w0 := V.1.sd_pos hl
      have := one V
      have : 0 ≤ C1 * P.X R.cells / l * V.1.sd l := by positivity
      linarith⟩
  have η0 : 0 ≤ 4 * θ * g := by positivity
  have fall := fallB (η := 4 * θ * g) S H hF hJ θ0 θ2 rfl Q.d0 Q.d1 (by linarith [Q.hd]) (by
    refine Q.f2.trans ?_
    have : (4 * θ * g) ^ 2 = 16 * (θ * g) ^ 2 := by ring
    rw [this]; gcongr; linarith [sq_nonneg (θ * g)]) (by linarith) Q.hc5 Q.c50 Q.hL Q.hC1 n2 (by linarith [Q.hL])
  rw [← Q.hκ] at fall
  exact D.fit hF T h hR θ0 θ2 one hn hW' IH rfl (by field_simp) (by rw [hΛ, ll]; field_simp) (by simp only [bP_rs]; exact fall) Q.hE Q.G1 Q.G2 Q.M1

end PlanarLayout
