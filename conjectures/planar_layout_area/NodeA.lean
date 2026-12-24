import conjectures.planar_layout_area.Ms
import conjectures.planar_layout_area.Fall2

/-! Bags with a heavy rectangle that has one large bad square: the rectangle is cut in many parts. -/

noncomputable section

namespace PlanarLayout

open Classical

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0}

/-- a rectangle in small parts, with few new wires -/
theorem finecut {θ K2 : ℝ} (hC : 1 ≤ C0) (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2) (hK2 : K2 = 648 * C0 / θ ^ 3) {R : Rct} (oR : R.Ok) (nA : 2600 ≤ θ ^ 2 * P.n R.cells) :
    ∃ F, Part R.cells F ∧ (∀ S ∈ F, S.Ok) ∧ (∀ T ∈ F, T.wd ≤ θ * R.wd ∧ T.ht ≤ θ * R.ht) ∧ ∑ S ∈ F, S.ar ^ 2 < R.ar ^ 2 ∧ ∑ S ∈ F, ((P.X S.cells : ℝ) + 1) ≤ P.X R.cells + 1 + K2 * (P.s R.cells / √R.ar + 1) := by
  have A1 := oR.ar_pos
  have ne : R.x0 < R.x1 ∧ R.y0 < R.y1 := ⟨oR.hx, oR.hy⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = P.n R.cells := ⟨_, rfl⟩
  have nA2 : n ≤ 2 * R.ar := by
    rw [hn', ← Rct.card_cells oR]
    refine (Finset.sum_le_card_nsmul _ _ 2 fun x _ => P.m_le x).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]; ring
  have rA : 0 < √R.ar := Real.sqrt_pos.2 (by linarith)
  have rA2 : √R.ar ^ 2 = R.ar := Real.sq_sqrt (by linarith)
  obtain ⟨t, ht⟩ : ∃ t, t = θ / 3 * √R.ar := ⟨_, rfl⟩
  have t2 : t ^ 2 = θ ^ 2 / 9 * R.ar := by rw [ht, mul_pow, rA2]; ring
  have t0 : 0 < t := by rw [ht]; positivity
  have t12 : 12 ≤ t := by
    refine abs_le_of_sq_le_sq' ?_ t0.le |>.2
    rw [t2]; rw [← hn'] at nA
    have : θ ^ 2 * n ≤ θ ^ 2 * (2 * R.ar) := by gcongr
    linarith
  obtain ⟨F, f1, f2, f3, f4⟩ := fine (P := P) (by linarith) t12 ne (Or.inl oR)
  have f4 : (F.card : ℝ) ≤ 27 / θ ^ 2 := by
    refine f4.trans (max_le ?_ (le_of_eq ?_))
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [t2]; field_simp; norm_num
  have sm : ∀ T ∈ F, T.wd ≤ θ * R.wd ∧ T.ht ≤ θ * R.ht := by
    intro T hT
    obtain ⟨o1, o2⟩ := f2 T hT
    rw [t2] at o1
    have w1 := o2.wd_pos; have w2 := o2.ht_pos; have w3 := o2.wd_le; have w4 := o2.ht_le
    have v1 := oR.wd_pos; have v2 := oR.ht_pos; have v3 := oR.wd_le; have v4 := oR.ht_le
    unfold Rct.ar at o1
    have o3 : T.wd * T.ht ≤ (θ * R.wd) ^ 2 / 3 := by
      have : θ ^ 2 / 9 * (R.wd * R.ht) ≤ θ ^ 2 / 9 * (R.wd * (3 * R.wd)) := by gcongr
      linarith
    have o4 : T.wd * T.ht ≤ (θ * R.ht) ^ 2 / 3 := by
      have : θ ^ 2 / 9 * (R.wd * R.ht) ≤ θ ^ 2 / 9 * ((3 * R.ht) * R.ht) := by gcongr
      linarith
    exact ⟨abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2, abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2⟩
  have hO : ∀ S ∈ F, S.Ok := fun S hS => (f2 S hS).2
  have ea : ∑ S ∈ F, S.ar = R.ar := by
    have := f1.sum fun _ => 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    rw [← Rct.card_cells oR, ← this]
    exact Finset.sum_congr rfl fun S hS => (Rct.card_cells' (f1.ne S hS)).symm
  have hsq : ∑ S ∈ F, S.ar ^ 2 < R.ar ^ 2 := by
    have : ∑ S ∈ F, S.ar ^ 2 ≤ ∑ S ∈ F, 1 / 2 * R.ar * S.ar := by
      refine Finset.sum_le_sum fun S hS => ?_
      have a1 := (hO S hS).ar_pos
      have a2 := (f2 S hS).1
      rw [t2] at a2
      have a3 : θ ^ 2 / 9 * R.ar ≤ 1 / 2 * R.ar := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      rw [pow_two]; gcongr; linarith
    rw [← Finset.mul_sum, ea] at this
    nlinarith
  refine ⟨F, f1, hO, sm, hsq, ?_⟩
  obtain ⟨a, haa⟩ : ∃ a, a = P.s R.cells / √R.ar := ⟨_, rfl⟩
  have s0 := P.s_nonneg R.cells
  have a0 : 0 ≤ a := by rw [haa]; positivity
  rw [← haa]
  have e3 : C0 * (4 * P.s R.cells / t + 1) = C0 * (12 * a / θ + 1) := by rw [haa, ht]; field_simp; ring
  rw [e3] at f3
  have z0 : 0 ≤ C0 * (12 * a / θ + 1) := by positivity
  have e4 : 2 * ((F.card : ℝ) - 1) * (C0 * (12 * a / θ + 1)) + F.card ≤ 27 / θ ^ 2 * (2 * (C0 * (12 * a / θ + 1)) + 1) := by
    have : 2 * ((F.card : ℝ) - 1) * (C0 * (12 * a / θ + 1)) + F.card ≤ F.card * (2 * (C0 * (12 * a / θ + 1)) + 1) := by linarith
    exact this.trans (by gcongr)
  have e5 : 27 / θ ^ 2 * (2 * (C0 * (12 * a / θ + 1)) + 1) ≤ K2 * (a + 1) := by
    have e6 : 2 * (C0 * (12 * a / θ + 1)) + 1 ≤ 24 * C0 / θ * (a + 1) := by
      have : 24 * C0 / θ * (a + 1) = 2 * (C0 * (12 * a / θ)) + 24 * C0 / θ := by ring
      have : 48 * C0 ≤ 24 * C0 / θ := by rw [le_div_iff₀ θ0]; nlinarith
      linarith
    calc _ ≤ 27 / θ ^ 2 * (24 * C0 / θ * (a + 1)) := by gcongr
      _ = _ := by rw [hK2]; field_simp; norm_num
  have e2 : ∑ S ∈ F, ((P.X S.cells : ℝ) + 1) = ∑ S ∈ F, (P.X S.cells : ℝ) + F.card := by rw [Finset.sum_add_distrib]; simp
  rw [e2]; linarith

/-- the balance: new wires against the fall of the potential -/
theorem balA {Γ lam M κ K2 ν γ g' G n a w L Q Q' : ℝ} (Γ0 : 0 < Γ) (l0 : 0 < lam) (hM : 0 ≤ M) (K0 : 0 < K2) (hl2 : 2 * Γ * K2 ≤ lam) (hMκ : 4 * Γ * K2 ≤ M * κ) (hL : 1 ≤ L) (nL : L ≤ n) (a0 : 0 ≤ a) (an : a ≤ √n) (ew : w = a * √n + n / √L)
    (ν0 : 0 ≤ ν) (νb : ν ≤ 12 / 10 * (lam * √n)) (hγ : γ = Γ * G) (G0 : 0 ≤ G) (hW : γ ≤ 1 / 10 * ν) (g0 : 0 ≤ g') (eG : g' ≤ G + K2 * (a + 1)) (eP : Q' + κ * w ≤ Q) :
    (ν + Γ * g') ^ 2 + lam * M * Q' ≤ (ν + γ) ^ 2 + lam * M * Q := by
  have n0 : 0 < n := by linarith
  have q0 : 0 < √n := Real.sqrt_pos.2 n0
  have q2 : √n ^ 2 = n := Real.sq_sqrt n0.le
  have r1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have qL : √n ≤ n / √L := by
    rw [le_div_iff₀ (by linarith)]
    have : √L ≤ √n := Real.sqrt_le_sqrt nL
    nlinarith
  have q1 : 1 ≤ √n := Real.one_le_sqrt.2 (by linarith)
  have wb : (a + 1) * √n ≤ w := by rw [ew]; linarith
  have hx : Γ * (K2 * (a + 1)) ≤ lam * √n := by
    calc Γ * (K2 * (a + 1)) ≤ Γ * (K2 * (2 * √n)) := by gcongr; linarith
      _ = 2 * Γ * K2 * √n := by ring
      _ ≤ _ := by gcongr
  obtain ⟨x, hxx⟩ : ∃ x, x = Γ * (K2 * (a + 1)) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hxx]; positivity
  have k1 : ν + Γ * g' ≤ ν + γ + x := by
    have : Γ * g' ≤ Γ * (G + K2 * (a + 1)) := by gcongr
    rw [hxx, hγ]; linarith
  have k2 : (ν + Γ * g') ^ 2 ≤ (ν + γ + x) ^ 2 := by gcongr
  have k3 : lam * M * Q' + lam * (M * κ * w) ≤ lam * M * Q := by
    have : lam * M * (Q' + κ * w) ≤ lam * M * Q := by gcongr
    linarith
  have w0 : 0 ≤ w := le_trans (by positivity) wb
  have k4 : 4 * Γ * K2 * w ≤ M * κ * w := by gcongr
  have k5 : 4 * lam * (x * √n) ≤ lam * (M * κ * w) := by
    have : x * √n ≤ Γ * K2 * w := by
      calc x * √n = Γ * K2 * ((a + 1) * √n) := by rw [hxx]; ring
        _ ≤ _ := by gcongr
    have : 4 * (x * √n) ≤ M * κ * w := by linarith
    have := mul_le_mul_of_nonneg_left this l0.le
    linarith
  rw [← hxx] at hx
  have k6 : x * (2 * ν + 2 * γ + x) ≤ x * (4 * (lam * √n)) := by gcongr; linarith
  have k7 : (ν + γ + x) ^ 2 = (ν + γ) ^ 2 + x * (2 * ν + 2 * γ + x) := by ring
  linarith

/-- rectangles in place of one rectangle -/
theorem rs_repl {L ζ U : ℝ} {R : Rct} {F : Finset Rct} (oR : R.Ok) (hF : Part R.cells F) (hO : ∀ S ∈ F, S.Ok) (uR : P.n R.cells ≤ U) (hsq : ∑ S ∈ F, S.ar ^ 2 < R.ar ^ 2) :
    Bag P L ζ U (rs F) ∧ (rs F).biUnion Itm.cells = (Itm.r R).cells ∧ ms (rs F) < (Itm.r R).ms ∧ bN P (rs F) = P.n R.cells := by
  refine ⟨Bag.of_part hF hO fun S hS => (P.n_mono (hF.sub hS)).trans uR, by rw [rs_cells]; exact hF.un, ?_, (bN_rs F).trans (hF.sum P.m)⟩
  have b1 : (ms (rs F) : ℝ) = 2 * ∑ S ∈ F, S.ar ^ 2 := by
    unfold ms; push_cast
    rw [rs_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    unfold Itm.ms; push_cast
    rw [add_zero]
    change 2 * (S.cells.card : ℝ) ^ 2 = _
    rw [Rct.card_cells (hO S hS)]
  have b2 : ((Itm.r R).ms : ℝ) = 2 * R.ar ^ 2 := by
    unfold Itm.ms; push_cast
    rw [add_zero]
    change 2 * (R.cells.card : ℝ) ^ 2 = _
    rw [Rct.card_cells oR]
  have : (ms (rs F) : ℝ) < (Itm.r R).ms := by rw [b1, b2]; linarith
  exact_mod_cast this

/-- **Replace a rectangle without a dense spot by small parts.** The fall of the potential pays the new wires. -/
theorem nodeA {c Γ lam M c5 L ζ U κ K2 θ : ℝ} (hC : 1 ≤ C0) {B : Finset Itm} (h : Bag P L ζ U B) (hL : 1 ≤ L) (Γ0 : 0 < Γ) (l0 : 0 < lam) (hM : 0 ≤ M) (θ0 : 0 < θ) (θ1 : θ ≤ 1 / 2) (hK2 : K2 = 648 * C0 / θ ^ 3) (hl2 : 2 * Γ * K2 ≤ lam) (hMκ : 4 * Γ * K2 ≤ M * κ)
    {R Z : Rct} (hR : Itm.r R ∈ B) (hn : 74 / 100 * bN P B ≤ P.n R.cells) (hW : Γ * bG P B ≤ 1 / 10 * (lam * √(bN P B))) (nL : L ≤ P.n R.cells) (nA : 2600 ≤ θ ^ 2 * P.n R.cells)
    (oZ : Z.Ok) (mZ : ∀ S : Rct, S.Ok → S.cells ⊆ R.cells → S.cells.card < Z.cells.card → P.n S.cells < P.n R.cells / 2) (big : R.ar < 691200 * Z.ar) (hθ : 691200 * θ ^ 2 ≤ 1)
    (fall : ∀ F, Part R.cells F → (∀ T ∈ F, T.wd ≤ θ * R.wd ∧ T.ht ≤ θ * R.ht) → (∀ T ∈ F, P.n T.cells ≤ 2 / 3 * P.n R.cells) → ∑ T ∈ F, pot P c5 L T + κ * wR P R L ≤ pot P c5 L R)
    (IH : ∀ B', Bag P L ζ U B' → ms B' < ms B → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B')) :
    Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ lam M c5 L B) := by
  obtain ⟨oR, uR⟩ := h.ok _ hR
  change R.Ok at oR; change P.n R.cells ≤ U at uR
  have A1 := oR.ar_pos
  have n0 := P.n_nonneg R.cells
  obtain ⟨F, f1, hO, sm, hsq, f3⟩ := finecut (P := P) hC θ0 θ1 hK2 oR nA
  obtain ⟨a1, a2, a3, a4⟩ := rs_repl (P := P) (L := L) (ζ := ζ) oR f1 hO uR hsq
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := h.repl hR a1 a2 a3 c5
  have hf := fall F f1 sm fun T hT => by
    have oT := hO T hT
    have h1 : T.ar ≤ θ ^ 2 * R.ar := by
      have := oT.wd_pos; have := oT.ht_pos
      calc T.ar = T.wd * T.ht := rfl
        _ ≤ (θ * R.wd) * (θ * R.ht) := mul_le_mul (sm T hT).1 (sm T hT).2 (by linarith) (by have := oR.wd_pos; positivity)
        _ = _ := by unfold Rct.ar; ring
    have h2 : (T.cells.card : ℝ) < Z.cells.card := by
      rw [Rct.card_cells oT, Rct.card_cells oZ]
      nlinarith
    have := mZ T oT (f1.sub hT) (by exact_mod_cast h2)
    linarith
  have fit := IH _ b1 b4
  rw [b3] at fit
  refine fit.up ?_
  have s0 := P.s_nonneg R.cells
  have rA2 : √R.ar ^ 2 = R.ar := Real.sq_sqrt (by linarith)
  have eG : bG P (B.erase (.r R) ∪ rs F) ≤ bG P B + K2 * (P.s R.cells / √R.ar + 1) := by
    rw [b6, bG_rs]; change _ - ((P.X R.cells : ℝ) + 1) + _ ≤ _; linarith
  have eP : bP P c5 L (B.erase (.r R) ∪ rs F) + κ * wR P R L ≤ bP P c5 L B := by
    rw [b7, bP_rs]; change _ - pot P c5 L R + _ + _ ≤ _; linarith
  have eN : bN P (B.erase (.r R) ∪ rs F) = bN P B := by
    rw [b5, a4]; change _ - P.n R.cells + _ = _; ring
  unfold need
  rw [eN]
  refine balA (n := P.n R.cells) (a := P.s R.cells / √R.ar) (L := L) (w := wR P R L) Γ0 l0 hM (by rw [hK2]; positivity) hl2 hMκ hL nL (by positivity) ?_ ?_ (by positivity) ?_ rfl (bG_nonneg B) hW (bG_nonneg _) eG eP
  · refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, rA2, div_le_iff₀ (by linarith), ← Rct.card_cells oR]
    linarith [P.sq_le R.cells]
  · unfold wR; rw [Real.sqrt_div n0]; ring
  · have : √(bN P B) ≤ 12 / 10 * √(P.n R.cells) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt n0]; linarith
    calc _ ≤ lam * (12 / 10 * √(P.n R.cells)) := by gcongr
      _ = _ := by ring

end PlanarLayout
