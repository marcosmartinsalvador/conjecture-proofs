import conjectures.planar_layout_area.Stp2

/-! Every bag fits. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0}
  {CL L c Γ lam M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g : ℝ} {m : ℕ} {η ζ ε2 U : ℝ}

/-- **A heavy train or a heavy rectangle, with few wires.** -/
theorem Cst.heavy (Q : Cst C0 CL L c Γ lam M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g η ζ ε2 m) (hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L) {B : Finset Itm} (h : Bag P L ζ U B) {I : Itm} (hI : I ∈ B) (hn : 74 / 100 * bN P B ≤ I.sz P) (hN : c6 * L < bN P B)
    (hW : L0 * (Γ * bG P B) ≤ lam * √(bN P B)) (IH : ∀ B', Bag P L ζ U B' → ms B' < ms B → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B')) : Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ lam M c5 L B) := by
  obtain ⟨g1, θ2, C10, K0, KL0, K20⟩ := Q.pos
  obtain ⟨n1, n2, n3, n4, n5⟩ := Q.big hn hN
  have hL := Q.hL
  have lam0 := Q.l0
  have η0 := Q.η0
  have C01 := Q.C01
  have Γ0 : 0 < Γ := by linarith [Q.Γ1]
  have G0 := bG_nonneg (P := P) B
  have hCL : 0 ≤ CL := by linarith [Q.hCL]
  have hW' : Γ * bG P B ≤ 1 / 10 * (lam * √(bN P B)) := by
    have : 10 * (Γ * bG P B) ≤ L0 * (Γ * bG P B) := mul_le_mul_of_nonneg_right Q.L1 (by positivity)
    linarith
  cases I with
  | t T =>
    change 74 / 100 * bN P B ≤ T.sz P at hn
    change 10000 * L ≤ T.sz P at n3
    exact breakA h hL Γ0 lam0 Q.M0 (by rw [Q.hζ]; positivity) Q.b1 Q.b2 hI hn (by linarith) hW' IH
  | r R =>
    change 74 / 100 * bN P B ≤ P.n R.cells at hn
    change cf * L < P.n R.cells at n1
    change c5 * L < P.n R.cells at n2
    change 10000 * L ≤ P.n R.cells at n3
    change 0 < P.n R.cells at n5
    have oR : R.Ok := (h.ok _ hI).1
    obtain ⟨Z, z1, z2, z3, z4⟩ := spot (μ := P.m) oR (t := P.n R.cells) rfl n5.le
    have aZ : 300 ≤ Z.ar := by
      have b1 : P.n Z.cells ≤ 2 * Z.ar := by
        rw [← Rct.card_cells z1]
        refine (Finset.sum_le_card_nsmul _ _ 2 fun x _ => P.m_le x).trans (le_of_eq ?_)
        rw [nsmul_eq_mul]; ring
      have : P.n R.cells / 2 ≤ P.n Z.cells := z3
      linarith
    rcases le_or_gt (691200 * Z.ar) R.ar with tiny | big
    · exact jumpA C01 h hL Γ0 lam0 Q.M0 η0 Q.hζ hCL Q.η1 Q.η2 hU Q.j1 Q.j2 Q.j3 hI hn (by linarith) n2 hW' z1 z2 aZ z3 z4 tiny IH
    have hl : 0 < lam * √(P.n R.cells) := mul_pos lam0 (Real.sqrt_pos.2 n5)
    have ll : (lam * √(P.n R.cells)) ^ 2 = lam ^ 2 * P.n R.cells := by rw [mul_pow, Real.sq_sqrt n5.le]
    obtain ⟨J, hJ⟩ := lev_ex (P := P) (R := R) (by have := Q.f1; positivity) n1
    by_cases hs : Spl (lam * √(P.n R.cells)) g (bad P R (lam * √(P.n R.cells)) cf L δ (C1 * P.X R.cells / (lam * √(P.n R.cells))) J) ⟨0, 0, 0⟩
    · exact Q.stepB hU h hI hn hN hW IH hl ll hJ hs
    · exact Q.stepA h hI hn hN hW IH hl hJ hs z1 z4 big

/-- **Every bag fits in an area that is its need.** -/
theorem Cst.claim (Q : Cst C0 CL L c Γ lam M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g η ζ ε2 m) (hdeg : ∀ v : N, {e | e ∈ G.edgeSet ∧ v ∈ e}.ncard ≤ 4)
    (hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L) (hPU : ∀ Z : Finset Cell, 2 * P.n Z ≤ U) (hLU : 2 * L ≤ U) :
    ∀ B : Finset Itm, Bag P L ζ U B → Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ lam M c5 L B) := by
  suffices H : ∀ n : ℕ, ∀ B : Finset Itm, ms B < n → Bag P L ζ U B → Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ lam M c5 L B) from fun B => H (ms B + 1) B (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro B h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro B hB h
    have IH : ∀ B', Bag P L ζ U B' → ms B' < ms B → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B') := fun B' h1 h3 => ih B' (by omega) h1
    obtain ⟨g1, θ2, C10, K0, KL0, K20⟩ := Q.pos
    have c0 := Q.c0
    have c2 := Q.c2
    have hL := Q.hL
    have lam0 := Q.l0
    have Γ0 : 0 < Γ := by linarith [Q.Γ1]
    have G0 := bG_nonneg (P := P) B
    have n0 := bN_nonneg (P := P) B
    have hCL := Q.hCL
    have L01 := Q.L1
    rcases le_or_gt (bN P B) (c6 * L) with h1 | hN
    · exact small c0 (by linarith) hdeg h hL Γ0.le lam0.le Q.M0 h1 Q.l5
    have hΓ : 25000 / c ^ 2 ≤ Γ := le_trans (by gcongr; norm_num) Q.G4
    have p0 : 0 < 2600 / θ ^ 2 := by have := Q.θ0; positivity
    have hc6 : 60000 ≤ c6 := by linarith [Q.h6, Q.f1, Q.c50]
    have hK : M * (2 + 2 * CL) * √L ≤ 1 / 100 * lam := Q.l3.trans (mul_le_mul_of_nonneg_right (by linarith [Q.e1]) lam0.le)
    rcases le_or_gt (lam * √(bN P B)) (L0 * (Γ * bG P B)) with hW | hW
    · exact wire Q.C01 h c0 c2 hL hΓ lam0 Q.M0 (by linarith) hU hPU hLU Q.v2 Q.v0 L01 Q.v1 Q.η0 Q.η3 Q.hζ Q.v3 Q.v4 ((mul_le_mul_of_nonneg_right hc6 (by linarith)).trans hN.le) hW IH
    by_cases hv : ∃ I ∈ B, 74 / 100 * bN P B ≤ I.sz P
    · obtain ⟨I, hI, hn⟩ := hv
      exact Q.heavy hU h hI hn hN hW.le IH
    · push_neg at hv
      have hne : B.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        rintro rfl
        have : bN P (∅ : Finset Itm) = 0 := by unfold bN; simp
        have : 0 ≤ c6 * L := by positivity
        linarith
      have e1 : (lam * √(bN P B)) ^ 2 = lam ^ 2 * bN P B := by rw [mul_pow, Real.sq_sqrt n0]
      have w10 : 10 * (Γ * bG P B) ≤ lam * √(bN P B) := (mul_le_mul_of_nonneg_right L01 (by positivity)).trans hW.le
      have w2 : 100 * (Γ * bG P B) ^ 2 ≤ lam ^ 2 * bN P B := by
        rw [← e1]
        calc 100 * (Γ * bG P B) ^ 2 = (10 * (Γ * bG P B)) ^ 2 := by ring
          _ ≤ _ := by gcongr
      have w3 : 0 ≤ lam * √(bN P B) := by positivity
      have w4 : 0 ≤ Γ * bG P B := by positivity
      refine (split_bag c0 c2 h hne hL hΓ lam0.le Q.M0 ?_ (fun B' hs hB' => IH B' (h.sub hs) (ms_sub h hs hB')) fun S hS => ?_).up ?_
      · refine (lamP_small (P := P) (c5 := c5) hL hU (by linarith) lam0.le Q.M0 hK h).trans ?_
        rw [← e1]
        have : (lam * √(bN P B)) ^ 2 ≤ (lam * √(bN P B) + Γ * bG P B) ^ 2 := by gcongr; linarith
        linarith
      · have a1 := (hv S hS).le
        have a2 : lam ^ 2 * S.sz P ≤ lam ^ 2 * (74 / 100 * bN P B) := by gcongr
        have a3 : (P.X S.cells : ℝ) + 1 ≤ bG P B := Finset.single_le_sum (f := fun S : Itm => (P.X S.cells : ℝ) + 1) (fun S _ => by positivity) hS
        have a4 : Γ ^ 2 * bG P B * (P.X S.cells + 1) ≤ (Γ * bG P B) ^ 2 := by
          calc Γ ^ 2 * bG P B * (P.X S.cells + 1) ≤ Γ ^ 2 * bG P B * bG P B := by gcongr
            _ = _ := by ring
        linarith [sq_nonneg (Γ * bG P B)]
      · have : 0 ≤ 7 / 100 * (Γ * bG P B) * (lam * √(bN P B) + Γ * bG P B) := by positivity
        linarith

end PlanarLayout
