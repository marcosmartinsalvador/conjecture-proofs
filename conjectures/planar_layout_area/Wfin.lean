import conjectures.planar_layout_area.Xs

/-! Many wires: a bag of light items is good enough for the old bag. -/

noncomputable section

namespace PlanarLayout

open Classical

/-- the numbers at the end -/
theorem wfin_num {ν ν' γ γ' π' : ℝ} (ν0 : 0 ≤ ν) (ν'0 : 0 ≤ ν') (γ0 : 0 ≤ γ) (h1 : γ ≤ γ') (h2 : γ' ≤ 1001 / 1000 * γ) (h3 : ν' ≤ ν + γ / 1000) (h4 : π' ≤ γ * ν' / 100) :
    (ν' + γ') ^ 2 + π' - 7 / 100 * γ' * (ν' + γ') ≤ (ν + γ) ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = ν' + γ' := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; linarith
  have t1 : t ≤ ν + γ + 2 / 1000 * γ := by linarith
  have a1 : π' ≤ γ * t / 100 := h4.trans (by have := mul_le_mul_of_nonneg_left (show ν' ≤ t by linarith) γ0; linarith)
  have a2 : γ * t ≤ γ' * t := by gcongr
  rw [← ht]
  have a3 : t ^ 2 - 6 / 100 * (γ * t) ≤ (ν + γ) ^ 2 := by
    rcases le_total t (ν + γ) with h | h
    · have : t ^ 2 ≤ (ν + γ) ^ 2 := by gcongr
      have : 0 ≤ γ * t := by positivity
      linarith
    · have b1 : t ^ 2 ≤ (ν + γ + 2 / 1000 * γ) ^ 2 := by gcongr
      have b2 : γ * (ν + γ) ≤ γ * t := by gcongr
      have b3 : γ * γ ≤ γ * (ν + γ) := by gcongr; linarith
      nlinarith
  linarith

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {L ζ U Γ lam M c5 c CL ε L0 κ : ℝ}

/-- **The end of the case of many wires.** `B'` is a finer bag with light items only. -/
theorem wfin {B B' : Finset Itm} (hB : Bag P L ζ U B) (hB' : Bag P L ζ U B') (ne : B'.Nonempty) (hms : ms B' ≤ ms B) (b3 : bnd P B' = bnd P B) (hc : 0 < c) (hc' : c ≤ 1 / 100) (hL : 1 ≤ L) (hΓ : 25000 / c ^ 2 ≤ Γ) (l0 : 0 < lam) (hM : 0 ≤ M) (hCL : 0 ≤ CL)
    (hU : 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L) (hK : M * (2 + 2 * CL) * √L ≤ ε * lam) (e0 : 0 ≤ ε) (hL0 : 1 ≤ L0) (hε : ε * L0 ≤ 1 / 200) (κ0 : 0 ≤ κ) (hκ : κ * L0 ≤ 1 / 1000)
    (hW : lam * √(bN P B) ≤ L0 * (Γ * bG P B)) (N1 : bN P B' ≤ (1 + κ) * bN P B) (N2 : lam ^ 2 * bN P B ≤ lam ^ 2 * bN P B' + 1 / 1000 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2)) (g1 : bG P B ≤ bG P B') (g2 : bG P B' ≤ 1001 / 1000 * bG P B)
    (hv : ∀ K ∈ B', lam ^ 2 * K.sz P + Γ ^ 2 * bG P B * (P.X K.cells + 1) ≤ 7 / 10 * (lam ^ 2 * bN P B + (Γ * bG P B) ^ 2))
    (IH : ∀ B', Bag P L ζ U B' → ms B' < ms B → Fits (.plain G) c 11 11 ∅ (bnd P B') (need P Γ lam M c5 L B')) :
    Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ lam M c5 L B) := by
  have Γ0 : 0 < Γ := lt_of_lt_of_le (by positivity) hΓ
  have n0 := bN_nonneg (P := P) B
  have n0' := bN_nonneg (P := P) B'
  have G0 := bG_nonneg (P := P) B
  have G0' := bG_nonneg (P := P) B'
  have pB := bP_nonneg (P := P) (c5 := c5) hL hB
  have sm := lamP_small (P := P) (c5 := c5) hL hU hCL l0.le hM hK hB'
  have ε1 : ε ≤ 1 / 200 := le_trans (le_mul_of_one_le_right e0 hL0) hε
  have κ1 : κ ≤ 1 / 1000 := le_trans (le_mul_of_one_le_right κ0 hL0) hκ
  have en : ∀ x, 0 ≤ x → lam ^ 2 * x = (lam * √x) ^ 2 := fun x hx => by rw [mul_pow, Real.sq_sqrt hx]
  have sp := split_bag (M := M) (c5 := c5) hc hc' hB' ne hL hΓ l0.le hM (by
    rw [en _ n0'] at sm
    have a1 : 0 ≤ lam * √(bN P B') := by positivity
    have a2 : 0 ≤ Γ * bG P B' := by positivity
    have a3 : ε * (lam * √(bN P B')) ^ 2 ≤ 1 / 200 * (lam * √(bN P B')) ^ 2 := by gcongr
    have a4 : (lam * √(bN P B')) ^ 2 ≤ (lam * √(bN P B') + Γ * bG P B') ^ 2 := by gcongr; linarith
    linarith [sq_nonneg (lam * √(bN P B'))]) (fun B'' h1 h2 => IH B'' (hB'.sub h1) (lt_of_lt_of_le (ms_sub hB' h1 h2) hms)) fun S hS => by
      have a1 := hv S hS
      have a2 := S.sz_nonneg (P := P)
      have a3 : Γ ^ 2 * bG P B' * (P.X S.cells + 1) ≤ Γ ^ 2 * (1001 / 1000 * bG P B) * (P.X S.cells + 1) := by gcongr
      have a4 : (Γ * bG P B) ^ 2 ≤ (Γ * bG P B') ^ 2 := by gcongr
      have a5 : 0 ≤ lam ^ 2 * S.sz P := by positivity
      have a6 : 0 ≤ lam ^ 2 * bN P B := by positivity
      have a7 : 0 ≤ (Γ * bG P B) ^ 2 := sq_nonneg _
      linarith
  rw [b3] at sp
  refine sp.up ?_
  unfold need
  have k1 : Γ * bG P B ≤ Γ * bG P B' := by gcongr
  have k2 : Γ * bG P B' ≤ 1001 / 1000 * (Γ * bG P B) := by
    have : Γ * bG P B' ≤ Γ * (1001 / 1000 * bG P B) := by gcongr
    linarith
  have ν0 : 0 ≤ lam * √(bN P B) := by positivity
  have γ0 : 0 ≤ Γ * bG P B := by positivity
  have k3 : lam * √(bN P B') ≤ lam * √(bN P B) + Γ * bG P B / 1000 := by
    have h1 : √(bN P B') ≤ (1 + κ) * √(bN P B) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, N1.trans ?_⟩
      rw [mul_pow, Real.sq_sqrt n0]
      have : 1 + κ ≤ (1 + κ) ^ 2 := by nlinarith
      gcongr
    calc lam * √(bN P B') ≤ lam * ((1 + κ) * √(bN P B)) := by gcongr
      _ = lam * √(bN P B) + κ * (lam * √(bN P B)) := by ring
      _ ≤ lam * √(bN P B) + κ * (L0 * (Γ * bG P B)) := by gcongr
      _ = lam * √(bN P B) + κ * L0 * (Γ * bG P B) := by ring
      _ ≤ lam * √(bN P B) + 1 / 1000 * (Γ * bG P B) := by gcongr
      _ = _ := by ring
  have k4 : lam * M * bP P c5 L B' ≤ Γ * bG P B * (lam * √(bN P B')) / 100 := by
    refine sm.trans ?_
    rw [en _ n0', pow_two]
    have h1 : lam * √(bN P B') ≤ 2 * L0 * (Γ * bG P B) := by
      have : Γ * bG P B ≤ L0 * (Γ * bG P B) := le_mul_of_one_le_left γ0 hL0
      linarith
    calc ε * (lam * √(bN P B') * (lam * √(bN P B'))) ≤ ε * (2 * L0 * (Γ * bG P B) * (lam * √(bN P B'))) := by gcongr
      _ = ε * L0 * (2 * (Γ * bG P B) * (lam * √(bN P B'))) := by ring
      _ ≤ 1 / 200 * (2 * (Γ * bG P B) * (lam * √(bN P B'))) := by gcongr
      _ = _ := by ring
  have key := wfin_num ν0 (by positivity) γ0 k1 k2 k3 k4
  have : 0 ≤ lam * M * bP P c5 L B := by positivity
  linarith

end PlanarLayout
