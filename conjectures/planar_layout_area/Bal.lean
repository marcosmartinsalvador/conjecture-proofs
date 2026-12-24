import conjectures.planar_layout_area.TileNeed

/-! The balance of a stage: the losses against the wires and the fall of the potential. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

/-- **The balance.** -/
theorem balB {l u w gR X GZ Γ C c k Λ κc C1 K KL M lam κ wr Sp pR pZ r E : ℝ} (l0 : 0 < l) (c0 : 0 < c) (Γ0 : 0 < Γ) (G0 : 0 ≤ GZ) (X0 : 0 ≤ X) (hC : 0 ≤ C) (w0 : 0 ≤ wr) (lam0 : 0 < lam) (M0 : 0 ≤ M) (K0 : 0 ≤ K) (Λ0 : 0 ≤ Λ)
    (ew : w = Γ * GZ) (eR : gR = X + 1) (ek : k = 32 * (1024 * Λ + 9 * κc)) (eκ : κc * l = C1 * X) (eΛ : Λ * l ^ 2 = KL * (lam * wr)) (hp : Sp + κ * wr ≤ pR) (hr : r ^ 2 = l ^ 2 + u ^ 2) (lr : l ≤ r)
    (eE : E = 3 * C + 520 / c) (c1 : C + 400 / c ≤ 8 / 10 * Γ) (c2 : 480 / c + 288 * E * C1 ≤ Γ / 4) (c3 : (7 * Γ * K + 320 / c * (K + 1) + 32768 * E) * KL ≤ M * κ) :
    l ^ 2 + u ^ 2 + w ^ 2 + 12 / 10 * l * w + lam * M * (Sp + pZ) + (35 / 10 * Γ * (K * Λ) + 160 / c * (k + K * Λ + Λ)) * (2 * l ^ 2) + (35 / 10 * Γ + 160 / c) * (l / 2) * X + rloss C k GZ l + 200 / c * (k * l + GZ + (gR + GZ) + 1) * l ≤
      (r + Γ * (gR + GZ)) ^ 2 + lam * M * (pR + pZ) := by
  have k1 : k * l ^ 2 = 32768 * (Λ * l ^ 2) + 288 * C1 * X * l := by
    rw [ek]; linear_combination 288 * l * eκ
  have a1 : (35 / 10 * Γ * (K * Λ) + 160 / c * (k + K * Λ + Λ)) * (2 * l ^ 2) + rloss C k GZ l + 200 / c * (k * l + GZ + (gR + GZ) + 1) * l =
      (7 * Γ * K + 320 / c * (K + 1) + 32768 * E) * (Λ * l ^ 2) + 288 * E * C1 * X * l + C * GZ * l + 200 / c * (2 * GZ + gR + 1) * l := by
    unfold rloss
    have : (35 / 10 * Γ * (K * Λ) + 160 / c * (k + K * Λ + Λ)) * (2 * l ^ 2) + (3 * C * k * l ^ 2 + C * GZ * l) + 200 / c * (k * l + GZ + (gR + GZ) + 1) * l =
        (7 * Γ * K + 320 / c * (K + 1)) * (Λ * l ^ 2) + E * (k * l ^ 2) + C * GZ * l + 200 / c * (2 * GZ + gR + 1) * l := by rw [eE]; ring
    rw [this, k1]; ring
  have a2 : (7 * Γ * K + 320 / c * (K + 1) + 32768 * E) * (Λ * l ^ 2) ≤ lam * M * (κ * wr) := by
    rw [eΛ]
    have := mul_le_mul_of_nonneg_right c3 (mul_nonneg lam0.le w0)
    linarith
  have a3 : lam * M * (Sp + κ * wr) ≤ lam * M * pR := by gcongr
  have a4 : (C + 400 / c) * GZ * l ≤ 8 / 10 * Γ * GZ * l := by gcongr
  have a5 : (480 / c + 288 * E * C1) * X * l ≤ Γ / 4 * X * l := by gcongr
  have a6 : (400 / c) * l ≤ 8 / 10 * Γ * l := by gcongr; linarith
  have a7 : l ^ 2 + u ^ 2 + 2 * l * (Γ * (gR + GZ)) + (Γ * GZ) ^ 2 ≤ (r + Γ * (gR + GZ)) ^ 2 := by
    have g0 : 0 ≤ Γ * (gR + GZ) := by rw [eR]; positivity
    have b1 : 2 * l * (Γ * (gR + GZ)) ≤ 2 * r * (Γ * (gR + GZ)) := by gcongr
    have b2 : (Γ * GZ) ^ 2 ≤ (Γ * (gR + GZ)) ^ 2 := by gcongr; rw [eR]; linarith
    calc _ ≤ r ^ 2 + 2 * r * (Γ * (gR + GZ)) + (Γ * (gR + GZ)) ^ 2 := by rw [hr]; linarith
      _ = _ := by ring
  rw [ew]
  have x1 : 0 ≤ Γ * l := by positivity
  subst eR
  have a8 : 80 / c * X * l + 200 / c * (2 * GZ + (X + 1) + 1) * l = 280 / c * X * l + 400 / c * GZ * l + 400 / c * l := by ring
  have a9 : 0 ≤ 200 / c * X * l := by positivity
  have a10 : 480 / c * X * l = 280 / c * X * l + 200 / c * X * l := by ring
  have hd : ∀ x : ℝ, x / c = x * c⁻¹ := fun x => div_eq_mul_inv x c
  simp only [hd] at a1 a2 a4 a5 a6 a8 a9 a10 ⊢
  generalize c⁻¹ = d at a1 a2 a4 a5 a6 a8 a9 a10 ⊢
  generalize rloss C k GZ l = rl at a1 ⊢
  linarith

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct} {l g δ lam κc ρ θ K Λ : ℝ} {m : ℕ} {B : Finset Dq} [Fintype (Tl l g B)] {bx : Tl l g B → Rct} {F : Tl l g B → Finset Rct}
  {c k δw Γ M ε L CL U c5 : ℝ}

omit [Fintype N] in
/-- the sum of the bounds of all tiles -/
theorem Tn.tb_sum (T : Tn c δw k Γ M lam Λ κc K δ ε L CL U m) (S : Stg P R l g δ lam κc ρ m B) (H : Bxs P R l g m B Λ bx) (hF : ∀ W, Tsk P R bx θ K Λ W (F W)) :
    ∑ W, lam ^ 2 * bN P (rs (F W)) = l ^ 2 ∧ ∑ W, tb P R bx F c k Γ lam M c5 L Λ K W ≤ l ^ 2 + lam * M * ∑ W, bP P c5 L (rs (F W)) + (35 / 10 * Γ * (K * Λ) + 160 / c * (k + K * Λ + Λ)) * (2 * l ^ 2) + (35 / 10 * Γ + 160 / c) * (l / 2) * P.X R.cells := by
  have c0 := T.c0
  have Γ0 := T.Γ0
  have k0 := T.k0
  have K0 := T.K0
  have Λ0 := T.Λ0
  have e1 : ∑ W, lam ^ 2 * bN P (rs (F W)) = l ^ 2 := by rw [← Finset.mul_sum, H.bNsum S hF, S.ll]
  refine ⟨e1, ?_⟩
  have e2 : ∑ W : Tl l g B, W.1.sd l ^ 2 ≤ 2 * l ^ 2 := by
    rw [← e1, Finset.mul_sum]
    refine Finset.sum_le_sum fun W _ => ?_
    have h1 := (H.wt_n S T.d0 T.d1 W).1
    have w0 := W.1.sd_pos S.l0
    have h2 := mul_le_mul_of_nonneg_right T.lo (sq_nonneg (W.1.sd l))
    have h3 : ε * W.1.sd l ^ 2 ≤ 1 / 1000 * W.1.sd l ^ 2 := mul_le_mul_of_nonneg_right T.e1 (sq_nonneg _)
    rw [Bxs.bNF hF W]; linarith [sq_nonneg (W.1.sd l)]
  unfold tb
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, e1, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, H.xw_sum S]
  gcongr

end PlanarLayout
