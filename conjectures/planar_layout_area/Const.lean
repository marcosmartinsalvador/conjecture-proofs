import conjectures.planar_layout_area.Clm

/-! The constants exist. -/

noncomputable section

namespace PlanarLayout

/-- the constants of the coarse world -/
theorem wld_ex {k : ℝ} (k0 : 0 ≤ k) (hk : k ≤ 1 / 10 ^ 46) : ∃ Kf, Wld (1 / 100) (14 / 5) (1 / 10 ^ 12) Kf k (1 / (2 * 10 ^ 17)) (10 ^ 8) ∧ Kf * (1 / 10 ^ 12) ^ 2 = 16 * (10 ^ 8 * k) := by
  refine ⟨16 * (10 ^ 8 * k) * 10 ^ 24, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, k0, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals first
    | (unfold lamOf; norm_num; done)
    | (norm_num; done)
    | positivity
    | (norm_num at hk ⊢; linarith)

/-- the constants chosen last, without `L` -/
theorem top_ex {C0 CL Γ L0 ε M1 r1 r2 r3 : ℝ} (hC : 1 ≤ C0) (hCL : 1 ≤ CL) (Γ0 : 0 < Γ) (hL0 : 1 ≤ L0) (hε : 1 / (200 * L0) ≤ ε) (m0 : 0 < M1) (r10 : 0 ≤ r1) (r20 : 0 ≤ r2) (r30 : 0 ≤ r3) :
    ∃ η ζ ε2 M K0 : ℝ, (0 < η ∧ ζ = 1053 * C0 / η ∧ 10080 * CL * η ≤ 1 ∧ 3780 * η ≤ 1 ∧ 1260 * η * L0 ≤ 1 / 1000) ∧ (0 < ε2 ∧ ε2 ≤ ε ∧ ε2 * L0 ≤ 1 / 200 ∧ M * (2 + 2 * CL) ≤ ε2 * K0) ∧ (0 < M ∧ 0 < K0 ∧ M1 ≤ M ∧ 5 * Γ * ζ ≤ M ∧ 10 ^ 11 * C0 * Γ ≤ M ∧ 11100 * η * K0 = M) ∧
      r1 ≤ K0 ∧ r2 ≤ K0 ∧ r3 ≤ K0 ∧ 5 * Γ * ζ ≤ K0 ∧ 4 * 10 ^ 9 * C0 * Γ ≤ K0 ∧ 2 * 10 ^ 13 * C0 * L0 * Γ ≤ K0 ∧ 12000 * ζ * L0 * Γ ≤ K0 := by
  have L00 : 0 < L0 := by linarith
  have C00 : 0 < C0 := by linarith
  have CL0 : 0 < CL := by linarith
  obtain ⟨ε2, hε2⟩ : ∃ ε2 : ℝ, ε2 = 1 / (200 * L0) := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = (2 + 2 * CL) * (200 * L0) + 1 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (11100 * A') := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = 1053 * C0 / η := ⟨_, rfl⟩
  have ε20 : 0 < ε2 := by rw [hε2]; positivity
  have A'0 : 0 < A' := by rw [hA']; positivity
  have a4 : CL * 1 ≤ CL * L0 := by gcongr
  have a3 : L0 * 1 ≤ L0 * CL := by gcongr
  have a1 : 800 * L0 ≤ A' := by rw [hA']; linarith
  have a2 : CL ≤ A' := by rw [hA']; linarith
  have a5 : 1 ≤ A' := by rw [hA']; linarith
  have η0 : 0 < η := by rw [hη]; positivity
  have ζ0 : 0 < ζ := by rw [hζ]; positivity
  have ηA : 11100 * η * A' = 1 := by rw [hη]; field_simp
  have εA : 2 + 2 * CL ≤ ε2 * A' := by
    rw [hε2, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), hA']; linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = M1 + 5 * Γ * ζ + 10 ^ 11 * C0 * Γ + r1 + r2 + r3 + 4 * 10 ^ 9 * C0 * Γ + 2 * 10 ^ 13 * C0 * L0 * Γ + 12000 * ζ * L0 * Γ := ⟨_, rfl⟩
  have u3 : 0 < 5 * Γ * ζ := by positivity
  have u4 : 0 < 10 ^ 11 * C0 * Γ := by positivity
  have u6 : 0 < 4 * 10 ^ 9 * C0 * Γ := by positivity
  have u7 : 0 < 2 * 10 ^ 13 * C0 * L0 * Γ := by positivity
  have u8 : 0 < 12000 * ζ * L0 * Γ := by positivity
  have M0 : 0 < M := by linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = A' * M := ⟨_, rfl⟩
  have KM : M ≤ K0 := by rw [hK0]; exact le_mul_of_one_le_left M0.le a5
  refine ⟨η, ζ, ε2, M, K0, ⟨η0, hζ, ?_, ?_, ?_⟩, ⟨ε20, by rw [hε2]; exact hε, le_of_eq (by rw [hε2]; field_simp), ?_⟩, ⟨M0, by linarith, by linarith, by linarith, by linarith, ?_⟩, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · have : CL * η ≤ A' * η := by gcongr
    linarith
  · have : 1 * η ≤ A' * η := by gcongr
    linarith
  · have : 800 * L0 * η ≤ A' * η := by gcongr
    linarith
  · calc M * (2 + 2 * CL) ≤ M * (ε2 * A') := by gcongr
      _ = _ := by rw [hK0]; ring
  · calc 11100 * η * K0 = 11100 * η * A' * M := by rw [hK0]; ring
      _ = _ := by rw [ηA, one_mul]

/-- **The constants exist.** `lam` grows like `√L`; all other constants do not depend on `L`. -/
theorem cst_ex {C0 CL : ℝ} (hC : 1 ≤ C0) (hCL : 1 ≤ CL) : ∃ c Γ M c5 K0 ζ : ℝ, 0 < c ∧ c ≤ 1 / 100 ∧ 0 ≤ Γ ∧ 0 ≤ M ∧ 0 < K0 ∧ ∀ L : ℝ, 1 ≤ L →
    ∃ ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g η ε2 : ℝ, ∃ m : ℕ, Cst C0 CL L c Γ (K0 * √L) M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g η ζ ε2 m := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (10 ^ 23 * 2 ^ 80) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 3 * 2 ^ 80 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (4 * 10 ^ 19) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / 10 ^ 19 := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = 10 ^ 66 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 / 10 ^ 120 := ⟨_, rfl⟩
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = 9800 * g ^ 2 := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ L0 : ℝ, L0 = 10 ^ 175 := ⟨_, rfl⟩
  obtain ⟨c5, hc5⟩ : ∃ c5 : ℝ, c5 = 16 * 10 ^ 50 * (4 * θ * g) ^ 2 := ⟨_, rfl⟩
  obtain ⟨c6, hc6⟩ : ∃ c6 : ℝ, c6 = 2 * (10 ^ 50 + c5 + 2600 / θ ^ 2 + 30000) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 32 + 33 / θ ^ 2 := ⟨_, rfl⟩
  obtain ⟨KL, hKL⟩ : ∃ KL : ℝ, KL = C0 * (1936 / θ + 1) := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = 648 * C0 / θ ^ 3 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = δ ^ 2 * (1 / (9800 * g ^ 2)) / 19200 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 3 * 10 ^ 8 + 520 / (1 / 100) := ⟨_, rfl⟩
  obtain ⟨M1, hM1⟩ : ∃ M1 : ℝ, M1 = ((7 * Γ * K + 320 / (1 / 100) * (K + 1) + 32768 * E) * KL + 4 * Γ * K2) / κ := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have g0 : 0 < g := by rw [hg]; positivity
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have ε0 : 0 < ε := by rw [hε]; positivity
  have Γ0 : 0 < Γ := by rw [hΓ]; positivity
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have L00 : 0 < L0 := by rw [hL0]; positivity
  have c50 : 0 < c5 := by rw [hc5]; positivity
  have c60 : 0 < c6 := by rw [hc6]; positivity
  have Kp : 0 < K := by rw [hK]; positivity
  have KLp : 0 < KL := by rw [hKL]; positivity
  have K2p : 0 < K2 := by rw [hK2]; positivity
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have E0 : 0 < E := by rw [hE]; positivity
  have M10 : 0 < M1 := by rw [hM1]; positivity
  have Mκ1 : M1 * κ = (7 * Γ * K + 320 / (1 / 100) * (K + 1) + 32768 * E) * KL + 4 * Γ * K2 := by rw [hM1]; field_simp
  have L01 : 1 ≤ L0 := by rw [hL0]; norm_num
  have e2 : 1 / (200 * L0) ≤ ε := by rw [hε, hL0]; norm_num
  obtain ⟨η, ζ, ε2, M, K0, ⟨η0, hζ, η1, η2, η3⟩, ⟨ε20, ε12, v1, l3⟩, ⟨M0, K00, MM, b2, j2, j3⟩, k1, k2, k3, b1, j1, v3, v4⟩ := top_ex (r1 := Γ * (2 * KL) / τ) (r2 := 2 * Γ * K2) (r3 := 640000 / (1 / 100) * c6 + 1) hC hCL Γ0 L01 e2 M10 (by positivity) (by positivity) (by positivity)
  have Mκ : (7 * Γ * K + 320 / (1 / 100) * (K + 1) + 32768 * E) * KL + 4 * Γ * K2 ≤ M * κ := by
    rw [← Mκ1]; gcongr
  have p1 : 0 ≤ 4 * Γ * K2 := by positivity
  have p2 : 0 ≤ (7 * Γ * K + 320 / (1 / 100) * (K + 1) + 32768 * E) * KL := by positivity
  refine ⟨1 / 100, Γ, M, c5, K0, ζ, by norm_num, le_rfl, Γ0.le, M0.le, K00, fun L hL => ?_⟩
  have r1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have r2 : √L ^ 2 = L := Real.sq_sqrt (by linarith)
  have lk : K0 ≤ K0 * √L := le_mul_of_one_le_right K00.le r1
  refine ⟨ε, θ, δ, 12 / θ, 10 ^ 50, C1, L0, c6, τ, 1 / 10 ^ 46, 14 / 5, 1 / 10 ^ 12, 1 / (2 * 10 ^ 17), 10 ^ 8, K, KL, K2, κ, E, g, η, ε2, 80, ?_⟩
  exact {
    C01 := hC
    hCL := hCL
    hL := hL
    c0 := by norm_num
    c2 := le_rfl
    wld := fun k h1 h2 => wld_ex h1 h2
    Γ1 := by rw [hΓ]; norm_num
    l0 := by positivity
    M0 := M0.le
    e0 := ε0
    e1 := by rw [hε]; norm_num
    e2 := by rw [hε]; norm_num
    e3 := by rw [hε]; norm_num
    hm := by norm_num
    hg := hg
    lo := by rw [hε, hδ]; norm_num
    hi := by rw [hε, hδ]; norm_num
    d0 := δ0
    d1 := by rw [hδ]; norm_num
    θ0 := θ0
    θ1 := by rw [hθ]; norm_num
    hd := by rw [hθ, hg, hδ]; norm_num
    r1 := by rw [hθ]; norm_num
    r2 := le_of_eq (by field_simp)
    r3 := by rw [hθ]; norm_num
    f1 := by norm_num
    f2 := by rw [hθ, hg]; norm_num
    hC1 := le_of_eq hC1.symm
    hc5 := le_of_eq hc5.symm
    c50 := c50
    hK := hK
    hKL := hKL
    hK2 := hK2
    hκ := hκ
    hE := hE
    G1 := by rw [hΓ]; norm_num
    G2 := by rw [hE, hC1, hg, hΓ]; norm_num
    G3 := by rw [hε, hΓ]; norm_num
    G4 := by rw [hΓ]; norm_num
    t0 := τ0
    t1 := by rw [hK, hθ, hτ, hε]; norm_num
    t2 := by rw [hK, hθ, hτ, hε]; norm_num
    t3 := by rw [hτ]; norm_num
    L1 := by rw [hL0]; norm_num
    L2 := by rw [hC1, hg, hτ, hL0]; norm_num
    M1 := (le_add_of_nonneg_right p1).trans Mκ
    M2 := (le_add_of_nonneg_left p2).trans Mκ
    h6 := le_of_eq hc6.symm
    l1 := by
      have := k1.trans lk
      rw [div_le_iff₀ τ0] at this
      exact this.trans (le_of_eq (mul_comm _ _))
    l2 := k2.trans lk
    l3 := by
      calc M * (2 + 2 * CL) * √L ≤ ε2 * K0 * √L := by gcongr
        _ ≤ ε * K0 * √L := by gcongr
        _ = _ := by ring
    η0 := η0
    hζ := hζ
    η1 := η1
    η2 := η2
    η3 := η3
    b1 := by gcongr
    b2 := b2
    j1 := by gcongr
    j2 := j2
    j3 := le_of_eq (by rw [← j3]; ring)
    v0 := ε20.le
    v1 := v1
    v2 := by
      calc M * (2 + 2 * CL) * √L ≤ ε2 * K0 * √L := by gcongr
        _ = _ := by ring
    v3 := by gcongr
    v4 := by gcongr
    l5 := by
      rw [mul_pow, r2]
      have h2 : 640000 / (1 / 100) * c6 ≤ K0 ^ 2 := by nlinarith only [k3, c60, K00]
      calc 640000 / (1 / 100) * (c6 * L) = 640000 / (1 / 100) * c6 * L := by ring
        _ ≤ _ := by gcongr }

/-- **Every bag of every picture fits.** The size bound `U` may be any power of `2 ^ L`. -/
theorem all_fit {C0 CL : ℝ} (hC : 1 ≤ C0) (hCL : 1 ≤ CL) : ∃ c Γ M c5 K0 ζ : ℝ, 0 < c ∧ c ≤ 1 / 100 ∧ 0 ≤ Γ ∧ 0 ≤ M ∧ 0 < K0 ∧ ∀ L : ℝ, 1 ≤ L → ∀ {N : Type} [Fintype N] {G : SimpleGraph N} (P : Pic G C0), (∀ v : N, {e | e ∈ G.edgeSet ∧ v ∈ e}.ncard ≤ 4) →
    ∀ U : ℝ, 8 * (Real.logb 2 (1 + U) + 1) ≤ 2 * CL * L → (∀ Z : Finset Cell, 2 * P.n Z ≤ U) → 2 * L ≤ U →
    ∀ B : Finset Itm, Bag P L ζ U B → Fits (.plain G) c 11 11 ∅ (bnd P B) (need P Γ (K0 * √L) M c5 L B) := by
  obtain ⟨c, Γ, M, c5, K0, ζ, h1, h2, h3, h4, h5, h6⟩ := cst_ex hC hCL
  refine ⟨c, Γ, M, c5, K0, ζ, h1, h2, h3, h4, h5, fun L hL {N} _ G P hdeg U hU hPU hLU => ?_⟩
  obtain ⟨ε, θ, δ, ρ, cf, C1, L0, c6, τ, k1, A, eps, δw, C, K, KL, K2, κ, E, g, η, ε2, m, Q⟩ := h6 L hL
  exact Q.claim hdeg hU hPU hLU

end PlanarLayout
