import conjectures.planar_layout_area.NodeB
import conjectures.planar_layout_area.NodeA
import conjectures.planar_layout_area.Wire

/-! The constants, and the step for a bag with a heavy rectangle. -/

noncomputable section

namespace PlanarLayout

open Classical Dq

/-- **All constants and what they have to satisfy.** -/
structure Cst (C0 CL L c Γ lam M c5 ε θ δ ρ cf C1 L0 c6 τ k1 A eps δw C K KL K2 κ E g η ζ ε2 : ℝ) (m : ℕ) : Prop where
  C01 : 1 ≤ C0
  hCL : 1 ≤ CL
  hL : 1 ≤ L
  c0 : 0 < c
  c2 : c ≤ 1 / 100
  wld : ∀ k, 0 ≤ k → k ≤ k1 → ∃ Kf, Wld c A eps Kf k δw C ∧ Kf * eps ^ 2 = 16 * (C * k)
  Γ1 : 1 ≤ Γ
  l0 : 0 < lam
  M0 : 0 ≤ M
  e0 : 0 < ε
  e1 : ε ≤ 1 / 1000
  e2 : 10 * ε ≤ δw
  e3 : ε ≤ c / 60
  hm : 14 ≤ m
  hg : g = 3 * 2 ^ m
  lo : 1 - ε ≤ (1 - 464 / 2 ^ m) ^ 2 * (1 - δ)
  hi : (1 + 230 / 2 ^ m) ^ 2 * (1 + δ) ≤ 1 + ε
  d0 : 0 < δ
  d1 : δ ≤ 1
  θ0 : 0 < θ
  θ1 : θ ≤ 1 / 2 / 2 ^ m
  hd : 100 * (4 * θ * g) ≤ δ
  r1 : 8 * 2 ^ m ≤ ρ
  r2 : 12 ≤ θ * ρ
  r3 : 24 * ρ ^ 2 ≤ (2 ^ (m + 1)) ^ 2 * cf
  f1 : 1 ≤ cf
  f2 : 24 ≤ (θ * g) ^ 2 * cf
  hC1 : 9800 * g ^ 2 ≤ C1
  hc5 : 16 * cf * (4 * θ * g) ^ 2 ≤ c5
  c50 : 0 < c5
  hK : K = 2 ^ 32 + 33 / θ ^ 2
  hKL : KL = C0 * (1936 / θ + 1)
  hK2 : K2 = 648 * C0 / θ ^ 3
  hκ : κ = δ ^ 2 * (1 / (9800 * g ^ 2)) / 19200
  hE : E = 3 * C + 520 / c
  G1 : C + 400 / c ≤ 8 / 10 * Γ
  G2 : 480 / c + 288 * E * C1 ≤ Γ / 4
  G3 : 400 / c ≤ ε * Γ
  G4 : 2 * 10 ^ 6 / c ^ 2 ≤ Γ
  t0 : 0 < τ
  t1 : (K + 9) * τ ≤ ε
  t2 : 100 / c * ((33066 + K) * τ) ≤ ε / 2
  t3 : 33056 * τ ≤ k1
  L1 : 10 ≤ L0
  L2 : 2 * C1 ≤ τ * L0
  M1 : (7 * Γ * K + 320 / c * (K + 1) + 32768 * E) * KL ≤ M * κ
  M2 : 4 * Γ * K2 ≤ M * κ
  h6 : 2 * (cf + c5 + 2600 / θ ^ 2 + 30000) ≤ c6
  l1 : Γ * (2 * KL) ≤ τ * lam
  l2 : 2 * Γ * K2 ≤ lam
  l3 : M * (2 + 2 * CL) * √L ≤ ε * lam
  l5 : 640000 / c * (c6 * L) ≤ lam ^ 2
  η0 : 0 < η
  hζ : ζ = 1053 * C0 / η
  η1 : 10080 * CL * η ≤ 1
  η2 : 3780 * η ≤ 1
  η3 : 1260 * η * L0 ≤ 1 / 1000
  b1 : 5 * Γ * ζ * √L ≤ lam
  b2 : 5 * Γ * ζ ≤ M
  j1 : 4 * 10 ^ 9 * C0 * Γ * √L ≤ lam
  j2 : 10 ^ 11 * C0 * Γ ≤ M
  j3 : 11100 * η * lam ≤ M * √L
  v0 : 0 ≤ ε2
  v1 : ε2 * L0 ≤ 1 / 200
  v2 : M * (2 + 2 * CL) * √L ≤ ε2 * lam
  v3 : 2 * 10 ^ 13 * C0 * L0 * Γ * √L ≤ lam
  v4 : 12000 * ζ * L0 * Γ * √L ≤ lam

variable {N : Type*} [Fintype N] {G : SimpleGraph N} {C0 : ℝ} {P : Pic G C0} {R : Rct}

omit [Fintype N] in
theorem wR_le {L : ℝ} (hR : R.Ok) (hL : 1 ≤ L) : wR P R L ≤ 2 * P.n R.cells ∧ 0 ≤ wR P R L := by
  have n0 := P.n_nonneg R.cells
  have s0 := P.s_nonneg R.cells
  have a1 := hR.ar_pos
  have r1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have h1 : P.s R.cells ≤ √R.ar * √(P.n R.cells) := by
    rw [← Real.sqrt_mul (by linarith)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Rct.card_cells hR]; exact P.sq_le _
  have a2 : 0 < √R.ar := Real.sqrt_pos.2 (by linarith)
  have h2 : P.s R.cells * √(P.n R.cells / R.ar) ≤ P.n R.cells := by
    rw [Real.sqrt_div n0]
    calc P.s R.cells * (√(P.n R.cells) / √R.ar) ≤ √R.ar * √(P.n R.cells) * (√(P.n R.cells) / √R.ar) := by gcongr
      _ = √(P.n R.cells) ^ 2 := by field_simp
      _ = _ := Real.sq_sqrt n0
  have h3 : P.n R.cells / √L ≤ P.n R.cells := div_le_self n0 r1
  unfold wR
  exact ⟨by linarith, by positivity⟩

omit [Fintype N] in
/-- the bound for the lines of a tile -/
theorem lines_ok {lam l n L KL σ C0' θ : ℝ} (hR : R.Ok) (hL : 1 ≤ L) (hC : 0 ≤ C0') (θ0 : 0 < θ) (l0 : 0 < l) (lam0 : 0 < lam) (hn : n = P.n R.cells) (n0 : 0 < n) (ll : l ^ 2 = lam ^ 2 * n) (hKL : KL = C0' * (1936 / θ + 1)) (hσ : lam * √L ≤ σ) {w : ℝ} (hw : 0 < w) (hw' : R.ar ≤ 3 * w ^ 2) :
    C0' * (968 / θ * P.s R.cells * σ / (l * w) + 1) ≤ KL * wR P R L / (lam * n) * σ := by
  have s0 := P.s_nonneg R.cells
  have a1 := hR.ar_pos
  have a2 : 0 < √R.ar := Real.sqrt_pos.2 (by linarith)
  have r1 : 1 ≤ √L := Real.one_le_sqrt.2 hL
  have r0 : 0 < √L := by linarith
  have σ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have hl : l = lam * √n := by
    have : l ^ 2 = (lam * √n) ^ 2 := by rw [ll, mul_pow, Real.sq_sqrt n0.le]
    exact (pow_left_inj₀ l0.le (by positivity) two_ne_zero).1 this
  have q0 : 0 < √n := Real.sqrt_pos.2 n0
  have q2 : √n ^ 2 = n := Real.sq_sqrt n0.le
  obtain ⟨a, ha⟩ : ∃ a, a = P.s R.cells * σ / (√R.ar * l) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  have h1 : KL * wR P R L / (lam * n) * σ = KL * (a + σ / (lam * √L)) := by
    unfold wR
    rw [← hn, Real.sqrt_div n0.le, ha, hl]
    have : lam * n = lam * √n * √n := by rw [mul_assoc, ← pow_two, q2]
    rw [this]
    have e : n / √L = √n * √n / √L := by rw [← pow_two, q2]
    rw [e]
    field_simp
  have h2 : 1 ≤ σ / (lam * √L) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : √R.ar ≤ 2 * w := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have h4 : P.s R.cells * σ / (l * w) ≤ 2 * a := by
    rw [ha, div_le_iff₀ (by positivity)]
    have : 2 * (P.s R.cells * σ / (√R.ar * l)) * (l * w) = P.s R.cells * σ * (2 * w / √R.ar) := by field_simp
    rw [this]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [le_div_iff₀ a2]; linarith
  have KL0 : 0 ≤ KL := by rw [hKL]; positivity
  rw [h1]
  calc C0' * (968 / θ * P.s R.cells * σ / (l * w) + 1) = C0' * (968 / θ * (P.s R.cells * σ / (l * w)) + 1) := by ring
    _ ≤ C0' * (968 / θ * (2 * a) + 1) := by gcongr
    _ ≤ C0' * ((1936 / θ + 1) * (a + 1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hC
      have : 0 ≤ 1936 / θ := by positivity
      have e : 968 / θ * (2 * a) = 1936 / θ * a := by ring
      rw [e]; linarith
    _ = KL * (a + 1) := by rw [hKL]; ring
    _ ≤ _ := by gcongr

end PlanarLayout
