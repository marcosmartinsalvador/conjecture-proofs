import conjectures.schwartz_eisenstein_isoperimetric.SumDist2

/-!
# The distance-sum identity on `𝒯(1 + nα)` (PROOF.md Lemma B (ii))

`d_A(v) + d_B(v) + d_C(v) = 2n + 1` for every vertex `v` that is not a cone point. Tested by
program for `n ≤ 6` (and by a second program, written separately, for `n ≤ 30`).

Proof. `dX n X z` is the least hex distance from `z` to a lift of `X`, and the lifts of `X`
are the points `β u` with `u.1 - u.2 ≡ X (mod 3)` (`sd_dX_eq`, `sd_dX_le`). The arithmetic is
in `SumDist2.lean`: the lower bound holds for every triple of lifts (`sd_lower_arith`, the
triangle inequality and the nine nearest configurations); for the upper bound `z` lies in a
triangle of `β𝒯` (up or down), whose corners are lifts of the three cone points, and the
hex distances to the corners add up to `2n + 1` (`sd_upper_arith`; a down triangle is
reduced to `Δ₀` by `w ↦ β(1 + α) - w`, coordinatewise).
-/

namespace Schwartz

/-- The multiplier of the chosen lift: `coneLift n X = β (sdP X)`. -/
def sdP (X : Fin 3) : Pt := ![(0, 0), (1, 0), (-1, 0)] X

theorem sd_coneLift_eq (n : ℕ) (X : Fin 3) : coneLift n X = emul (bN n) (sdP X) := by
  fin_cases X <;> simp [coneLift, sdP, bN, emul] <;> rfl

theorem sd_sdP_res (X : Fin 3) : ((sdP X).1 - (sdP X).2) % 3 = ((X : ℕ) : ℤ) := by
  fin_cases X <;> simp [sdP]

theorem sd_c0 : (((0 : Fin 3) : ℕ) : ℤ) = 0 := rfl
theorem sd_c1 : (((1 : Fin 3) : ℕ) : ℤ) = 1 := rfl
theorem sd_c2 : (((2 : Fin 3) : ℕ) : ℤ) = 2 := rfl

/-- Lifts `β u`, `β p` with `u ≡ p (mod 1 - ω)` are in one class. -/
theorem sd_vcls_lift (β u p : Pt) (h : (u.1 - u.2) % 3 = (p.1 - p.2) % 3) :
    vcls β (emul β u) = vcls β (emul β p) := by
  obtain ⟨v, hv⟩ := (mem_one_sub_omg (u - p)).2
    (by simp only [Prod.fst_sub, Prod.snd_sub]; omega)
  rw [vcls_eq_iff]
  refine ⟨(0, emul (emul (2, -1) β) (-v)), ⟨-v, rfl⟩, ?_⟩
  have key : emul β u - emul β p = emul (emul (2, -1) β) v := by
    rw [← emul_sub, hv, emul_comm (2, -1) β, emul_assoc]
  simp only [gact, rotPow_zero, emul_neg, ← key]
  abel

theorem sd_dX_le (n : ℕ) (X : Fin 3) (z u : Pt) (hu : (u.1 - u.2) % 3 = ((X : ℕ) : ℤ)) :
    dX n X z ≤ hnorm (z - emul (bN n) u) := by
  unfold dX
  rw [sd_coneLift_eq, ← sd_vcls_lift (bN n) u (sdP X) (by rw [sd_sdP_res]; exact hu)]
  exact vdist_le _ _

theorem sd_dX_eq (n : ℕ) (X : Fin 3) (z : Pt) :
    ∃ u : Pt, (u.1 - u.2) % 3 = ((X : ℕ) : ℤ) ∧ dX n X z = hnorm (z - emul (bN n) u) := by
  obtain ⟨a, b, ha, hb, hab⟩ :=
    dist_attained (bN n) (vcls (bN n) (coneLift n X)) (vcls (bN n) z)
  obtain ⟨g, hg, hgb⟩ := (vcls_eq_iff (bN n) z b).1 hb.symm
  have ha' : vcls (bN n) (gact (ginv g) a) = vcls (bN n) (emul (bN n) (sdP X)) := by
    rw [vcls_gact (InG_ginv hg), ha, sd_coneLift_eq]
  obtain ⟨u, hu, hres⟩ := dist_lift_cone (sdP X) _ ha'
  refine ⟨u, by rw [hres, sd_sdP_res], ?_⟩
  have hz : gact (ginv g) b = z := by rw [hgb, gact_ginv]
  calc dX n X z = hnorm (b - a) := hab.symm
    _ = hnorm (gact (ginv g) b - gact (ginv g) a) := (dist_hnorm_gact _ _ _).symm
    _ = hnorm (z - emul (bN n) u) := by rw [hz, hu]

theorem sd_notcone {n : ℕ} {z : Pt}
    (hz : ∀ X : Fin 3, vcls (bN n) z ≠ vcls (bN n) (coneLift n X)) (u : Pt) :
    z ≠ emul (bN n) u := by
  intro hzu
  have hr : (u.1 - u.2) % 3 = 0 ∨ (u.1 - u.2) % 3 = 1 ∨ (u.1 - u.2) % 3 = 2 := by omega
  rcases hr with h | h | h
  · exact hz 0 (by rw [hzu, sd_coneLift_eq]; exact sd_vcls_lift _ _ _ (by simp [sdP, h]))
  · exact hz 1 (by rw [hzu, sd_coneLift_eq]; exact sd_vcls_lift _ _ _ (by simp [sdP, h]))
  · exact hz 2 (by rw [hzu, sd_coneLift_eq]; exact sd_vcls_lift _ _ _ (by simp [sdP, h]))

/-- Three multipliers with residues `ρ, ρ + 1, ρ + 2` bound the sum of the three distances. -/
theorem sd_le3 (n : ℕ) (z v0 v1 v2 : Pt)
    (h1 : (v1.1 - v1.2) % 3 = ((v0.1 - v0.2) + 1) % 3)
    (h2 : (v2.1 - v2.2) % 3 = ((v0.1 - v0.2) + 2) % 3) :
    dX n 0 z + dX n 1 z + dX n 2 z ≤
      hnorm (z - emul (bN n) v0) + hnorm (z - emul (bN n) v1) + hnorm (z - emul (bN n) v2) := by
  have hr : (v0.1 - v0.2) % 3 = 0 ∨ (v0.1 - v0.2) % 3 = 1 ∨ (v0.1 - v0.2) % 3 = 2 := by omega
  rcases hr with h | h | h
  · have a0 := sd_dX_le n 0 z v0 (by rw [sd_c0]; omega)
    have a1 := sd_dX_le n 1 z v1 (by rw [sd_c1]; omega)
    have a2 := sd_dX_le n 2 z v2 (by rw [sd_c2]; omega)
    omega
  · have a0 := sd_dX_le n 1 z v0 (by rw [sd_c1]; omega)
    have a1 := sd_dX_le n 2 z v1 (by rw [sd_c2]; omega)
    have a2 := sd_dX_le n 0 z v2 (by rw [sd_c0]; omega)
    omega
  · have a0 := sd_dX_le n 2 z v0 (by rw [sd_c2]; omega)
    have a1 := sd_dX_le n 0 z v1 (by rw [sd_c0]; omega)
    have a2 := sd_dX_le n 1 z v2 (by rw [sd_c1]; omega)
    omega

theorem sumdist {n : ℕ} (hn : 1 ≤ n) (z : Pt)
    (hz : ∀ X : Fin 3, vcls (bN n) z ≠ vcls (bN n) (coneLift n X)) :
    dX n 0 z + dX n 1 z + dX n 2 z = 2 * n + 1 := by
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have eb : bN n = ((1 : ℤ), (n : ℤ)) := rfl
  obtain ⟨u0, h0, e0⟩ := sd_dX_eq n 0 z
  obtain ⟨u1, h1, e1⟩ := sd_dX_eq n 1 z
  obtain ⟨u2, h2, e2⟩ := sd_dX_eq n 2 z
  rw [sd_c0] at h0
  rw [sd_c1] at h1
  rw [sd_c2] at h2
  have lo := sd_lower_arith n hn' z u0 u1 u2 h0 h1 h2
  rw [← eb] at lo
  obtain ⟨u, hu⟩ := sd_upper_arith n hn' z (by rw [← eb]; exact sd_notcone hz)
  rw [← eb] at hu
  rcases hu with h | h
  · have up := sd_le3 n z u (u + (1, 0)) (u + (0, 1))
      (by simp only [Prod.fst_add, Prod.snd_add]; omega)
      (by simp only [Prod.fst_add, Prod.snd_add]; omega)
    omega
  · have up := sd_le3 n z (u + (1, 1)) (u + (1, 0)) (u + (0, 1))
      (by simp only [Prod.fst_add, Prod.snd_add]; omega)
      (by simp only [Prod.fst_add, Prod.snd_add]; omega)
    omega

end Schwartz
