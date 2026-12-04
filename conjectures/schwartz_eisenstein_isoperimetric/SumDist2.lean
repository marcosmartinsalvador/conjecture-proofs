import conjectures.schwartz_eisenstein_isoperimetric.Embed

/-!
# Arithmetic for the distance-sum identity (PROOF.md Lemma B (ii))

Pure lattice arithmetic with `β = (1, n) = 1 + n α`, `n : ℤ`, `n ≥ 1`, used by `SumDist.lean`.
The lifts of the three cone points are `β u` with `u.1 - u.2 ≡ 0, 1, 2 (mod 3)`.

* `sd_coord`: on the triangle `Δ₀ = conv(0, β, αβ)` (described by `A = (n+1)x + ny ≥ 0`,
  `B = y - nx ≥ 0`, `A + B ≤ N(β)`), every lattice point other than a corner has hex distances
  to the corners adding up to `2n + 1`.
* `sd_lower_arith`: for every point `z` and every triple of lifts of the three cone points the
  hex distances add up to at least `2n + 1` (triangle inequality, and the nine nearest
  configurations, `sd_unit1`, `sd_nine`).
* `sd_upper_arith`: every point `z ∉ βL` lies in a triangle `β(u + Δ)` of `β𝒯`, up or down
  (division with remainder by `β`, via `z β̄`), whose corners give the sum `2n + 1`.
-/

namespace Schwartz

theorem sd_coord (n x y : ℤ) (hn : 1 ≤ n) (hA : 0 ≤ (n + 1) * x + n * y) (hB : 0 ≤ y - n * x)
    (hAB : x + (n + 1) * y ≤ n * n + n + 1) (h0 : (x, y) ≠ ((0 : ℤ), (0 : ℤ)))
    (h1 : (x, y) ≠ ((1 : ℤ), n)) (h2 : (x, y) ≠ (-n, n + 1)) :
    (hnorm (x, y) : ℤ) + hnorm (x - 1, y - n) + hnorm (x + n, y - n - 1) = 2 * n + 1 := by
  have hN : 0 < n * n + n + 1 := by nlinarith
  -- x ≤ 1, and x = 1 only at β
  have kx : x * (n * n + n + 1) ≤ 1 * (n * n + n + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hB (show (0 : ℤ) ≤ n + 1 by linarith)]
  have hx1 : x ≤ 1 := le_of_mul_le_mul_right kx hN
  have hx : x ≤ 0 := by
    by_contra hc
    have hx' : x = 1 := by omega
    subst hx'
    have : n ≤ y := by linarith
    have : (n + 1) * y ≤ (n + 1) * n := by linarith
    have : y ≤ n := le_of_mul_le_mul_left this (by linarith)
    exact h1 (by rw [show y = n by omega])
  -- x + y ≥ 0, and = 0 only at 0
  have ks : 0 ≤ (x + y) * (n * n + n + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hA (show (0 : ℤ) ≤ n + 1 by linarith)]
  have hs0 : 0 ≤ x + y := nonneg_of_mul_nonneg_left ks hN
  have hs : 1 ≤ x + y := by
    by_contra hc
    have e : x + y = 0 := by omega
    have : 0 ≤ x := by nlinarith
    have hx0 : x = 0 := by omega
    exact h0 (by rw [hx0, show y = 0 by omega])
  -- y ≤ n + 1, and = n + 1 only at αβ
  have ky : y * (n * n + n + 1) ≤ (n + 1) * (n * n + n + 1) := by
    nlinarith [mul_le_mul_of_nonneg_left hAB (show (0 : ℤ) ≤ n + 1 by linarith)]
  have hy1 : y ≤ n + 1 := le_of_mul_le_mul_right ky hN
  have hy : y ≤ n := by
    by_contra hc
    have hy' : y = n + 1 := by omega
    subst hy'
    have : x ≤ -n := by nlinarith
    have : -n ≤ x := by
      have : (n + 1) * (-n) ≤ (n + 1) * x := by nlinarith
      exact le_of_mul_le_mul_left this (by linarith)
    exact h2 (by rw [show x = -n by omega])
  simp only [hnorm]
  omega

/-- A multiplier `s ≡ 1 (mod 1 - ω)` with `h(β s) ≤ 2n + 1` is one of `1, ω², ω`. -/
theorem sd_unit1 (n : ℤ) (hn : 1 ≤ n) (s : Pt) (hs : (s.1 - s.2) % 3 = 1)
    (h : (hnorm (emul (1, n) s) : ℤ) ≤ 2 * n + 1) :
    s = (1, 0) ∨ s = (0, -1) ∨ s = (-1, 1) := by
  have hN : normSq s % 3 = 1 := by
    obtain ⟨x, y⟩ := s
    simp only [normSq] at *
    have : x ^ 2 + x * y + y ^ 2 = (x - y) ^ 2 + 3 * (x * y) := by ring
    rw [this]; simp [Int.add_mul_emod_self_left, pow_two, Int.mul_emod, hs]
  have hpos : 0 ≤ normSq s := normSq_nonneg s
  rcases (show normSq s = 1 ∨ 4 ≤ normSq s by omega) with h1 | h4
  · have hb := three_hnorm_sq_le s
    rw [h1] at hb
    have hh : hnorm s ≤ 1 := by
      by_contra hc
      push Not at hc
      have : (2 : ℤ) ≤ hnorm s := by exact_mod_cast hc
      nlinarith
    obtain ⟨x, y⟩ := s
    simp only [hnorm] at hh
    have hx : x.natAbs ≤ 1 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh)
    have hy : y.natAbs ≤ 1 := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh)
    have hx' : -1 ≤ x ∧ x ≤ 1 := by omega
    have hy' : -1 ≤ y ∧ y ≤ 1 := by omega
    simp only at hs h1
    rcases hx' with ⟨hx1, hx2⟩; rcases hy' with ⟨hy1, hy2⟩
    interval_cases x <;> interval_cases y <;> simp_all [normSq]
  · exfalso
    have e1 := normSq_le_hnorm_sq (emul (1, n) s)
    rw [normSq_emul] at e1
    have e2 : normSq ((1 : ℤ), n) = n * n + n + 1 := by simp [normSq]; ring
    rw [e2] at e1
    have h0 : (0 : ℤ) ≤ hnorm (emul (1, n) s) := by positivity
    have : (hnorm (emul (1, n) s) : ℤ) ^ 2 ≤ (2 * n + 1) ^ 2 := by nlinarith
    nlinarith

theorem sd_hge (v : Pt) : v.1 ≤ (hnorm v : ℤ) ∧ -v.1 ≤ (hnorm v : ℤ) ∧ v.2 ≤ (hnorm v : ℤ) ∧
    -v.2 ≤ (hnorm v : ℤ) ∧ v.1 + v.2 ≤ (hnorm v : ℤ) ∧ -(v.1 + v.2) ≤ (hnorm v : ℤ) := by
  simp only [hnorm]; omega

/-- The nine configurations of the lower bound. -/
theorem sd_nine (n : ℤ) (_hn : 1 ≤ n) (w s t : Pt)
    (hs : s = (1, 0) ∨ s = (0, -1) ∨ s = (-1, 1)) (ht : t = (1, 0) ∨ t = (0, -1) ∨ t = (-1, 1)) :
    2 * n + 1 ≤ (hnorm w : ℤ) + hnorm (w - emul (1, n) s) + hnorm (w + emul (1, n) t) := by
  have f1 := sd_hge w
  have f2 := sd_hge (w - emul (1, n) s)
  have f3 := sd_hge (w + emul (1, n) t)
  generalize (hnorm w : ℤ) = A at *
  generalize (hnorm (w - emul (1, n) s) : ℤ) = B at *
  generalize (hnorm (w + emul (1, n) t) : ℤ) = C at *
  obtain ⟨x, y⟩ := w
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
    simp only [emul, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at f1 f2 f3 <;>
    omega

theorem sd_tri (z a b : Pt) : hnorm (b - a) ≤ hnorm (z - a) + hnorm (z - b) := by
  have h := hnorm_add_le (z - a) (b - z)
  rw [show z - a + (b - z) = b - a by abel, hnorm_sub_comm b z] at h
  exact h

/-- Lower bound for every triple of lifts. -/
theorem sd_lower_arith (n : ℤ) (hn : 1 ≤ n) (z u0 u1 u2 : Pt) (h0 : (u0.1 - u0.2) % 3 = 0)
    (h1 : (u1.1 - u1.2) % 3 = 1) (h2 : (u2.1 - u2.2) % 3 = 2) :
    2 * n + 1 ≤ (hnorm (z - emul (1, n) u0) : ℤ) + hnorm (z - emul (1, n) u1) +
      hnorm (z - emul (1, n) u2) := by
  have hb : (hnorm ((1 : ℤ), n) : ℤ) = n + 1 := by simp only [hnorm]; omega
  have p01 : (hnorm ((1 : ℤ), n) : ℤ) ≤ hnorm (emul (1, n) u1 - emul (1, n) u0) := by
    rw [← emul_sub]
    exact_mod_cast hnorm_le_of_cong _ (u1 - u0) (by simp only [Prod.fst_sub, Prod.snd_sub]; omega)
  have p12 : (hnorm ((1 : ℤ), n) : ℤ) ≤ hnorm (emul (1, n) u2 - emul (1, n) u1) := by
    rw [← emul_sub]
    exact_mod_cast hnorm_le_of_cong _ (u2 - u1) (by simp only [Prod.fst_sub, Prod.snd_sub]; omega)
  have p20 : (hnorm ((1 : ℤ), n) : ℤ) ≤ hnorm (emul (1, n) u0 - emul (1, n) u2) := by
    rw [← emul_sub]
    exact_mod_cast hnorm_le_of_cong _ (u0 - u2) (by simp only [Prod.fst_sub, Prod.snd_sub]; omega)
  have t01 : (hnorm (emul (1, n) u1 - emul (1, n) u0) : ℤ) ≤
      hnorm (z - emul (1, n) u0) + hnorm (z - emul (1, n) u1) := by exact_mod_cast sd_tri _ _ _
  have t12 : (hnorm (emul (1, n) u2 - emul (1, n) u1) : ℤ) ≤
      hnorm (z - emul (1, n) u1) + hnorm (z - emul (1, n) u2) := by exact_mod_cast sd_tri _ _ _
  have t20 : (hnorm (emul (1, n) u0 - emul (1, n) u2) : ℤ) ≤
      hnorm (z - emul (1, n) u2) + hnorm (z - emul (1, n) u0) := by exact_mod_cast sd_tri _ _ _
  by_cases hP : 4 * n + 2 ≤ (hnorm (emul (1, n) u1 - emul (1, n) u0) : ℤ) +
      hnorm (emul (1, n) u2 - emul (1, n) u1) + hnorm (emul (1, n) u0 - emul (1, n) u2)
  · omega
  have hs := sd_unit1 n hn (u1 - u0) (by simp only [Prod.fst_sub, Prod.snd_sub]; omega)
    (by rw [emul_sub]; omega)
  have ht := sd_unit1 n hn (u0 - u2) (by simp only [Prod.fst_sub, Prod.snd_sub]; omega)
    (by rw [emul_sub]; omega)
  have e1 : z - emul (1, n) u1 = (z - emul (1, n) u0) - emul (1, n) (u1 - u0) := by
    rw [emul_sub]; abel
  have e2 : z - emul (1, n) u2 = (z - emul (1, n) u0) + emul (1, n) (u0 - u2) := by
    rw [emul_sub]; abel
  rw [e1, e2]
  exact sd_nine n hn _ _ _ hs ht

/-- Upper bound: every non-cone point lies in a triangle of `β𝒯` (up `β(u + Δ)` or down) whose
corners have hex distances adding up to `2n + 1`. -/
theorem sd_upper_arith (n : ℤ) (hn : 1 ≤ n) (z : Pt) (hz : ∀ u : Pt, z ≠ emul (1, n) u) :
    ∃ u : Pt,
      (hnorm (z - emul (1, n) u) : ℤ) + hnorm (z - emul (1, n) (u + (1, 0))) +
          hnorm (z - emul (1, n) (u + (0, 1))) = 2 * n + 1 ∨
      (hnorm (z - emul (1, n) (u + (1, 1))) : ℤ) + hnorm (z - emul (1, n) (u + (1, 0))) +
          hnorm (z - emul (1, n) (u + (0, 1))) = 2 * n + 1 := by
  obtain ⟨x, y⟩ := z
  have hN : 0 < n * n + n + 1 := by nlinarith
  set N := n * n + n + 1 with hNdef
  set A0 := (n + 1) * x + n * y with hA0def
  set B0 := y - n * x with hB0def
  have dA := Int.mul_ediv_add_emod A0 N
  have dB := Int.mul_ediv_add_emod B0 N
  have rA0 := Int.emod_nonneg A0 hN.ne'
  have rB0 := Int.emod_nonneg B0 hN.ne'
  have rA1 := Int.emod_lt_of_pos A0 hN
  have rB1 := Int.emod_lt_of_pos B0 hN
  set q1 := A0 / N
  set q2 := B0 / N
  set r1 := A0 % N
  set r2 := B0 % N
  refine ⟨(q1, q2), ?_⟩
  set x' := x - q1 + n * q2 with hx'
  set y' := y - q2 - n * q1 - n * q2 with hy'
  have eA : (n + 1) * x' + n * y' = r1 := by
    rw [hx', hy']; rw [hNdef, hA0def] at dA; linear_combination -dA
  have eB : y' - n * x' = r2 := by
    rw [hx', hy']; rw [hNdef, hB0def] at dB; linear_combination -dB
  have e0 : ((x, y) : Pt) - emul (1, n) (q1, q2) = (x', y') := by
    simp only [emul, Prod.mk_sub_mk, hx', hy']; ext <;> simp <;> ring
  have e1 : ((x, y) : Pt) - emul (1, n) ((q1, q2) + (1, 0)) = (x' - 1, y' - n) := by
    simp only [emul, Prod.mk_sub_mk, Prod.mk_add_mk, hx', hy']; ext <;> simp <;> ring
  have e2 : ((x, y) : Pt) - emul (1, n) ((q1, q2) + (0, 1)) = (x' + n, y' - n - 1) := by
    simp only [emul, Prod.mk_sub_mk, Prod.mk_add_mk, hx', hy']; ext <;> simp <;> ring
  have e3 : ((x, y) : Pt) - emul (1, n) ((q1, q2) + (1, 1)) = (x' - 1 + n, y' - 2 * n - 1) := by
    simp only [emul, Prod.mk_sub_mk, Prod.mk_add_mk, hx', hy']; ext <;> simp <;> ring
  rcases le_or_gt (r1 + r2) N with hup | hdown
  · left
    rw [e0, e1, e2]
    apply sd_coord n x' y' hn (by omega) (by omega) (by linarith)
    · intro h
      apply hz (q1, q2)
      rw [← sub_eq_zero, e0]; exact h
    · intro h
      apply hz ((q1, q2) + (1, 0))
      rw [← sub_eq_zero, e1]
      simp only [Prod.mk.injEq] at h; obtain ⟨ha, hb⟩ := h
      ext <;> simp <;> linarith
    · intro h
      apply hz ((q1, q2) + (0, 1))
      rw [← sub_eq_zero, e2]
      simp only [Prod.mk.injEq] at h; obtain ⟨ha, hb⟩ := h
      ext <;> simp <;> linarith
  · right
    have hc := sd_coord n (1 - n - x') (2 * n + 1 - y') hn (by nlinarith) (by nlinarith)
      (by nlinarith)
    have f0 : ((x, y) : Pt) - emul (1, n) ((q1, q2) + (1, 1)) = -(1 - n - x', 2 * n + 1 - y') := by
      rw [e3]; ext <;> simp <;> ring
    have f1 : ((x, y) : Pt) - emul (1, n) ((q1, q2) + (0, 1)) =
        -(1 - n - x' - 1, 2 * n + 1 - y' - n) := by
      rw [e2]; ext <;> simp <;> ring
    have f2 : ((x, y) : Pt) - emul (1, n) ((q1, q2) + (1, 0)) =
        -(1 - n - x' + n, 2 * n + 1 - y' - n - 1) := by
      rw [e1]; ext <;> simp <;> ring
    rw [f0, f1, f2, hnorm_neg, hnorm_neg, hnorm_neg]
    have hc' := hc ?_ ?_ ?_
    · linarith
    · intro h
      apply hz ((q1, q2) + (1, 1))
      rw [← sub_eq_zero, f0]
      simp only [Prod.mk.injEq] at h; obtain ⟨ha, hb⟩ := h
      ext <;> simp <;> linarith
    · intro h
      apply hz ((q1, q2) + (0, 1))
      rw [← sub_eq_zero, f1]
      simp only [Prod.mk.injEq] at h; obtain ⟨ha, hb⟩ := h
      ext <;> simp <;> linarith
    · intro h
      apply hz ((q1, q2) + (1, 0))
      rw [← sub_eq_zero, f2]
      simp only [Prod.mk.injEq] at h; obtain ⟨ha, hb⟩ := h
      ext <;> simp <;> linarith

end Schwartz
