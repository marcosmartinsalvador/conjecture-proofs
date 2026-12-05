import conjectures.schwartz_eisenstein_isoperimetric.Statement

/-!
# Arithmetic of the Eisenstein lattice

`rotPow k z` is multiplication by `ω^k`. Facts about `emul`, `normSq`, `hnorm` and
adjacency used everywhere else.
-/

namespace Schwartz

/-- Multiplication by `ω ^ k`, `k = 0, 1, 2`: `ω (x + y α) = (-x - y) + x α`. -/
def rotPow (k : Fin 3) (z : Pt) : Pt :=
  if k = 0 then z else if k = 1 then (-z.1 - z.2, z.1) else (z.2, -z.1 - z.2)

theorem rotPow_zero (z : Pt) : rotPow 0 z = z := by
  simp [rotPow]

theorem rotPow_add (k l : Fin 3) (z : Pt) : rotPow (k + l) z = rotPow k (rotPow l z) := by
  obtain ⟨a, b⟩ := z
  ext <;> fin_cases k <;> fin_cases l <;> simp [rotPow] <;> ring

theorem rotPow_add_pt (k : Fin 3) (z w : Pt) : rotPow k (z + w) = rotPow k z + rotPow k w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  ext <;> fin_cases k <;> simp [rotPow] <;> ring

theorem rotPow_sub_pt (k : Fin 3) (z w : Pt) : rotPow k (z - w) = rotPow k z - rotPow k w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  ext <;> fin_cases k <;> simp [rotPow] <;> ring

theorem rotPow_neg (k : Fin 3) (z : Pt) : rotPow k (-z) = -rotPow k z := by
  obtain ⟨a, b⟩ := z
  ext <;> fin_cases k <;> simp [rotPow] <;> ring

theorem rotPow_emul (k : Fin 3) (z w : Pt) : rotPow k (emul z w) = emul z (rotPow k w) := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  ext <;> fin_cases k <;> simp [rotPow, emul] <;> ring

theorem emul_omg (z : Pt) : emul omg z = rotPow 1 z := by
  obtain ⟨a, b⟩ := z
  simp [rotPow, emul, omg]

theorem rot_eq (p z : Pt) : rot p z = rotPow 1 (z - p) + p := by
  simp only [rot, emul_omg]

theorem emul_comm (z w : Pt) : emul z w = emul w z := by
  ext <;> simp only [emul] <;> ring

theorem emul_assoc (z w u : Pt) : emul (emul z w) u = emul z (emul w u) := by
  ext <;> simp only [emul] <;> ring

theorem emul_add (z w u : Pt) : emul z (w + u) = emul z w + emul z u := by
  ext <;> simp only [emul, Prod.fst_add, Prod.snd_add] <;> ring

theorem emul_sub (z w u : Pt) : emul z (w - u) = emul z w - emul z u := by
  ext <;> simp only [emul, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem emul_neg (z w : Pt) : emul z (-w) = -emul z w := by
  ext <;> simp only [emul, Prod.fst_neg, Prod.snd_neg] <;> ring

theorem emul_one (z : Pt) : emul z (1, 0) = z := by
  ext <;> simp [emul]

theorem emul_zero (z : Pt) : emul z 0 = 0 := by
  ext <;> simp [emul]

theorem normSq_emul (z w : Pt) : normSq (emul z w) = normSq z * normSq w := by
  simp only [normSq, emul]; ring

private theorem lattice_four_normSq (z : Pt) :
    4 * normSq z = (2 * z.1 + z.2) ^ 2 + 3 * z.2 ^ 2 := by
  simp only [normSq]; ring

theorem normSq_nonneg (z : Pt) : 0 ≤ normSq z := by
  have h := lattice_four_normSq z
  nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg z.2]

theorem normSq_eq_zero (z : Pt) : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h4 := lattice_four_normSq z
    rw [h] at h4
    have hy : z.2 = 0 := by nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg z.2]
    have hx : z.1 = 0 := by
      rw [hy] at h4
      nlinarith [sq_nonneg z.1]
    exact Prod.ext hx hy
  · rintro rfl
    simp [normSq]

theorem normSq_rotPow (k : Fin 3) (z : Pt) : normSq (rotPow k z) = normSq z := by
  obtain ⟨a, b⟩ := z
  fin_cases k <;> simp [rotPow, normSq] <;> ring

theorem normSq_neg (z : Pt) : normSq (-z) = normSq z := by
  simp only [normSq, Prod.fst_neg, Prod.snd_neg]; ring

theorem hnorm_neg (z : Pt) : hnorm (-z) = hnorm z := by
  obtain ⟨a, b⟩ := z
  simp only [hnorm, Prod.fst_neg, Prod.snd_neg]
  omega

theorem hnorm_rotPow (k : Fin 3) (z : Pt) : hnorm (rotPow k z) = hnorm z := by
  obtain ⟨a, b⟩ := z
  fin_cases k <;> simp only [rotPow, hnorm] <;> simp <;> omega

theorem hnorm_zero : hnorm 0 = 0 := by
  simp [hnorm]

theorem hnorm_add_le (z w : Pt) : hnorm (z + w) ≤ hnorm z + hnorm w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only [hnorm, Prod.fst_add, Prod.snd_add]
  have e : a + c + (b + d) = (a + b) + (c + d) := by ring
  rw [e]
  refine max_le (max_le ?_ ?_) ?_
  · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_left _ _)))
  · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _)))
  · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

theorem hnorm_sub_comm (z w : Pt) : hnorm (z - w) = hnorm (w - z) := by
  rw [← neg_sub, hnorm_neg]

/-- `h² ≥ N`. -/
theorem normSq_le_hnorm_sq (z : Pt) : normSq z ≤ (hnorm z : ℤ) ^ 2 := by
  obtain ⟨x, y⟩ := z
  simp only [normSq, hnorm]
  have h1 : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  have h2 : (y.natAbs : ℤ) = |y| := Int.natCast_natAbs y
  have h3 : ((x + y).natAbs : ℤ) = |x + y| := Int.natCast_natAbs (x + y)
  push_cast [Nat.cast_max, h1, h2, h3]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    rcases le_total 0 (x + y) with hxy | hxy <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] <;>
    (rcases le_total x y with h | h <;> simp [max_def] <;> split_ifs <;> nlinarith)

/-- `3 h² ≤ 4 N`. -/
theorem three_hnorm_sq_le (z : Pt) : 3 * (hnorm z : ℤ) ^ 2 ≤ 4 * normSq z := by
  obtain ⟨x, y⟩ := z
  simp only [normSq, hnorm]
  have h1 : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  have h2 : (y.natAbs : ℤ) = |y| := Int.natCast_natAbs y
  have h3 : ((x + y).natAbs : ℤ) = |x + y| := Int.natCast_natAbs (x + y)
  push_cast [Nat.cast_max, h1, h2, h3]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    rcases le_total 0 (x + y) with hxy | hxy <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] <;>
    simp only [max_def] <;> split_ifs <;>
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + 2*y), sq_nonneg (2*x + y)]

private theorem lattice_mem_unitSteps (x y : ℤ) :
    (x, y) ∈ unitSteps ↔ x ^ 2 + x * y + y ^ 2 = 1 := by
  constructor
  · intro h
    simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num
  · intro h
    have hy : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x + y)]
    have hy1 : -1 ≤ y := by nlinarith
    have hy2 : y ≤ 1 := by nlinarith
    have hx : (2 * x + y) ^ 2 ≤ 4 := by nlinarith [sq_nonneg y]
    have hx1 : -1 ≤ x := by nlinarith
    have hx2 : x ≤ 1 := by nlinarith
    interval_cases x <;> interval_cases y <;> simp_all [unitSteps]

/-- Adjacent points are the points at `normSq`-distance `1`. -/
theorem adj_iff_normSq (z w : Pt) : Adj z w ↔ normSq (w - z) = 1 := by
  unfold Adj
  obtain ⟨x, y⟩ := w - z
  exact lattice_mem_unitSteps x y

theorem adj_symm {z w : Pt} (h : Adj z w) : Adj w z := by
  rw [adj_iff_normSq] at h ⊢
  rw [← neg_sub, normSq_neg]
  exact h

theorem hnorm_of_adj {z w : Pt} (h : Adj z w) : hnorm (w - z) = 1 := by
  rw [adj_iff_normSq] at h
  have h1 := normSq_le_hnorm_sq (w - z)
  have h2 := three_hnorm_sq_le (w - z)
  rw [h] at h1 h2
  have h0 : (0 : ℤ) ≤ hnorm (w - z) := by positivity
  have hle : (hnorm (w - z) : ℤ) ≤ 1 := by nlinarith
  have hge : (1 : ℤ) ≤ hnorm (w - z) := by nlinarith
  omega

/-- The ideal `(1 - ω) L` (`(2, -1) = 1 - ω`) is the set of `x + y α` with `x ≡ y (mod 3)`. -/
theorem mem_one_sub_omg (u : Pt) : (∃ v : Pt, u = emul (2, -1) v) ↔ (u.1 - u.2) % 3 = 0 := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    simp only [emul]
    omega
  · intro h
    refine ⟨((u.1 - u.2) / 3, u.2 + (u.1 - u.2) / 3), ?_⟩
    ext <;> simp only [emul] <;> omega

/-- Lemma 5, arithmetic core (the scout's `hnorm_le_of_cong`): if `u ≡ 1 (mod 1 - ω)` then
`h(β u) ≥ h(β)`. -/
theorem hnorm_le_of_cong (β u : Pt) (hu : (u.1 - u.2) % 3 = 1) :
    hnorm β ≤ hnorm (emul β u) := by
  have hN : normSq u % 3 = 1 := by
    obtain ⟨x, y⟩ := u
    simp only [normSq] at *
    have : x ^ 2 + x * y + y ^ 2 = (x - y) ^ 2 + 3 * (x * y) := by ring
    rw [this]; simp [Int.add_mul_emod_self_left, pow_two, Int.mul_emod, hu]
  have hpos : 0 ≤ normSq u := normSq_nonneg u
  rcases (show normSq u = 1 ∨ 4 ≤ normSq u by omega) with h1 | h4
  · -- u is a unit congruent to 1: u ∈ {1, ω, ω²}
    have hb := three_hnorm_sq_le u
    rw [h1] at hb
    have hh : hnorm u ≤ 1 := by
      by_contra hc
      push Not at hc
      have : (2:ℤ) ≤ hnorm u := by exact_mod_cast hc
      nlinarith
    obtain ⟨x, y⟩ := u
    simp only [hnorm] at hh
    have hx : x.natAbs ≤ 1 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hh)
    have hy : y.natAbs ≤ 1 := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hh)
    have hx' : -1 ≤ x ∧ x ≤ 1 := by omega
    have hy' : -1 ≤ y ∧ y ≤ 1 := by omega
    obtain ⟨a, b⟩ := β
    simp only at hu h1
    rcases hx' with ⟨hx1, hx2⟩; rcases hy' with ⟨hy1, hy2⟩
    interval_cases x <;> interval_cases y <;> simp_all [normSq, hnorm, emul] <;> omega
  · -- non-unit: h(βu)² ≥ N(β) N(u) ≥ 4 N(β) ≥ 3 h(β)² ≥ h(β)²
    have e1 := normSq_le_hnorm_sq (emul β u)
    have e2 := three_hnorm_sq_le β
    rw [normSq_emul] at e1
    have hβ : 0 ≤ normSq β := normSq_nonneg β
    have : ((hnorm β : ℤ)) ^ 2 ≤ (hnorm (emul β u) : ℤ) ^ 2 := by nlinarith
    by_contra hc
    push Not at hc
    have hc' : (hnorm (emul β u) : ℤ) + 1 ≤ hnorm β := by exact_mod_cast hc
    have h0 : (0:ℤ) ≤ hnorm (emul β u) := by positivity
    nlinarith

end Schwartz
