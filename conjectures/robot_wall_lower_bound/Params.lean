import conjectures.robot_wall_lower_bound.Tower

/-! The choice of the numbers. -/

namespace WallLower

open Finset Filter Topology

noncomputable section

/-- bound for the average length of the good route -/
def cc (T N : ℕ) [NeZero N] (M m m' : ℕ) (l : ℕ) : ℝ :=
  2 * (AA T N M m m' + T / ZZ N m' / 320) ^ l

lemma four_pow_ge (j : ℕ) (hj : 20 ≤ j) : 4 * 10 ^ 9 * j ≤ 4 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

lemma levels_le {j L : ℕ} {Z ρ : ℝ} (hj : (20 : ℝ) ≤ j) (hZ3 : 1 ≤ Z) (hZ : Z ≤ 128000 * j * 2 ^ j)
    (hρ1 : 1 + 1 / (320 * Z) ≤ ρ) (hL : ρ ^ L ≤ 2 ^ (3 * j)) :
    (L : ℝ) ≤ 245760000 * j ^ 2 * 2 ^ j := by
  have hZ0 : 0 < Z := by linarith
  have hε0 : 0 < 1 / (320 * Z) := by positivity
  have hε1 : 1 / (320 * Z) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hρ0 : 0 < ρ := by linarith
  have h5 : L * Real.log ρ ≤ 3 * j * Real.log 2 := by
    have := Real.log_le_log (by positivity) hL
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; exact this
  have h6 : 1 / (320 * Z) / 2 ≤ Real.log ρ := by
    have h7 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 1 / (320 * Z) by linarith)
    have h8 : Real.log (1 + 1 / (320 * Z)) ≤ Real.log ρ := Real.log_le_log (by linarith) hρ1
    refine le_trans ?_ (h7.trans h8)
    generalize 1 / (320 * Z) = ε at hε0 hε1
    have h9 : 1 - (1 + ε)⁻¹ = ε / (1 + ε) := by field_simp; ring
    rw [h9]
    exact div_le_div_of_nonneg_left hε0.le (by linarith) (by linarith)
  have h7 : 3 * j * Real.log 2 ≤ 3 * j := by
    have := Real.log_two_lt_d9
    nlinarith
  have h8 : (L : ℝ) * (1 / (320 * Z) / 2) ≤ 3 * j :=
    (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (h5.trans h7)
  have h9 : (L : ℝ) ≤ 1920 * j * Z := by
    have e : (L : ℝ) * (1 / (320 * Z) / 2) = L / (640 * Z) := by field_simp; ring
    rw [e, div_le_iff₀ (by positivity)] at h8
    linarith
  refine h9.trans ?_
  calc 1920 * (j : ℝ) * Z ≤ 1920 * j * (128000 * j * 2 ^ j) := by gcongr
    _ = _ := by ring

lemma size_le {j L : ℕ} (hj : (20 : ℝ) ≤ j) (hL : (L : ℝ) ≤ 245760000 * j ^ 2 * 2 ^ j) :
    3 * ((2 : ℝ) ^ (3 * j)) ^ L ≤ Real.exp (10 ^ 9 * j ^ 3 * 2 ^ j) := by
  have h5 : 3 * ((2 : ℝ) ^ (3 * j)) ^ L = Real.exp (Real.log 3 + L * (3 * j * Real.log 2)) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    congr 1
    rw [← Real.exp_log (show (0 : ℝ) < (2 ^ (3 * j)) ^ L by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring_nf
  rw [h5]
  refine Real.exp_le_exp.2 ?_
  have h6 := Real.log_two_lt_d9
  have h7 := Real.log_two_gt_d9
  have h10 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have h8 : (L : ℝ) * (3 * j * Real.log 2) ≤ 245760000 * j ^ 2 * 2 ^ j * (3 * j * 1) := by
    gcongr; linarith
  have h9 : (1 : ℝ) ≤ j ^ 3 * 2 ^ j := by
    have h10 : (1 : ℝ) ≤ j ^ 3 := one_le_pow₀ (by linarith)
    have h11 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le h10 h11
  have e : 245760000 * (j : ℝ) ^ 2 * 2 ^ j * (3 * j * 1) = 737280000 * (j ^ 3 * 2 ^ j) := by ring
  have e' : 10 ^ 9 * (j : ℝ) ^ 3 * 2 ^ j = 10 ^ 9 * (j ^ 3 * 2 ^ j) := by ring
  rw [e] at h8; rw [e']
  linarith

lemma aux1 {b w z A x : ℝ} (hw : 0 < w) (h : b ≤ z / 27308 * w) (hz : 0 < z)
    (hx : x = 2 * w * A + z / 160 * w) : 8 * (64 / 3 * b) + A * (2 * w) ≤ x := by
  have h1 : 0 < z * w := mul_pos hz hw
  have h2 : z / 27308 * w = z * w / 27308 := by ring
  have h3 : z / 160 * w = z * w / 160 := by ring
  rw [hx, h3]; rw [h2] at h
  linarith

lemma aux2 {g r w : ℝ} (hw : 0 < w) (h : g * 24 ≤ r) : g * (4 * (2 * w)) ≤ 1 / 3 * (r * w) := by
  have := mul_le_mul_of_nonneg_right h hw.le
  linarith

lemma aux3 {z r ρ : ℝ} (h : z / 27308 < r * ρ) (hr : 0 < r) (hρ : ρ ≤ 2) : z / 54616 ≤ r := by
  have := mul_le_mul_of_nonneg_left hρ hr.le
  linarith

/-- everything about one choice, `j` large -/
theorem choice (j : ℕ) (hj : 20 ≤ j) : ∃ (T N k m m' M L : ℕ) (_ : NeZero T) (_ : NeZero N),
    Fit T N k m m' M ∧ 3 * (T : ℝ) ^ L ≤ Real.exp (10 ^ 9 * j ^ 3 * 2 ^ j) ∧
    (∀ l < L, 8 * DD T N M m m' l + AA T N M m m' * cc T N M m m' l ≤ cc T N M m m' (l + 1)) ∧
    (4 : ℝ) ^ j / (10 ^ 12 * j) * (4 * cc T N M m m' L) ≤ RR T N M m m' L := by
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ (3 * j) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ j := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m', m' = 8000 * (3 * j + 1) * m := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * m' := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * M := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  have hm24 : 24 ≤ m := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hj
    rw [hm]; exact le_trans (by norm_num) this
  have hm'0 : 0 < m' := by rw [hm']; positivity
  have hTm : T = m ^ 3 := by rw [hT, hm, ← pow_mul]; ring_nf
  haveI iT : NeZero T := ⟨by rw [hT]; positivity⟩
  haveI iN : NeZero N := ⟨by omega⟩
  have hjr : (20 : ℝ) ≤ j := by exact_mod_cast hj
  have hmr : (24 : ℝ) ≤ m := by exact_mod_cast hm24
  have hm'r : (m' : ℝ) = 8000 * (3 * j + 1) * m := by rw [hm']; push_cast; ring
  have hmj : (m : ℝ) = 2 ^ j := by rw [hm]; push_cast; ring
  have hTr : (T : ℝ) = m ^ 3 := by rw [hTm]; push_cast; ring
  have h2j : (0 : ℝ) < 2 ^ j := by positivity
  set Z := ZZ N (m' : ℝ) with hZ
  have hZ1 : (m' : ℝ) / 3 ≤ Z := le_ZZ hm'0 (by omega)
  have hm'1 : (1 : ℝ) ≤ m' := by exact_mod_cast hm'0
  have hZ2 : Z ≤ 4 * m' := by
    have := ZZ_le (N := N) (m := (m' : ℝ)) (by linarith)
    linarith
  have hm'24 : (3 : ℝ) ≤ m' := by rw [hm'r]; nlinarith
  have hZ3 : 1 ≤ Z := by linarith
  have hZ0 : 0 < Z := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = (T : ℝ) / Z := ⟨_, rfl⟩
  have h4j : (4 : ℝ) ^ j = m ^ 2 := by rw [hmj, ← pow_mul, mul_comm, pow_mul]; norm_num
  have h4 : 4 * 10 ^ 9 * (j : ℝ) ≤ 4 ^ j := by exact_mod_cast four_pow_ge j hj
  -- the gain
  have hz1 : (4 : ℝ) ^ j / (128000 * j) ≤ z := by
    rw [hz, div_le_div_iff₀ (by positivity) hZ0, h4j, hTr]
    have h5 : Z ≤ 128000 * j * m := by
      refine hZ2.trans ?_
      rw [hm'r]; nlinarith
    calc (m : ℝ) ^ 2 * Z ≤ m ^ 2 * (128000 * j * m) := by gcongr
      _ = _ := by ring
  have hz2 : 27308 ≤ z := by
    refine le_trans ?_ hz1
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hz0 : 0 < z := by linarith
  have F : Fit T N (3 * j) m m' M := by
    refine ⟨hT, by omega, hN, hm24, by rw [hm'], by omega, ?_, by rw [← hZ, ← hz]; linarith⟩
    rw [← hZ, hTr]
    push_cast
    have h5 : 48 * (j : ℝ) * m ≤ Z := by
      refine le_trans ?_ hZ1
      rw [hm'r]; nlinarith
    calc 16 * ((m : ℝ) ^ 3 * (3 * j)) = (48 * j * m) * m ^ 2 := by ring
      _ ≤ Z * m ^ 2 := by gcongr
  -- growth
  obtain ⟨A, hA⟩ : ∃ A, A = AA T N M m m' := ⟨_, rfl⟩
  have hA1 : (T : ℝ) / 4 ≤ A := by rw [hA]; exact AA_ge
  have hA2 : A ≤ 3 * T / 4 := by rw [hA]; exact AA_le
  have hT1 : (1 : ℝ) ≤ T := by rw [hTr]; exact one_le_pow₀ (by linarith)
  have hzT : z ≤ T := by rw [hz, div_le_iff₀ hZ0]; nlinarith
  obtain ⟨B, hB⟩ : ∃ B, B = A + z / 160 := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = A + z / 320 := ⟨_, rfl⟩
  have hB'0 : 0 < B' := by rw [hB']; linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = B / B' := ⟨_, rfl⟩
  have hBρ : B = ρ * B' := by rw [hρ]; field_simp
  have hρ1 : 1 + 1 / (320 * Z) ≤ ρ := by
    rw [hρ, le_div_iff₀ hB'0, add_mul, one_mul]
    have h5 : B' ≤ T := by rw [hB']; linarith
    have h6 : 1 / (320 * Z) * B' ≤ 1 / (320 * Z) * T := by gcongr
    have h7 : 1 / (320 * Z) * (T : ℝ) = z / 320 := by rw [hz]; field_simp
    have h8 : B = B' + z / 320 := by rw [hB, hB']; ring
    linarith
  have hε0 : 0 < 1 / (320 * Z) := by positivity
  have hε1 : 1 / (320 * Z) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hρ0 : 1 < ρ := by linarith
  have hρ2 : ρ ≤ 2 := by
    rw [hρ, div_le_iff₀ hB'0, hB, hB']; linarith
  obtain ⟨L, hL1, hL2⟩ := exists_nat_pow_near (show 1 ≤ z / 27308 by
    rw [le_div_iff₀ (by norm_num)]; linarith) hρ0
  -- number of levels
  have hL3 : (L : ℝ) ≤ 245760000 * j ^ 2 * 2 ^ j := by
    refine levels_le hjr hZ3 ?_ hρ1 ?_
    · refine hZ2.trans ?_
      rw [hm'r, hmj]; nlinarith
    · have h5 : (2 : ℝ) ^ (3 * j) = T := by rw [hT]; push_cast; ring
      rw [h5]
      refine hL1.trans ?_
      rw [div_le_iff₀ (by norm_num)]; linarith
  refine ⟨T, N, 3 * j, m, m', M, L, iT, iN, F, ?_, ?_, ?_⟩
  · have h5 : (T : ℝ) = 2 ^ (3 * j) := by rw [hT]; push_cast; ring
    rw [h5]; exact size_le hjr hL3
  · intro l hl
    have h5 : B ^ l ≤ z / 27308 * B' ^ l := by
      rw [hBρ, mul_pow]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hL1) (by positivity)
      exact pow_le_pow_right₀ hρ0.le hl.le
    have e1 : cc T N M m m' l = 2 * B' ^ l := by unfold cc; rw [← hA, ← hZ, ← hz, hB']
    have e2 : cc T N M m m' (l + 1) = 2 * B' ^ l * B' := by
      unfold cc; rw [← hA, ← hZ, ← hz, hB', pow_succ]; ring
    have e3 : DD T N M m m' l = 64 / 3 * B ^ l := by
      unfold DD RR BB; rw [← hA, ← hZ, ← hz, hB]; ring
    rw [e1, e2, e3, ← hA]
    exact aux1 (by positivity) h5 hz0 (by rw [hB']; ring)
  · have e1 : cc T N M m m' L = 2 * B' ^ L := by unfold cc; rw [← hA, ← hZ, ← hz, hB']
    have e2 : RR T N M m m' L = 1 / 3 * (ρ ^ L * B' ^ L) := by
      unfold RR BB; rw [← hA, ← hZ, ← hz, ← hB, hBρ, mul_pow]
    rw [e1, e2]
    have h5 : z / 54616 ≤ ρ ^ L := by
      rw [pow_succ] at hL2
      exact aux3 hL2 (by positivity) hρ2
    have h6 : (4 : ℝ) ^ j / (10 ^ 12 * j) * 24 ≤ ρ ^ L := by
      refine le_trans ?_ h5
      have e : (4 : ℝ) ^ j / (10 ^ 12 * j) = 4 ^ j / (128000 * j) * (128000 / 10 ^ 12) := by
        field_simp
      rw [e, le_div_iff₀ (by norm_num)]
      linarith
    exact aux2 (by positivity) h6

end

end WallLower
