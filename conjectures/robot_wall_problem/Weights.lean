import conjectures.robot_wall_problem.Prog

/-! The weights of the cells, their update after a bad round, and the potential. -/

namespace RobotWall

open Finset

variable {m : ℕ}

lemma cast_pos_of_fin (i : Fin m) : (0 : ℝ) < m := by exact_mod_cast i.pos

lemma one_le_cast_of_fin (i : Fin m) : (1 : ℝ) ≤ m := by exact_mod_cast i.pos

lemma W.pos (p : W m) (j : Fin m) : 0 < p.val j := by
  refine lt_of_lt_of_le ?_ (p.low j)
  have := cast_pos_of_fin j
  unfold del; positivity

lemma W.le_one (p : W m) (j : Fin m) : p.val j ≤ 1 := by
  rw [← p.sum]
  exact single_le_sum (f := p.val) (fun i _ => p.nonneg i) (mem_univ j)

lemma exp_neg_le {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx
  have h1 : 0 < Real.exp x := Real.exp_pos x
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ h1]
  have h2 : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  calc (1 : ℝ) ≤ (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2) := by nlinarith [sq_nonneg (x ^ 2)]
    _ ≤ (1 - x + x ^ 2 / 2) * Real.exp x := by gcongr

/-- The exponent of the update: only the cell `i` of the bad round is punished. -/
noncomputable def pen (p : W m) (i j : Fin m) : ℝ := if j = i then 1 / (4 * m * p.val i) else 0

lemma pen_nonneg (p : W m) (i j : Fin m) : 0 ≤ pen p i j := by
  have := p.pos i
  unfold pen; split_ifs <;> positivity

noncomputable def raw (p : W m) (i j : Fin m) : ℝ :=
  p.val j * Real.exp (-pen p i j) + 1 / (64 * (m : ℝ) ^ 2)

lemma raw_pos (p : W m) (i j : Fin m) : 0 < raw p i j := by
  have := p.pos j
  unfold raw; positivity

lemma raw_sum (p : W m) (i : Fin m) :
    ∑ j, raw p i j ≤ 1 - 1 / (4 * m) + 1 / (32 * m ^ 2 * p.val i) + 1 / (64 * m) := by
  have hm := cast_pos_of_fin i
  have hp := p.pos i
  have h1 : ∑ j, raw p i j = ∑ j, p.val j * Real.exp (-pen p i j) + 1 / (64 * m) := by
    simp only [raw, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; field_simp
  have h2 : ∑ j, p.val j * Real.exp (-pen p i j) =
      ∑ j, p.val j + p.val i * (Real.exp (-(1 / (4 * m * p.val i))) - 1) := by
    have : ∀ j, p.val j * Real.exp (-pen p i j) = p.val j +
        if j = i then p.val i * (Real.exp (-(1 / (4 * m * p.val i))) - 1) else 0 := by
      intro j
      unfold pen
      split_ifs with h
      · subst h; ring
      · simp
    simp_rw [this, sum_add_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ i)]
  rw [h1, h2, p.sum]
  have h3 := exp_neg_le (x := 1 / (4 * m * p.val i)) (by positivity)
  have h4 : p.val i * (Real.exp (-(1 / (4 * m * p.val i))) - 1) ≤
      p.val i * (-(1 / (4 * m * p.val i)) + (1 / (4 * m * p.val i)) ^ 2 / 2) := by
    gcongr; linarith
  have h5 : p.val i * (-(1 / (4 * m * p.val i)) + (1 / (4 * m * p.val i)) ^ 2 / 2) =
      - (1 / (4 * m)) + 1 / (32 * m ^ 2 * p.val i) := by
    field_simp; ring
  linarith

lemma raw_sum_le_two (p : W m) (i : Fin m) : ∑ j, raw p i j ≤ 2 := by
  have hm := one_le_cast_of_fin i
  calc ∑ j, raw p i j ≤ ∑ j, (p.val j + 1 / (64 * (m : ℝ) ^ 2)) := by
        refine sum_le_sum fun j _ => ?_
        unfold raw
        have : Real.exp (-pen p i j) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [pen_nonneg p i j])
        nlinarith [p.nonneg j]
    _ = 1 + 1 / (64 * m) := by
        simp only [sum_add_distrib, p.sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1; field_simp
    _ ≤ 2 := by
        have : 1 / (64 * (m : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith

/-- The new weights after a bad round with cell `i`. -/
noncomputable def upd (p : W m) (i : Fin m) : W m where
  val j := raw p i j / ∑ j, raw p i j
  low j := by
    have hm := cast_pos_of_fin i
    have hs : 0 < ∑ j, raw p i j := sum_pos (fun j _ => raw_pos p i j) ⟨i, mem_univ i⟩
    rw [le_div_iff₀ hs]
    calc del m * ∑ j, raw p i j ≤ del m * 2 := by
          gcongr
          · exact del_nonneg m
          · exact raw_sum_le_two p i
      _ = 1 / (64 * (m : ℝ) ^ 2) := by unfold del; field_simp; norm_num
      _ ≤ raw p i j := by
          unfold raw
          have := mul_nonneg (p.nonneg j) (Real.exp_pos (-pen p i j)).le
          linarith
  sum := by
    have hs : 0 < ∑ j, raw p i j := sum_pos (fun j _ => raw_pos p i j) ⟨i, mem_univ i⟩
    rw [← sum_div, div_self hs.ne']

/-- Equal weights. -/
noncomputable def unif (m : ℕ) (hm : 0 < m) : W m where
  val _ := 1 / m
  low _ := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    unfold del
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  sum := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    simp [this]

/-- The scaled logarithm of the weight of a cell. -/
noncomputable def ell (p : W m) (j : Fin m) : ℝ := -(4 * m * Real.log (p.val j))

/-- Its largest possible value. -/
noncomputable def Lam (m : ℕ) : ℝ := 4 * m * Real.log (128 * (m : ℝ) ^ 2)

lemma ell_nonneg (p : W m) (j : Fin m) : 0 ≤ ell p j := by
  have := Real.log_nonpos (p.nonneg j) (p.le_one j)
  have hm := cast_pos_of_fin j
  unfold ell
  nlinarith

lemma ell_le (p : W m) (j : Fin m) : ell p j ≤ Lam m := by
  have hm := cast_pos_of_fin j
  have h1 : Real.log (del m) ≤ Real.log (p.val j) :=
    Real.log_le_log (by unfold del; positivity) (p.low j)
  have h2 : Real.log (del m) = - Real.log (128 * (m : ℝ) ^ 2) := by
    unfold del; rw [one_div, Real.log_inv]
  unfold ell Lam
  rw [h2] at h1
  nlinarith

lemma Lam_nonneg (m : ℕ) : 0 ≤ Lam m := by
  unfold Lam
  rcases Nat.eq_zero_or_pos m with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    have : 0 ≤ Real.log (128 * (m : ℝ) ^ 2) := Real.log_nonneg (by nlinarith)
    positivity

lemma ell_upd (p : W m) (i j : Fin m) :
    ell (upd p i) j - ell p j + 1 ≤ (if j = i then 1 / p.val i else 0) + 1 / (8 * m * p.val i) + 1 / 16 := by
  have hm := cast_pos_of_fin i
  have hp := p.pos i
  have hpj := p.pos j
  set s := ∑ j, raw p i j with hsdef
  have hs : 0 < s := sum_pos (fun j _ => raw_pos p i j) ⟨i, mem_univ i⟩
  have h1 : Real.log (raw p i j / s) = Real.log (raw p i j) - Real.log s :=
    Real.log_div (raw_pos p i j).ne' hs.ne'
  have h2 : Real.log (p.val j) - pen p i j ≤ Real.log (raw p i j) := by
    have : Real.log (p.val j * Real.exp (-pen p i j)) = Real.log (p.val j) - pen p i j := by
      rw [Real.log_mul hpj.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    rw [← this]
    apply Real.log_le_log (by positivity)
    unfold raw
    have : 0 < 1 / (64 * (m : ℝ) ^ 2) := by positivity
    linarith
  have h3 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs
  have h4 := raw_sum p i
  have h5 : ell (upd p i) j - ell p j ≤
      4 * m * (pen p i j + (- (1 / (4 * m)) + 1 / (32 * m ^ 2 * p.val i) + 1 / (64 * m))) := by
    have : ell (upd p i) j - ell p j =
        4 * m * (Real.log (p.val j) - Real.log (raw p i j / s)) := by
      unfold ell upd; ring
    rw [this, h1]
    gcongr
    linarith
  have h6 : 4 * (m : ℝ) * pen p i j = if j = i then 1 / p.val i else 0 := by
    unfold pen; split_ifs
    · field_simp
    · simp
  have h7 : 4 * (m : ℝ) * (- (1 / (4 * m)) + 1 / (32 * m ^ 2 * p.val i) + 1 / (64 * m)) =
      -1 + 1 / (8 * m * p.val i) + 1 / 16 := by
    field_simp; ring
  rw [mul_add, h6, h7] at h5
  linarith

lemma drift_ell (p : W m) (X : Fin m → ℝ) (h0 : ∀ i, 0 ≤ X i) (h1 : ∀ i, X i ≤ 1) (j : Fin m) :
    ∑ i, p.val i * X i * (ell (upd p i) j - ell p j + 1) ≤ X j + 3 / 16 := by
  have hm := cast_pos_of_fin j
  have h2 : ∀ i, p.val i * X i * (ell (upd p i) j - ell p j + 1) ≤
      (if j = i then X i else 0) + 1 / (8 * m) + p.val i * (1 / 16) := by
    intro i
    have hp := p.pos i
    have hx := h0 i
    have hx1 := h1 i
    calc p.val i * X i * (ell (upd p i) j - ell p j + 1)
        ≤ p.val i * X i * ((if j = i then 1 / p.val i else 0) + 1 / (8 * m * p.val i) + 1 / 16) := by
          exact mul_le_mul_of_nonneg_left (ell_upd p i j) (by positivity)
      _ = (if j = i then X i else 0) + X i * (1 / (8 * m)) + p.val i * (1 / 16) * X i := by
          split_ifs
          · field_simp
          · field_simp; ring
      _ ≤ _ := by
          have a1 : X i * (1 / (8 * m)) ≤ 1 * (1 / (8 * m)) := by gcongr
          have a2 : p.val i * (1 / 16) * X i ≤ p.val i * (1 / 16) * 1 := by gcongr
          linarith
  refine (sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, p.sum, sum_ite_eq univ j, ite_eq_left (mem_univ j)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

/-- Cut off at `0` and `1`. -/
noncomputable def cut (t : ℝ) : ℝ := max 0 (min 1 t)

lemma cut_mono : Monotone cut := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma cut_lip (s t : ℝ) : |cut s - cut t| ≤ |s - t| := by
  unfold cut
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  simp only [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

/-- Tent functions around the integers. -/
noncomputable def tent (t : ℝ) (i : ℕ) : ℝ := cut (t - i + 1) - cut (t - i)

lemma tent_nonneg (t : ℝ) (i : ℕ) : 0 ≤ tent t i := sub_nonneg.2 (cut_mono (by linarith))

lemma tent_supp {t : ℝ} {i : ℕ} (h : tent t i ≠ 0) : |t - i| < 1 := by
  rw [abs_lt]
  by_contra hc
  apply h
  unfold tent cut
  by_cases h1 : t - i ≤ -1
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), sub_self]
  · have : 1 ≤ t - i := by
      by_contra h2; exact hc ⟨by linarith, by linarith⟩
    rw [min_eq_left (by linarith), min_eq_left (by linarith), sub_self]

lemma tent_lip (s t : ℝ) (i : ℕ) : |tent s i - tent t i| ≤ 2 * |s - t| := by
  have h1 := cut_lip (s - i + 1) (t - i + 1)
  have h2 := cut_lip (s - i) (t - i)
  have e1 : s - i + 1 - (t - i + 1) = s - t := by ring
  have e2 : s - i - (t - i) = s - t := by ring
  rw [e1] at h1
  rw [e2] at h2
  unfold tent
  have : cut (s - i + 1) - cut (s - i) - (cut (t - i + 1) - cut (t - i)) =
      (cut (s - i + 1) - cut (t - i + 1)) - (cut (s - i) - cut (t - i)) := by ring
  rw [this]
  exact (abs_sub _ _).trans (by linarith)

lemma tent_sum {t : ℝ} (h0 : 0 ≤ t) (h1 : t + 1 ≤ m) : ∑ i : Fin m, tent t i = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => tent t i) m]
  have : ∀ i : ℕ, tent t i = cut (t - i + 1) - cut (t - (i + 1 : ℕ) + 1) := by
    intro i; unfold tent; push_cast; congr 2; ring
  simp_rw [this]
  rw [sum_range_sub' (fun i : ℕ => cut (t - i + 1))]
  unfold cut
  rw [min_eq_left (by simp; linarith), min_eq_right (by linarith), max_eq_right (by norm_num),
    max_eq_left (by linarith)]
  simp

/-- The potential at height `t` (in units of the grid). -/
noncomputable def psi (t : ℝ) (p : W m) : ℝ := ∑ i : Fin m, tent t i * ell p i

lemma psi_nonneg (t : ℝ) (p : W m) : 0 ≤ psi t p :=
  sum_nonneg fun i _ => mul_nonneg (tent_nonneg _ _) (ell_nonneg _ _)

lemma psi_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t + 1 ≤ m) (p : W m) : psi t p ≤ Lam m := by
  calc psi t p ≤ ∑ i : Fin m, tent t i * Lam m :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ell_le p i) (tent_nonneg _ _)
    _ = Lam m := by rw [← sum_mul, tent_sum h0 h1, one_mul]

lemma psi_lip (s t : ℝ) (p : W m) : psi s p ≤ psi t p + 2 * m * Lam m * |s - t| := by
  have : psi s p - psi t p ≤ ∑ _ : Fin m, 2 * |s - t| * Lam m := by
    unfold psi
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sub_mul]
    calc (tent s i - tent t i) * ell p i ≤ |tent s i - tent t i| * ell p i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (ell_nonneg _ _)
      _ ≤ 2 * |s - t| * Lam m :=
          mul_le_mul (tent_lip _ _ _) (ell_le _ _) (ell_nonneg _ _) (by positivity)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith

/-- The expected change of the potential in a round, when every cell near `t` is bad with chance at
most `a`. -/
lemma drift_psi (p : W m) (X : Fin m → ℝ) (h0 : ∀ i, 0 ≤ X i) (h1 : ∀ i, X i ≤ 1) {t a : ℝ}
    (ht : 0 ≤ t) (ht' : t + 1 ≤ m) (ha : ∀ i : Fin m, tent t i ≠ 0 → X i ≤ a) :
    ∑ i, p.val i * X i * (psi t (upd p i) - psi t p + 1) ≤ a + 3 / 16 := by
  have hs := tent_sum ht ht'
  have e : ∀ i, psi t (upd p i) - psi t p + 1 =
      ∑ j : Fin m, tent t j * (ell (upd p i) j - ell p j + 1) := by
    intro i
    simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_one, hs, psi]
  calc ∑ i, p.val i * X i * (psi t (upd p i) - psi t p + 1)
      = ∑ j : Fin m, tent t j * ∑ i, p.val i * X i * (ell (upd p i) j - ell p j + 1) := by
        simp_rw [e, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j : Fin m, tent t j * (a + 3 / 16) := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : tent t j = 0
        · simp [hj]
        · refine mul_le_mul_of_nonneg_left ((drift_ell p X h0 h1 j).trans ?_) (tent_nonneg _ _)
          linarith [ha j hj]
    _ = a + 3 / 16 := by rw [← sum_mul, hs, one_mul]

end RobotWall
