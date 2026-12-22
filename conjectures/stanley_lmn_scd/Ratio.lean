import conjectures.stanley_lmn_scd.CubeAlBe

/-!
# Growth rates of the level counts: fewer rows grow faster
-/

namespace StanleyLmn

open Finset

/-- relative growth from level `k` to level `k + 1` -/
noncomputable def gg (v f : ℕ) (k : ℤ) : ℝ := Q v f (k + 1) / Q v f k - 1

theorem Q_le2 (v f : ℕ) (s : ℤ) (hv : 1 ≤ v) : Q v (f + 1) s ≤ 2 ^ f * (v : ℝ) ^ f := by
  refine (Q_le v f s).trans ?_
  have : (1 : ℝ) ≤ v := by exact_mod_cast hv
  rw [← mul_pow]; gcongr; linarith

theorem cross_aux (f : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k : ℤ,
    ε * v ≤ k → (k : ℝ) ≤ (f + 2 - ε) * v →
    c * (v : ℝ) ^ (2 * f + 2) ≤ Q v (f + 2) (k + 1) * Q v (f + 3) (k + v)
      - Q v (f + 2) k * Q v (f + 3) (k + v + 1) := by
  obtain ⟨c, hc, v0, H⟩ := strictLC2 f (ε / 4) (by positivity)
  refine ⟨ε / 8 * (c * (ε / 4)), by positivity, max v0 ⌈8 / ε⌉₊, fun v hv k h1 h2 => ?_⟩
  have hv0 : v0 ≤ v := le_trans (le_max_left _ _) hv
  have hv2 : 8 / ε ≤ v := Nat.ceil_le.1 (le_trans (le_max_right _ _) hv)
  have hv3 : 8 ≤ ε * v := by rw [div_le_iff₀ hε] at hv2; linarith
  have hvn : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hfv : (0 : ℝ) ≤ f * v := by positivity
  set T : ℕ → ℝ := fun j => Q v (f + 2) (k + 1) * Q v (f + 2) (k + v - j)
    - Q v (f + 2) k * Q v (f + 2) (k + v + 1 - j) with hT
  have e : Q v (f + 2) (k + 1) * Q v (f + 3) (k + v) - Q v (f + 2) k * Q v (f + 3) (k + v + 1)
      = ∑ j ∈ range (v + 1), T j := by
    rw [hT, sum_sub_distrib, ← mul_sum, ← mul_sum]; rfl
  rw [e]
  have h0 : ∀ j ∈ range (v + 1), 0 ≤ T j := by
    intro j hj
    rw [mem_range] at hj
    simp only [hT]
    rcases Nat.lt_or_ge j v with h | h
    · have := Q_lc v (f + 2) (a := k + 1) (s := k + v - j) (by omega)
      have e1 : k + 1 - 1 = k := by ring
      have e2 : k + v - j + 1 = k + v + 1 - (j : ℤ) := by ring
      rw [e1, e2] at this
      linarith
    · have : j = v := by omega
      subst this
      have e1 : k + (j : ℤ) - j = k := by ring
      have e2 : k + (j : ℤ) + 1 - j = k + 1 := by ring
      rw [e1, e2]; linarith
  have hK : 0 ≤ c * (ε / 4 * v) * (v : ℝ) ^ (2 * f) := by positivity
  have h3 := sum_lower (v := v) (I := range (v + 1)) (T := T) (x := v - ε / 2 * v)
    (y := v - ε / 4 * v) (K := c * (ε / 4 * v) * (v : ℝ) ^ (2 * f)) (by nlinarith) (by linarith) hK h0
    (fun j hj1 hj2 => by
      have a1 : (j : ℝ) ≤ v := by linarith
      have a2 : j ≤ v := by exact_mod_cast a1
      refine ⟨by rw [mem_range]; omega, ?_⟩
      have a3 : (j : ℝ) + 1 ≤ v := by linarith
      have a4 : j + 1 ≤ v := by exact_mod_cast a3
      have h4 := H v hv0 (k + 1) (k + v - j) (by omega) (by push_cast; linarith)
        (by push_cast; linarith)
      have e1 : k + 1 - 1 = k := by ring
      have e2 : k + v - j + 1 = k + v + 1 - (j : ℤ) := by ring
      rw [e1, e2] at h4
      refine le_trans ?_ h4
      push_cast
      gcongr
      linarith)
  refine le_trans ?_ h3
  calc ε / 8 * (c * (ε / 4)) * (v : ℝ) ^ (2 * f + 2)
      = ε / 8 * v * (c * (ε / 4 * v) * (v : ℝ) ^ (2 * f)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hK

theorem cross (f : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k : ℤ,
    ε * v ≤ k → (k : ℝ) ≤ (f + 2 - ε) * v →
    c * (v : ℝ) ^ (2 * f + 2) ≤ Q v (f + 2) (k + 1) * Q v (f + 3) (k + v)
      - Q v (f + 2) k * Q v (f + 3) (k + v + 1) := by
  obtain ⟨c, hc, v0, H⟩ := cross_aux f (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
  refine ⟨c, hc, v0, fun v hv k h1 h2 => H v hv k (le_trans ?_ h1) (h2.trans ?_)⟩
  · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg v)
  · exact mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) (Nat.cast_nonneg v)

/-- one row less, `v` boxes less: the growth rate goes up by at least `c / v` -/
theorem gg_step (f : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k : ℤ,
    ε * v ≤ k → (k : ℝ) ≤ (f + 2 - ε) * v → gg v (f + 3) (k + v) + c / v ≤ gg v (f + 2) k := by
  obtain ⟨c, hc, v0, H⟩ := cross f ε hε
  refine ⟨c / 2 ^ (2 * f + 3), by positivity, max v0 1, fun v hv k h1 h2 => ?_⟩
  have hv0 : v0 ≤ v := le_trans (le_max_left _ _) hv
  have hv1 : 1 ≤ v := le_trans (le_max_right _ _) hv
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv1
  have h3 := H v hv0 k h1 h2
  have hk : 0 ≤ k ∧ k ≤ ((f + 2 : ℕ) : ℤ) * v := mid_int hε h1 h2
  have p1 : 0 < Q v (f + 2) k := Q_pos _ _ hk.1 hk.2
  have p2 : 0 < Q v (f + 3) (k + v) := Q_pos _ _ (by omega) (by
    have := hk.2; push_cast at this ⊢; nlinarith)
  have h4 : Q v (f + 2) k * Q v (f + 3) (k + v) ≤ 2 ^ (2 * f + 3) * (v : ℝ) ^ (2 * f + 3) := by
    refine (mul_le_mul (Q_le2 v (f + 1) _ hv1) (Q_le2 v (f + 2) _ hv1) p2.le (by positivity)).trans
      (le_of_eq (by ring))
  have h5 : gg v (f + 2) k - gg v (f + 3) (k + v)
      = (Q v (f + 2) (k + 1) * Q v (f + 3) (k + v) - Q v (f + 2) k * Q v (f + 3) (k + v + 1))
        / (Q v (f + 2) k * Q v (f + 3) (k + v)) := by
    unfold gg; field_simp; ring
  have h6 : c / 2 ^ (2 * f + 3) / v ≤ gg v (f + 2) k - gg v (f + 3) (k + v) := by
    rw [h5, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc c * (Q v (f + 2) k * Q v (f + 3) (k + v))
        ≤ c * (2 ^ (2 * f + 3) * (v : ℝ) ^ (2 * f + 3)) := mul_le_mul_of_nonneg_left h4 hc.le
      _ = c * (v : ℝ) ^ (2 * f + 2) * (2 ^ (2 * f + 3) * v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

/-! ### Lipschitz bounds -/

/-- quotients that change little -/
theorem quot_lip {X X' Y Y' c C v : ℝ} {f : ℕ} (hc : 0 < c) (hv : 0 < v)
    (h1 : c * v ^ (f + 2) ≤ X) (h2 : c * v ^ (f + 2) ≤ X') (h3 : |X - X'| ≤ C * v ^ (f + 1))
    (h4 : |Y'| ≤ C * v ^ (f + 1)) (h5 : |Y - Y'| ≤ C * v ^ f) :
    |Y / X - Y' / X'| ≤ (C / c + C ^ 2 / c ^ 2) / v ^ 2 := by
  have hp : 0 < c * v ^ (f + 2) := by positivity
  have pX : 0 < X := by linarith
  have pX' : 0 < X' := by linarith
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans h5
    have hvf : 0 < v ^ f := by positivity
    by_contra h'; push Not at h'
    nlinarith
  have e : Y / X - Y' / X' = (Y - Y') / X + Y' * (X' - X) / (X * X') := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have t1 : |(Y - Y') / X| ≤ C / c / v ^ 2 := by
    rw [abs_div, abs_of_pos pX, div_div, div_le_div_iff₀ pX (by positivity)]
    calc |Y - Y'| * (c * v ^ 2) ≤ C * v ^ f * (c * v ^ 2) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = C * (c * v ^ (f + 2)) := by ring
      _ ≤ C * X := mul_le_mul_of_nonneg_left h1 hC
  have t2 : |Y' * (X' - X) / (X * X')| ≤ C ^ 2 / c ^ 2 / v ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos pX pX'), div_div,
      div_le_div_iff₀ (mul_pos pX pX') (by positivity), abs_sub_comm X' X]
    calc |Y'| * |X - X'| * (c ^ 2 * v ^ 2)
        ≤ C * v ^ (f + 1) * (C * v ^ (f + 1)) * (c ^ 2 * v ^ 2) := by gcongr
      _ = C ^ 2 * (c * v ^ (f + 2) * (c * v ^ (f + 2))) := by ring
      _ ≤ C ^ 2 * (X * X') := by gcongr
  calc _ ≤ C / c / v ^ 2 + C ^ 2 / c ^ 2 / v ^ 2 := add_le_add t1 t2
    _ = _ := by ring

/-- change of the ceiling by one -/
theorem Q_ceil (v : ℕ) : ∀ (f : ℕ) (s : ℤ), 0 ≤ Q (v + 1) (f + 2) s - Q v (f + 2) s ∧
    Q (v + 1) (f + 2) s - Q v (f + 2) s ≤ (f + 2) * ((v : ℝ) + 2) ^ f := by
  have hs : ∀ (f : ℕ) (s : ℤ), Q (v + 1) (f + 1) s - Q v (f + 1) s
      = ∑ j ∈ range (v + 1), (Q (v + 1) f (s - j) - Q v f (s - j)) + Q (v + 1) f (s - (v + 1)) := by
    intro f s
    rw [Q_succ (v + 1), Q_succ v, sum_range_succ, sum_sub_distrib]
    push_cast; ring
  have h1 : ∀ s : ℤ, Q (v + 1) 1 s - Q v 1 s = if s = v + 1 then 1 else 0 := by
    intro s
    rw [Q_one, Q_one]
    push_cast
    by_cases h : s = v + 1
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]; norm_num
    · rw [ite_eq_right h]
      by_cases h2 : 0 ≤ s ∧ s ≤ v
      · rw [ite_eq_left (by omega), ite_eq_left h2]; norm_num
      · rw [ite_eq_right (by omega), ite_eq_right h2]; norm_num
  intro f
  induction f with
  | zero =>
    intro s
    rw [hs 1 s]
    have h2 : 0 ≤ ∑ j ∈ range (v + 1), (Q (v + 1) 1 (s - j) - Q v 1 (s - j)) ∧
        ∑ j ∈ range (v + 1), (Q (v + 1) 1 (s - j) - Q v 1 (s - j)) ≤ 1 := by
      simp only [h1]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      refine ⟨Nat.cast_nonneg _, ?_⟩
      have : #((range (v + 1)).filter fun j : ℕ => s - j = v + 1) ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; omega
      exact_mod_cast this
    have h3 : 0 ≤ Q (v + 1) 1 (s - (v + 1)) ∧ Q (v + 1) 1 (s - (v + 1)) ≤ 1 := by
      refine ⟨Q_nonneg _ _ _, ?_⟩
      have := Q_le (v + 1) 0 (s - (v + 1)); simpa using this
    constructor
    · linarith [h2.1, h3.1]
    · have := add_le_add h2.2 h3.2
      refine this.trans ?_
      norm_num
  | succ f ih =>
    intro s
    rw [hs (f + 2) s]
    have hvp : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
    have h2 := sum_nonneg fun j (_ : j ∈ range (v + 1)) => (ih (s - j)).1
    have h3 := sum_le_sum fun j (_ : j ∈ range (v + 1)) => (ih (s - j)).2
    rw [sum_const, card_range, nsmul_eq_mul] at h3
    have h4 := Q_le (v + 1) (f + 1) (s - (v + 1))
    have h5 := Q_nonneg (v + 1) (f + 2) (s - (v + 1))
    constructor
    · linarith
    · push_cast at h3 h4 ⊢
      have e1 : (v : ℝ) + 1 + 1 = v + 2 := by ring
      rw [e1] at h4
      have h6 : ((v : ℝ) + 1) * ((f + 2) * (v + 2) ^ f) ≤ (f + 2) * (v + 2) ^ (f + 1) := by
        have : (0 : ℝ) ≤ (f + 2) * (v + 2) ^ f := by positivity
        calc _ ≤ ((v : ℝ) + 2) * ((f + 2) * (v + 2) ^ f) := mul_le_mul_of_nonneg_right (by linarith) this
          _ = _ := by ring
      have h7 : ((f : ℝ) + 1 + 2) * (v + 2) ^ (f + 1)
          = (f + 2) * (v + 2) ^ (f + 1) + (v + 2) ^ (f + 1) := by ring
      rw [h7]
      linarith

theorem gg_eq {v f : ℕ} {k : ℤ} (h : 0 < Q v f k) :
    gg v f k = (Q v f (k + 1) - Q v f k) / Q v f k := by
  unfold gg; field_simp

theorem abs_sub_le' {a b M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ M) (hb' : b ≤ M) :
    |a - b| ≤ M := abs_le.2 ⟨by linarith, by linarith⟩

theorem lip_k (f : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ C > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k : ℤ,
    ε * v ≤ k → (k : ℝ) + 1 ≤ (f + 3 - ε) * v →
    |gg v (f + 3) k - gg v (f + 3) (k + 1)| ≤ C / (v : ℝ) ^ 2 := by
  obtain ⟨c, hc, v0, H⟩ := Q_mid (f + 2) ε hε
  set C : ℝ := 2 * 2 ^ (f + 1) with hC
  refine ⟨C / c + C ^ 2 / c ^ 2, by positivity, max v0 1, fun v hv k h1 h2 => ?_⟩
  have hv0 : v0 ≤ v := le_trans (le_max_left _ _) hv
  have hv1 : 1 ≤ v := le_trans (le_max_right _ _) hv
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv1
  have p1 : c * (v : ℝ) ^ (f + 2) ≤ Q v (f + 3) k := H v hv0 k h1 (by push_cast; linarith)
  have p2 : c * (v : ℝ) ^ (f + 2) ≤ Q v (f + 3) (k + 1) :=
    H v hv0 (k + 1) (by push_cast; linarith) (by push_cast; linarith)
  have hp : 0 < c * (v : ℝ) ^ (f + 2) := by positivity
  rw [gg_eq (hp.trans_le p1), gg_eq (hp.trans_le p2)]
  have d1 : ∀ s : ℤ, |Q v (f + 3) (s + 1) - Q v (f + 3) s| ≤ C * (v : ℝ) ^ (f + 1) := by
    intro s
    rw [Q_diff v (f + 2)]
    refine (abs_sub_le' (Q_nonneg _ _ _) (Q_nonneg _ _ _) (Q_le2 v (f + 1) _ hv1)
      (Q_le2 v (f + 1) _ hv1)).trans ?_
    have : (0 : ℝ) ≤ 2 ^ (f + 1) * (v : ℝ) ^ (f + 1) := by positivity
    rw [hC]; linarith
  have d2 : ∀ s : ℤ, |Q v (f + 2) (s + 1) - Q v (f + 2) s| ≤ 2 ^ f * (v : ℝ) ^ f := by
    intro s
    rw [Q_diff v (f + 1)]
    exact abs_sub_le' (Q_nonneg _ _ _) (Q_nonneg _ _ _) (Q_le2 v f _ hv1) (Q_le2 v f _ hv1)
  refine quot_lip hc hvR p1 p2 (by rw [abs_sub_comm]; exact d1 k) (d1 (k + 1)) ?_
  rw [Q_diff v (f + 2), Q_diff v (f + 2)]
  have e : k + 1 - (v : ℤ) = k - v + 1 := by ring
  rw [e]
  have a1 := d2 (k + 1)
  have a2 := d2 (k - v)
  have a3 : C * (v : ℝ) ^ f = 2 * (2 * (2 ^ f * (v : ℝ) ^ f)) := by rw [hC]; ring
  have a4 : (0 : ℝ) ≤ 2 ^ f * (v : ℝ) ^ f := by positivity
  rw [abs_le] at a1 a2 ⊢
  constructor <;> rw [a3] <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem lip_v (f : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ C > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k : ℤ,
    ε * (v + 1) ≤ k → (k : ℝ) ≤ (f + 3 - ε) * v →
    |gg v (f + 3) k - gg (v + 1) (f + 3) k| ≤ C / (v : ℝ) ^ 2 := by
  obtain ⟨c, hc, v0, H⟩ := Q_mid (f + 2) ε hε
  set C : ℝ := 3 * ((f + 3) * 3 ^ (f + 1)) + 2 * 2 ^ (f + 1) * 2 ^ (f + 1) with hC
  refine ⟨C / c + C ^ 2 / c ^ 2, by positivity, max v0 1, fun v hv k h1 h2 => ?_⟩
  have hv0 : v0 ≤ v := le_trans (le_max_left _ _) hv
  have hv1 : 1 ≤ v := le_trans (le_max_right _ _) hv
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv1
  have hvR1 : (1 : ℝ) ≤ v := by exact_mod_cast hv1
  have hf : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have hvk : ε * v ≤ k := le_trans (by nlinarith) h1
  have hpos : (0 : ℝ) ≤ f + 3 - ε := by
    by_contra h; push Not at h
    have : 0 < ε * v := by positivity
    nlinarith
  have p1 : c * (v : ℝ) ^ (f + 2) ≤ Q v (f + 3) k := H v hv0 k hvk (by push_cast; linarith)
  have p2 : c * (v : ℝ) ^ (f + 2) ≤ Q (v + 1) (f + 3) k := by
    refine le_trans ?_ (H (v + 1) (by omega) k (by push_cast; linarith)
      (by push_cast; nlinarith))
    push_cast; gcongr; linarith
  have hp : 0 < c * (v : ℝ) ^ (f + 2) := by positivity
  rw [gg_eq (hp.trans_le p1), gg_eq (hp.trans_le p2)]
  have w1 : ∀ e : ℕ, ((v : ℝ) + 2) ^ e ≤ 3 ^ e * (v : ℝ) ^ e := by
    intro e; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) e
  have g1 : ∀ s : ℤ, |Q v (f + 3) s - Q (v + 1) (f + 3) s| ≤ C * (v : ℝ) ^ (f + 1) := by
    intro s
    obtain ⟨a, b⟩ := Q_ceil v (f + 1) s
    have b' : Q (v + 1) (f + 3) s - Q v (f + 3) s ≤ (f + 3) * (3 ^ (f + 1) * (v : ℝ) ^ (f + 1)) := by
      refine b.trans ?_
      push_cast
      have := w1 (f + 1)
      calc ((f : ℝ) + 1 + 2) * ((v : ℝ) + 2) ^ (f + 1) = (f + 3) * ((v : ℝ) + 2) ^ (f + 1) := by ring
        _ ≤ _ := by gcongr
    have x1 : 0 ≤ (f + 3) * (3 ^ (f + 1) * (v : ℝ) ^ (f + 1)) := by positivity
    have x2 : 0 ≤ 2 * 2 ^ (f + 1) * 2 ^ (f + 1) * (v : ℝ) ^ (f + 1) := by positivity
    have x3 : C * (v : ℝ) ^ (f + 1) = 3 * ((f + 3) * (3 ^ (f + 1) * (v : ℝ) ^ (f + 1)))
        + 2 * 2 ^ (f + 1) * 2 ^ (f + 1) * (v : ℝ) ^ (f + 1) := by rw [hC]; ring
    rw [abs_sub_comm, abs_of_nonneg a, x3]; linarith
  have g2 : ∀ s : ℤ, 0 ≤ Q (v + 1) (f + 2) s - Q v (f + 2) s ∧
      Q (v + 1) (f + 2) s - Q v (f + 2) s ≤ (f + 3) * (3 ^ (f + 1) * (v : ℝ) ^ f) := by
    intro s
    obtain ⟨a, b⟩ := Q_ceil v f s
    refine ⟨a, b.trans ?_⟩
    have := w1 f
    have x1 : (3 : ℝ) ^ f ≤ 3 ^ (f + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((f : ℝ) + 2) * ((v : ℝ) + 2) ^ f ≤ (f + 3) * (3 ^ f * (v : ℝ) ^ f) := by
          gcongr; linarith
      _ ≤ _ := by gcongr
  have g3 : |Q (v + 1) (f + 3) (k + 1) - Q (v + 1) (f + 3) k| ≤ C * (v : ℝ) ^ (f + 1) := by
    rw [Q_diff (v + 1) (f + 2)]
    refine (abs_sub_le' (Q_nonneg _ _ _) (Q_nonneg _ _ _) (Q_le2 (v + 1) (f + 1) _ (by omega))
      (Q_le2 (v + 1) (f + 1) _ (by omega))).trans ?_
    have y1 : ((v + 1 : ℕ) : ℝ) ^ (f + 1) ≤ 2 ^ (f + 1) * (v : ℝ) ^ (f + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
    have x1 : 0 ≤ (f + 3) * (3 ^ (f + 1) * (v : ℝ) ^ (f + 1)) := by positivity
    have x2 : 0 ≤ 2 ^ (f + 1) * 2 ^ (f + 1) * (v : ℝ) ^ (f + 1) := by positivity
    have x3 : C * (v : ℝ) ^ (f + 1) = 3 * ((f + 3) * (3 ^ (f + 1) * (v : ℝ) ^ (f + 1)))
        + 2 * (2 ^ (f + 1) * 2 ^ (f + 1) * (v : ℝ) ^ (f + 1)) := by rw [hC]; ring
    have x4 : 2 ^ (f + 1) * ((v + 1 : ℕ) : ℝ) ^ (f + 1)
        ≤ 2 ^ (f + 1) * (2 ^ (f + 1) * (v : ℝ) ^ (f + 1)) := by gcongr
    rw [x3]; linarith
  refine quot_lip hc hvR p1 p2 (g1 k) g3 ?_
  rw [Q_diff v (f + 2), Q_diff (v + 1) (f + 2)]
  have a1 := g2 (k + 1)
  have a2 := g2 (k - ((v + 1 : ℕ) : ℤ))
  have a3 : |Q v (f + 2) (k - v) - Q v (f + 2) (k - ((v + 1 : ℕ) : ℤ))| ≤ 2 ^ f * (v : ℝ) ^ f := by
    have e : k - (v : ℤ) = k - ((v + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [e, Q_diff v (f + 1)]
    exact abs_sub_le' (Q_nonneg _ _ _) (Q_nonneg _ _ _) (Q_le2 v f _ hv1) (Q_le2 v f _ hv1)
  have x1 : 0 ≤ (f + 3) * (3 ^ (f + 1) * (v : ℝ) ^ f) := by positivity
  have x4 : (0 : ℝ) ≤ 2 ^ f * (v : ℝ) ^ f := by positivity
  have x5 : (2 : ℝ) ^ f * (v : ℝ) ^ f ≤ 2 * 2 ^ (f + 1) * 2 ^ (f + 1) * (v : ℝ) ^ f := by
    have : (1 : ℝ) ≤ 2 ^ f := one_le_pow₀ (by norm_num)
    have e : 2 * 2 ^ (f + 1) * 2 ^ (f + 1) * (v : ℝ) ^ f = 8 * 2 ^ f * (2 ^ f * (v : ℝ) ^ f) := by ring
    rw [e]; nlinarith
  have x3 : C * (v : ℝ) ^ f = 3 * ((f + 3) * (3 ^ (f + 1) * (v : ℝ) ^ f))
      + 2 * 2 ^ (f + 1) * 2 ^ (f + 1) * (v : ℝ) ^ f := by rw [hC]; ring
  rw [abs_le] at a3 ⊢
  constructor <;> rw [x3] <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- `g` rows less -/
theorem gg_steps (f : ℕ) (ε : ℝ) (hε : 0 < ε) (g : ℕ) : ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k : ℤ,
    ε * v ≤ k → (k : ℝ) ≤ (f + 3 - ε) * v →
    gg v (f + 3 + (g + 1)) (k + (g + 1) * v) + c / v ≤ gg v (f + 3) k := by
  induction g with
  | zero =>
    obtain ⟨c, hc, v0, H⟩ := gg_step (f + 1) ε hε
    refine ⟨c, hc, v0, fun v hv k h1 h2 => ?_⟩
    have := H v hv k h1 (by push_cast; linarith)
    simpa using this
  | succ g ih =>
    obtain ⟨c, hc, v0, H⟩ := ih
    obtain ⟨c', hc', v0', H'⟩ := gg_step (f + 1 + (g + 1)) ε hε
    refine ⟨c, hc, max v0 v0', fun v hv k h1 h2 => ?_⟩
    have a := H v (le_trans (le_max_left _ _) hv) k h1 h2
    have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have hg : (0 : ℝ) ≤ g * v := by positivity
    have b := H' v (le_trans (le_max_right _ _) hv) (k + (g + 1) * v)
      (by push_cast; linarith) (by push_cast; linarith)
    have e : k + (((g + 1 : ℕ) : ℤ) + 1) * (v : ℤ) = k + (g + 1) * v + v := by push_cast; ring
    have e2 : f + 3 + (g + 1 + 1) = f + 1 + (g + 1) + 3 := by ring
    have e3 : f + 1 + (g + 1) + 2 = f + 3 + (g + 1) := by ring
    have hq : 0 ≤ c' / (v : ℝ) := by positivity
    rw [e, e2]; rw [e3] at b
    linarith

/-- the comparison used in the recursion on the number of rows -/
theorem ratio_cmp (f g : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ v ≤ n, (1 - κ) * n ≤ v → ∀ k' k'' : ℤ, k'' ≤ k' → (k' : ℝ) ≤ k'' + κ * n →
    ε * n ≤ k'' → (k' : ℝ) ≤ (f + 3 - ε) * v →
    gg n (f + 3 + (g + 1)) (k'' + (g + 1) * n) + ρ / n ≤ gg v (f + 3) k' := by
  obtain ⟨c, hc, n1, H1⟩ := gg_steps f ε hε g
  obtain ⟨C1, hC1, n2, H2⟩ := lip_k f ε hε
  obtain ⟨C2, hC2, n3, H3⟩ := lip_v f ε hε
  set κ : ℝ := min (1 / 2) (c / (2 * (C1 + 4 * C2))) with hκ
  have hκ0 : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ * (C1 + 4 * C2) ≤ c / 2 := by
    have : κ ≤ c / (2 * (C1 + 4 * C2)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨c / 2, by positivity, κ, hκ0, max (max n1 n2) (max (2 * n3) 1), ?_⟩
  intro n hn v hvn hv k' k'' hk1 hk2 h1 h2
  have m1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have m2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have m3 : 2 * n3 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have m4 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast m4
  have hvnR : (v : ℝ) ≤ n := by exact_mod_cast hvn
  have hv2 : (n : ℝ) ≤ 2 * v := by nlinarith
  have hvR : (0 : ℝ) < v := by linarith
  have m5 : n3 ≤ v := by
    have : (n : ℝ) ≤ (2 * v : ℕ) := by push_cast; exact hv2
    have : n ≤ 2 * v := by exact_mod_cast this
    omega
  have hkk : (k'' : ℝ) ≤ k' := by exact_mod_cast hk1
  have hpos : (0 : ℝ) ≤ f + 3 - ε := by
    by_contra h; push Not at h
    have : 0 < ε * n := by positivity
    nlinarith
  have hk'n : (k' : ℝ) ≤ (f + 3 - ε) * n := h2.trans (mul_le_mul_of_nonneg_left hvnR hpos)
  -- from `v` to `n`
  have s1 : |gg v (f + 3) k' - gg n (f + 3) k'| ≤ 4 * C2 * κ / n := by
    have h := dist_le_Ico_sum_of_dist_le (f := fun i : ℕ => gg i (f + 3) k') hvn
      (d := fun _ => 4 * C2 / (n : ℝ) ^ 2) (by
        intro i hi1 hi2
        rw [Real.dist_eq]
        have a1 : (v : ℝ) ≤ i := by exact_mod_cast hi1
        have a2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi2
        refine (H3 i (by omega) k' ?_ ?_).trans ?_
        · refine le_trans (mul_le_mul_of_nonneg_left a2 hε.le) (by linarith)
        · exact h2.trans (mul_le_mul_of_nonneg_left a1 hpos)
        · have : 0 < (i : ℝ) := by linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have a3 : (n : ℝ) ^ 2 ≤ (2 * i) ^ 2 := pow_le_pow_left₀ hnR.le (by linarith) 2
          calc C2 * (n : ℝ) ^ 2 ≤ C2 * (2 * i) ^ 2 := by gcongr
            _ = _ := by ring)
    rw [Real.dist_eq, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hvn] at h
    refine h.trans ?_
    have a4 : (n : ℝ) - v ≤ κ * n := by linarith
    calc ((n : ℝ) - v) * (4 * C2 / (n : ℝ) ^ 2) ≤ κ * n * (4 * C2 / (n : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp
  -- from `k'` to `k''`
  have s2 : |gg n (f + 3) k'' - gg n (f + 3) k'| ≤ C1 * κ / n := by
    obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hk1)
    have hdR : (k' : ℝ) = k'' + d := by
      have : k' = k'' + d := by omega
      rw [this]; push_cast; ring
    have h := dist_le_Ico_sum_of_dist_le (f := fun i : ℕ => gg n (f + 3) (k'' + i)) (Nat.zero_le d)
      (d := fun _ => C1 / (n : ℝ) ^ 2) (by
        intro i _ hi2
        rw [Real.dist_eq]
        have a2 : (i : ℝ) + 1 ≤ d := by exact_mod_cast hi2
        have a3 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        have := H2 n m2 (k'' + i) (by push_cast; linarith) (by push_cast; linarith)
        have e : k'' + ((i + 1 : ℕ) : ℤ) = k'' + i + 1 := by push_cast; ring
        rw [e]; exact this)
    rw [Real.dist_eq, sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.sub_zero] at h
    have e : k'' + (d : ℤ) = k' := by omega
    rw [e] at h
    simp only [Nat.cast_zero, add_zero] at h
    refine h.trans ?_
    calc (d : ℝ) * (C1 / (n : ℝ) ^ 2) ≤ κ * n * (C1 / (n : ℝ) ^ 2) := by gcongr; linarith
      _ = _ := by field_simp
  have s3 := H1 n m1 k'' h1 (hkk.trans hk'n)
  have s4 : (4 * C2 * κ / n + C1 * κ / n : ℝ) ≤ c / 2 / n := by
    rw [← add_div]; gcongr; linarith
  have s5 : c / n = c / 2 / n + c / 2 / n := by ring
  rw [abs_le] at s1 s2
  linarith [s1.1, s1.2, s2.1, s2.2]

end StanleyLmn
