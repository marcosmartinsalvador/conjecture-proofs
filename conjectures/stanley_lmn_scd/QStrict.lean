import conjectures.stanley_lmn_scd.QMid

/-!
# Strict log-concavity in the middle region, with the right order of magnitude
-/

namespace StanleyLmn

open Finset

/-- One-step strict log-concavity for `Q v (f+2)` in the middle region. -/
def StrictLC (f : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ s : ℤ,
    ε * v ≤ s → (s : ℝ) ≤ (f + 2 - ε) * v →
    c * (v : ℝ) ^ (2 * f) ≤ Q v (f + 2) s * Q v (f + 2) s - Q v (f + 2) (s - 1) * Q v (f + 2) (s + 1)

/-- Two-point strict log-concavity. -/
def StrictLC2 (f : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ a s : ℤ,
    a ≤ s → ε * v ≤ a → (s : ℝ) + 1 ≤ (f + 2 - ε) * v →
    c * ((s : ℝ) + 1 - a) * (v : ℝ) ^ (2 * f)
      ≤ Q v (f + 2) a * Q v (f + 2) s - Q v (f + 2) (a - 1) * Q v (f + 2) (s + 1)

/-- Ratio form. -/
def StrictR (f : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ a s : ℤ,
    a ≤ s → ε * v ≤ a → (s : ℝ) ≤ (f + 2 - ε) * v →
    c * ((s : ℝ) - a) / (v : ℝ) ^ 2 ≤ R v (f + 2) s - R v (f + 2) a

theorem mid_int {f v : ℕ} {ε : ℝ} (hε : 0 < ε) {s : ℤ} (h1 : ε * v ≤ s)
    (h2 : (s : ℝ) ≤ (f + 2 - ε) * v) : 0 ≤ s ∧ s ≤ ((f + 2 : ℕ) : ℤ) * v := by
  have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  constructor
  · have : (0 : ℝ) ≤ s := le_trans (by positivity) h1
    exact_mod_cast this
  · have : (s : ℝ) ≤ ((f + 2 : ℕ) : ℝ) * v := by push_cast; nlinarith
    exact_mod_cast this

theorem strictR_of_strictLC {f : ℕ} (h : StrictLC f) : StrictR f := by
  intro ε hε
  obtain ⟨c, hc, v₀, h⟩ := h ε hε
  refine ⟨c / 4 ^ (f + 1), by positivity, max v₀ 1, fun v hv a s has ha hs => ?_⟩
  have hv1 : v₀ ≤ v := le_trans (le_max_left _ _) hv
  have hv2 : 1 ≤ v := le_trans (le_max_right _ _) hv
  have hv0 : (1 : ℝ) ≤ v := by exact_mod_cast hv2
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, s = a + k := ⟨(s - a).toNat, by omega⟩
  clear has
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hs
    have hs' : ((a + k : ℤ) : ℝ) ≤ (f + 2 - ε) * v := by push_cast; linarith
    have ih' := ih hs'
    have ha' : ε * v ≤ ((a + k : ℤ) : ℝ) := by
      push_cast; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have h1 := h v hv1 (a + k) ha' hs'
    have r1 := mid_int hε ha' hs'
    have r2 := mid_int hε (v := v) (f := f) (s := a + k + 1) (by push_cast; push_cast at ha'; linarith)
      (by push_cast; linarith)
    have h2 := Q_defect v (f + 2) (a := a + k) (s := a + k) r1.1 r1.2 (by omega) r2.2
    rw [h2] at h1
    have b1 := Q_le v (f + 1) (a + k)
    have b2 := Q_le v (f + 1) (a + k + 1)
    have p1 := Q_pos v (f + 2) r1.1 r1.2
    have p2 := Q_pos v (f + 2) r2.1 r2.2
    set d := R v (f + 2) (a + k + 1) - R v (f + 2) (a + k) with hd
    have hdpos : 0 ≤ d := by
      rw [hd, sub_nonneg]; exact R_mono v (f + 2) r1.1 (by omega) r2.2
    have h3 : c * (v : ℝ) ^ (2 * f) ≤ (((v : ℝ) + 1) ^ (f + 1) * ((v : ℝ) + 1) ^ (f + 1)) * d :=
      h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul b1 b2 p2.le (by positivity)) hdpos)
    have h4 : ((v : ℝ) + 1) ^ (f + 1) * ((v : ℝ) + 1) ^ (f + 1) ≤ 4 ^ (f + 1) * (v : ℝ) ^ (2 * f + 2) := by
      have : (v : ℝ) + 1 ≤ 2 * v := by linarith
      calc ((v : ℝ) + 1) ^ (f + 1) * ((v : ℝ) + 1) ^ (f + 1)
          ≤ (2 * v) ^ (f + 1) * (2 * v) ^ (f + 1) := by gcongr
        _ = (4 : ℝ) ^ (f + 1) * (v : ℝ) ^ (2 * f + 2) := by
          have : (4 : ℝ) = 2 * 2 := by norm_num
          rw [this, mul_pow, mul_pow]; ring
    have h5 : c / 4 ^ (f + 1) / (v : ℝ) ^ 2 ≤ d := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have h6 := h3.trans (mul_le_mul_of_nonneg_right h4 hdpos)
      have h7 : c * (v : ℝ) ^ (2 * f) ≤ (d * (4 ^ (f + 1) * (v : ℝ) ^ 2)) * (v : ℝ) ^ (2 * f) := by
        calc _ ≤ _ := h6
          _ = _ := by ring
      exact le_of_mul_le_mul_right h7 (by positivity)
    have e1 : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by push_cast; ring
    rw [e1]
    have e2 : c / 4 ^ (f + 1) * (((a + k + 1 : ℤ) : ℝ) - a) / (v : ℝ) ^ 2
        = c / 4 ^ (f + 1) * (((a + k : ℤ) : ℝ) - a) / (v : ℝ) ^ 2 + c / 4 ^ (f + 1) / (v : ℝ) ^ 2 := by
      push_cast; ring
    rw [e2]
    linarith

theorem strictLC2_of_strictLC {f : ℕ} (h : StrictLC f) : StrictLC2 f := by
  intro ε hε
  obtain ⟨c, hc, v₀, h⟩ := strictR_of_strictLC h ε hε
  obtain ⟨c', hc', v₁, h'⟩ := Q_mid (f + 1) ε hε
  refine ⟨c' * c' * c, by positivity, max (max v₀ v₁) 1, fun v hv a s has ha hs => ?_⟩
  have hv0 : v₀ ≤ v := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hv)
  have hv1 : v₁ ≤ v := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hv)
  have hv2 : (1 : ℝ) ≤ v := by exact_mod_cast le_trans (le_max_right _ _) hv
  have has' : (a : ℝ) ≤ s := by exact_mod_cast has
  have r1 := mid_int hε ha (f := f) (by linarith)
  have r2 := mid_int hε (v := v) (f := f) (s := s + 1) (by push_cast; linarith) (by push_cast; linarith)
  rw [Q_defect v (f + 2) r1.1 r1.2 r2.1 r2.2]
  have h1 := h v hv0 a (s + 1) (by omega) ha (by push_cast; linarith)
  have h2 := h' v hv1 a ha (by push_cast; linarith)
  have h3 := h' v hv1 (s + 1) (by push_cast; linarith) (by push_cast; linarith)
  have h4 : 0 ≤ (s : ℝ) + 1 - a := by linarith
  calc c' * c' * c * ((s : ℝ) + 1 - a) * (v : ℝ) ^ (2 * f)
      = ((c' * (v : ℝ) ^ (f + 1)) * (c' * (v : ℝ) ^ (f + 1)))
          * (c * (((s + 1 : ℤ) : ℝ) - a) / (v : ℝ) ^ 2) := by
        push_cast; field_simp; ring
    _ ≤ _ := by
        apply mul_le_mul (mul_le_mul h2 h3 (by positivity) (Q_nonneg _ _ _)) h1
        · push_cast; positivity
        · exact mul_nonneg (Q_nonneg _ _ _) (Q_nonneg _ _ _)

theorem strictLC_zero : StrictLC 0 := by
  intro ε hε
  refine ⟨1, one_pos, ⌈1 / ε⌉₊, fun v hv s h1 h2 => ?_⟩
  have hv2 : 1 / ε ≤ v := Nat.ceil_le.1 hv
  have hv3 : 1 ≤ ε * v := by rw [div_le_iff₀ hε] at hv2; linarith
  have h3 : (1 : ℝ) ≤ s := hv3.trans h1
  have h4 : 1 ≤ s := by exact_mod_cast h3
  have h5 : (s : ℝ) + 1 ≤ 2 * v := by push_cast at h2; linarith
  have h6 : s + 1 ≤ 2 * v := by exact_mod_cast h5
  simp only [Nat.mul_zero, pow_zero, mul_one, Nat.zero_add]
  rcases lt_trichotomy s v with h | h | h
  · rw [Q_two_low v (by omega) (by omega), Q_two_low v (by omega) (by omega),
      Q_two_low v (by omega) (by omega)]
    push_cast; nlinarith
  · rw [Q_two_low v (s := s) (by omega) (by omega), Q_two_low v (by omega) (by omega),
      Q_two_high v (s := s + 1) (by omega) (by omega), h]
    have : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    push_cast; nlinarith
  · rw [Q_two_high v (s := s) (by omega) (by omega), Q_two_high v (by omega) (by omega),
      Q_two_high v (by omega) (by omega)]
    push_cast; nlinarith

theorem strictLC_succ {f : ℕ} (h : StrictLC f) : StrictLC (f + 1) := by
  intro ε₀ hε₀
  set ε := min ε₀ 1 with hεdef
  have hε : 0 < ε := by positivity
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hε1 : ε ≤ 1 := min_le_right _ _
  obtain ⟨c, hc, v₀, h⟩ := strictLC2_of_strictLC h (ε / 4) (by positivity)
  refine ⟨c * (ε / 4) * (ε / 8), by positivity, max v₀ ⌈8 / ε⌉₊, fun v hv s h1' h2' => ?_⟩
  have hv0 : v₀ ≤ v := le_trans (le_max_left _ _) hv
  have hv2 : 8 / ε ≤ v := Nat.ceil_le.1 (le_trans (le_max_right _ _) hv)
  have hv3 : 8 ≤ ε * v := by rw [div_le_iff₀ hε] at hv2; linarith
  have hvn : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hfv : (0 : ℝ) ≤ f * v := by positivity
  have hεv : ε * v ≤ 1 * v := mul_le_mul_of_nonneg_right hε1 hvn
  have hεv' : ε * v ≤ ε₀ * v := mul_le_mul_of_nonneg_right hεle hvn
  have h1 : ε * v ≤ s := hεv'.trans h1'
  have h2 : (s : ℝ) ≤ f * v + 3 * v - ε * v := by push_cast at h2'; nlinarith
  rw [show f + 1 + 2 = (f + 2) + 1 from rfl, Q_lc_sum]
  have t1 : ∀ j ∈ range (v + 1),
      0 ≤ Q v (f + 2) (s - j) * Q v (f + 2) s - Q v (f + 2) (s - j - 1) * Q v (f + 2) (s + 1) := by
    intro j _; rw [sub_nonneg]; exact Q_lc v _ (by omega)
  have t2 : ∀ j ∈ range (v + 1), 0 ≤ Q v (f + 2) (s - v) * Q v (f + 2) (s - j - 1)
      - Q v (f + 2) (s - v - 1) * Q v (f + 2) (s - j) := by
    intro j hj
    rw [sub_nonneg]
    rw [mem_range] at hj
    rcases Nat.lt_or_ge j v with h | h
    · have := Q_lc v (f + 2) (a := s - v) (s := s - j - 1) (by omega)
      rwa [sub_add_cancel] at this
    · have : j = v := by omega
      subst this
      rw [mul_comm]
  have hpow : (v : ℝ) ^ (2 * (f + 1)) = v * v * (v : ℝ) ^ (2 * f) := by ring
  have hsum : ∀ (x y : ℝ) (T : ℕ → ℝ), 0 ≤ x → y ≤ v → ε / 4 * v ≤ y - x →
      (∀ j ∈ range (v + 1), 0 ≤ T j) →
      (∀ j ∈ range (v + 1), x ≤ (j : ℝ) → (j : ℝ) ≤ y → c * (ε / 4 * v) * (v : ℝ) ^ (2 * f) ≤ T j) →
      c * (ε / 4) * (ε / 8) * (v : ℝ) ^ (2 * (f + 1)) ≤ ∑ j ∈ range (v + 1), T j := by
    intro x y T hx hy hxy hT0 hT
    have hJ := card_int (v := v) hx hy
    set J := (range (v + 1)).filter fun j : ℕ => x ≤ j ∧ (j : ℝ) ≤ y with hJdef
    calc c * (ε / 4) * (ε / 8) * (v : ℝ) ^ (2 * (f + 1))
        = (ε / 8 * v) * (c * (ε / 4 * v) * (v : ℝ) ^ (2 * f)) := by rw [hpow]; ring
      _ ≤ (#J : ℝ) * (c * (ε / 4 * v) * (v : ℝ) ^ (2 * f)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = ∑ j ∈ J, c * (ε / 4 * v) * (v : ℝ) ^ (2 * f) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ J, T j := by
          refine sum_le_sum fun j hj => ?_
          rw [hJdef, mem_filter] at hj
          exact hT j hj.1 hj.2.1 hj.2.2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => hT0 j hj
  by_cases hcase : (s : ℝ) ≤ f * v + 2 * v - ε / 2 * v
  · refine hsum (ε / 4 * v) (ε / 2 * v) _ (by positivity) (by linarith) (by linarith)
      (fun j hj => add_nonneg (t1 j hj) (t2 j hj)) fun j hj hj1 hj2 => ?_
    have h3 := h v hv0 (s - j) s (by omega) (by push_cast; linarith) (by linarith)
    have h4 := t2 j hj
    have h5 : c * (ε / 4 * v) * (v : ℝ) ^ (2 * f)
        ≤ c * ((s : ℝ) + 1 - ((s - j : ℤ) : ℝ)) * (v : ℝ) ^ (2 * f) := by
      push_cast; gcongr; linarith
    linarith
  · push Not at hcase
    refine hsum (v - ε / 2 * v) (v - ε / 4 * v) _ (by linarith) (by nlinarith) (by linarith)
      (fun j hj => add_nonneg (t1 j hj) (t2 j hj)) fun j hj hj1 hj2 => ?_
    have hjv : (j : ℝ) + 1 ≤ v := by linarith
    have hjv' : j + 1 ≤ v := by exact_mod_cast hjv
    have h3 := h v hv0 (s - v) (s - j - 1) (by omega) (by push_cast; linarith)
      (by push_cast; linarith)
    rw [sub_add_cancel] at h3
    have h4 := t1 j hj
    have h5 : c * (ε / 4 * v) * (v : ℝ) ^ (2 * f)
        ≤ c * (((s - j - 1 : ℤ) : ℝ) + 1 - ((s - v : ℤ) : ℝ)) * (v : ℝ) ^ (2 * f) := by
      push_cast; gcongr; linarith
    linarith

theorem strictLC (f : ℕ) : StrictLC f := by
  induction f with
  | zero => exact strictLC_zero
  | succ f ih => exact strictLC_succ ih

theorem strictLC2 (f : ℕ) : StrictLC2 f := strictLC2_of_strictLC (strictLC f)

theorem strictR (f : ℕ) : StrictR f := strictR_of_strictLC (strictLC f)

end StanleyLmn
