import conjectures.stanley_lmn_scd.QBasic

/-!
# Quantitative facts on `Q v f s` for `s` in the middle region `ε v ≤ s ≤ (f - ε) v`
-/

namespace StanleyLmn

open Finset

/-- integers in a real interval -/
theorem card_int {v : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ v) :
    y - x - 1 ≤ (#((range (v + 1)).filter fun j : ℕ => x ≤ j ∧ (j : ℝ) ≤ y) : ℝ) := by
  by_cases hxy : y < x
  · have : (0 : ℝ) ≤ (#((range (v + 1)).filter fun j : ℕ => x ≤ j ∧ (j : ℝ) ≤ y) : ℝ) := by
      positivity
    linarith
  push Not at hxy
  have h1 : Icc ⌈x⌉₊ ⌊y⌋₊ ⊆ (range (v + 1)).filter fun j : ℕ => x ≤ j ∧ (j : ℝ) ≤ y := by
    intro j hj
    rw [mem_Icc] at hj
    have h2 : (j : ℝ) ≤ y := (Nat.le_floor_iff (hx.trans hxy)).1 hj.2
    have h3 : x ≤ j := Nat.ceil_le.1 hj.1
    rw [mem_filter, mem_range]
    refine ⟨?_, h3, h2⟩
    have : (j : ℝ) ≤ v := h2.trans hy
    have : j ≤ v := by exact_mod_cast this
    omega
  have h2 := card_le_card h1
  rw [Nat.card_Icc] at h2
  have h3 : (⌊y⌋₊ : ℝ) + 1 - ⌈x⌉₊ ≤ ((⌊y⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (Nat.sub_le_iff_le_add.1 le_rfl : ⌊y⌋₊ + 1 ≤ (⌊y⌋₊ + 1 - ⌈x⌉₊) + ⌈x⌉₊)
  have h4 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have h5 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  have h6 : ((⌊y⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) ≤
      (#((range (v + 1)).filter fun j : ℕ => x ≤ j ∧ (j : ℝ) ≤ y) : ℝ) := by exact_mod_cast h2
  linarith

/-- Lower bound in the middle. -/
theorem Q_mid (f : ℕ) : ∀ ε : ℝ, 0 < ε → ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ s : ℤ,
    ε * v ≤ s → (s : ℝ) ≤ (f + 1 - ε) * v → c * (v : ℝ) ^ f ≤ Q v (f + 1) s := by
  induction f with
  | zero =>
    intro ε hε
    refine ⟨1, one_pos, 0, fun v _ s h1 h2 => ?_⟩
    have hv : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have h3 : (0 : ℝ) ≤ s := le_trans (by positivity) h1
    have h4 : (s : ℝ) ≤ v := by push_cast at h2; nlinarith
    rw [Q_one, ite_eq_left ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩]
    simp
  | succ f ih =>
    intro ε hε
    set η := min ε 1 / 4 with hη
    have hη0 : 0 < η := by positivity
    have hη1 : 4 * η ≤ ε := by rw [hη]; have := min_le_left ε 1; linarith
    have hη2 : 4 * η ≤ 1 := by rw [hη]; have := min_le_right ε 1; linarith
    obtain ⟨c, hc, v₁, h⟩ := ih η hη0
    refine ⟨c * η, by positivity, max v₁ ⌈1 / η⌉₊, fun v hv s h1 h2 => ?_⟩
    have hv1 : v₁ ≤ v := le_trans (le_max_left _ _) hv
    have hv2 : 1 / η ≤ v := Nat.ceil_le.1 (le_trans (le_max_right _ _) hv)
    have hv3 : 1 ≤ η * v := by rw [div_le_iff₀ hη0] at hv2; linarith
    have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    have hf : (0 : ℝ) ≤ f := Nat.cast_nonneg f
    push_cast at h2
    have e1 := mul_le_mul_of_nonneg_right hη1 hv0
    have e2 := mul_le_mul_of_nonneg_right hη2 hv0
    have e3 : (0 : ℝ) ≤ f * v := by positivity
    set x := max 0 ((s : ℝ) - (f + 1 - η) * v) with hx
    set y := min (v : ℝ) ((s : ℝ) - η * v) with hy
    have hxy : 2 * (η * v) ≤ y - x := by
      rw [hx, hy]
      rcases max_cases 0 ((s : ℝ) - (f + 1 - η) * v) with ⟨h3, -⟩ | ⟨h3, -⟩ <;>
        rcases min_cases (v : ℝ) ((s : ℝ) - η * v) with ⟨h4, -⟩ | ⟨h4, -⟩ <;>
        rw [h3, h4] <;> nlinarith
    have hJ := card_int (v := v) (x := x) (y := y) (le_max_left _ _) (min_le_left _ _)
    set J := (range (v + 1)).filter fun j : ℕ => x ≤ j ∧ (j : ℝ) ≤ y with hJdef
    rw [Q_succ]
    calc c * η * (v : ℝ) ^ (f + 1) = (η * v) * (c * (v : ℝ) ^ f) := by ring
      _ ≤ (#J : ℝ) * (c * (v : ℝ) ^ f) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = ∑ j ∈ J, c * (v : ℝ) ^ f := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ J, Q v (f + 1) (s - j) := by
          refine sum_le_sum fun j hj => ?_
          rw [hJdef, mem_filter] at hj
          have h5 := le_trans (le_max_right _ _) hj.2.1
          have h6 := le_trans hj.2.2 (min_le_right _ _)
          apply h v hv1
          · push_cast; linarith
          · push_cast; linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => Q_nonneg _ _ _

/-- the ratio of neighbouring values -/
noncomputable def R (v f : ℕ) (s : ℤ) : ℝ := Q v f (s - 1) / Q v f s

/-- defect of log-concavity in terms of ratios -/
theorem Q_defect (v f : ℕ) {a s : ℤ} (ha0 : 0 ≤ a) (ha : a ≤ (f : ℤ) * v) (hs0 : 0 ≤ s + 1)
    (hs : s + 1 ≤ (f : ℤ) * v) :
    Q v f a * Q v f s - Q v f (a - 1) * Q v f (s + 1)
      = Q v f a * Q v f (s + 1) * (R v f (s + 1) - R v f a) := by
  have h1 := (Q_pos v f ha0 ha).ne'
  have h2 := (Q_pos v f hs0 hs).ne'
  unfold R
  rw [add_sub_cancel_right]
  field_simp

theorem R_mono (v f : ℕ) {a s : ℤ} (ha0 : 0 ≤ a) (has : a ≤ s) (hs : s ≤ (f : ℤ) * v) :
    R v f a ≤ R v f s := by
  rcases eq_or_lt_of_le has with h | h
  · rw [h]
  have h1 := Q_lc v f (a := a) (s := s - 1) (by omega)
  have h2 := Q_defect v f (a := a) (s := s - 1) ha0 (by omega) (by omega) (by omega)
  rw [sub_add_cancel] at h1 h2
  have h3 := mul_pos (Q_pos v f ha0 (by omega)) (Q_pos v f (s := s) (by omega) hs)
  have h4 : 0 ≤ Q v f a * Q v f s * (R v f s - R v f a) := by rw [← h2]; linarith
  have := nonneg_of_mul_nonneg_right h4 h3
  linarith

theorem Q_two_low (v : ℕ) {s : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ v) : Q v 2 s = s + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = s := ⟨s.toNat, by omega⟩
  rw [Q_succ]
  have : ∀ j ∈ range (v + 1), Q v 1 (k - j) = if j ∈ range (k + 1) then 1 else 0 := by
    intro j hj
    rw [mem_range] at hj
    rw [Q_one]
    congr 1
    rw [mem_range]
    apply propext
    omega
  rw [sum_congr rfl this, ← sum_filter]
  have h2 : (range (v + 1)).filter (· ∈ range (k + 1)) = range (k + 1) := by
    ext j; simp only [mem_filter, mem_range]; omega
  rw [h2]; simp

theorem Q_two_high (v : ℕ) {s : ℤ} (h0 : v ≤ s) (h1 : s ≤ 2 * v) : Q v 2 s = 2 * v + 1 - s := by
  have := Q_symm v 2 s
  rw [← this]
  push_cast
  rw [Q_two_low v (by omega) (by omega)]
  push_cast; ring

end StanleyLmn
