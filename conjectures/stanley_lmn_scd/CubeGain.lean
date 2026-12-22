import conjectures.stanley_lmn_scd.CubeAlBe

/-!
# Sets of middle density gain: `|N⁺(S)| / Q (k+1) ≥ |S| / Q k + c / v`
-/

namespace StanleyLmn

open Finset

noncomputable instance (f : ℕ) (ε : ℝ) (v : ℕ) (k : ℤ) : DecidablePred (Mid f ε v k) :=
  fun _ => Classical.propDecidable _

/-- integers in a real interval, upper bound -/
theorem card_int_le {v : ℕ} {x y : ℝ} (hxy : x ≤ y + 1) :
    (#((range (v + 1)).filter fun j : ℕ => x ≤ j ∧ (j : ℝ) ≤ y) : ℝ) ≤ y - x + 1 := by
  set J := (range (v + 1)).filter fun j : ℕ => x ≤ j ∧ (j : ℝ) ≤ y with hJ
  rcases J.eq_empty_or_nonempty with h | h
  · rw [h]; simp; linarith
  · have h1 := mem_filter.1 (J.min'_mem h)
    have h2 := mem_filter.1 (J.max'_mem h)
    have h3 : J ⊆ Icc (J.min' h) (J.max' h) := fun j hj =>
      mem_Icc.2 ⟨J.min'_le j hj, J.le_max' j hj⟩
    have h4 := card_le_card h3
    have h5 : J.min' h ≤ J.max' h := J.min'_le _ (J.max'_mem h)
    rw [Nat.card_Icc] at h4
    have h6 : (#J : ℝ) ≤ (J.max' h : ℝ) + 1 - J.min' h := by
      have : #J + J.min' h ≤ J.max' h + 1 := by omega
      have : (#J : ℝ) + J.min' h ≤ J.max' h + 1 := by exact_mod_cast this
      linarith
    linarith [h1.2.1, h2.2.2]

/-- The statement proved by induction on the dimension. -/
def Gain (f : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k : ℤ,
  ε * v ≤ k → (k : ℝ) ≤ (f - ε) * v → ∀ S ⊆ cube v f k,
    η * Q v f k ≤ #S → #S ≤ (1 - η) * Q v f k →
    (#S : ℝ) / Q v f k + c / v ≤ #(upC v f k S) / Q v f (k + 1)

theorem gain_one : Gain 1 := by
  intro η hη ε hε
  refine ⟨1, one_pos, 1, fun v hv k h1 h2 S hS h3 h4 => ?_⟩
  exfalso
  have hvn : (1 : ℝ) ≤ v := by exact_mod_cast hv
  have h5 : (0 : ℝ) ≤ k := le_trans (by positivity) h1
  have h6 : (k : ℝ) ≤ v := by push_cast at h2; nlinarith
  have h5' : 0 ≤ k := by exact_mod_cast h5
  have h6' : k ≤ v := by exact_mod_cast h6
  rw [Q_one, ite_eq_left ⟨h5', h6'⟩, mul_one] at h3 h4
  have h7 : (0 : ℝ) < #S := by linarith
  have h8 : (#S : ℝ) < 1 := by linarith
  have h7' : 0 < #S := by exact_mod_cast h7
  have h8' : #S < 1 := by exact_mod_cast h8
  omega

/-- total variation along an interval -/
theorem tv_bound {J : Finset ℕ} {d g h : ℕ → ℝ} {δ : ℝ}
    (hconv : ∀ a ∈ J, ∀ b ∈ J, ∀ j, a ≤ j → j ≤ b → j ∈ J)
    (hg : ∀ j ∈ J, 0 ≤ g j) (hh : ∀ j ∈ J, 0 ≤ h j)
    (h1 : ∀ j ∈ J, j + 1 ∈ J → d (j + 1) ≤ d j + h j)
    (h2 : ∀ j ∈ J, j + 1 ∈ J → d j ≤ d (j + 1) + g (j + 1))
    (sg : ∑ j ∈ J, g j ≤ δ) (sh : ∑ j ∈ J, h j ≤ δ) :
    ∀ a ∈ J, ∀ b ∈ J, a ≤ b → d b ≤ d a + δ ∧ d a ≤ d b + δ := by
  have key : ∀ k a : ℕ, a ∈ J → a + k ∈ J →
      d (a + k) ≤ d a + ∑ j ∈ Ico a (a + k), h j ∧
        d a ≤ d (a + k) + ∑ j ∈ Ico (a + 1) (a + k + 1), g j := by
    intro k a ha
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hb
      have hm : a + k ∈ J := hconv a ha _ hb _ (by omega) (by omega)
      obtain ⟨i1, i2⟩ := ih hm
      have e1 := h1 (a + k) hm hb
      have e2 := h2 (a + k) hm hb
      constructor
      · rw [show a + (k + 1) = a + k + 1 from rfl, sum_Ico_succ_top (by omega)]
        linarith
      · rw [show a + (k + 1) = a + k + 1 from rfl, sum_Ico_succ_top (by omega)]
        linarith
  intro a ha b hb hab
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  obtain ⟨i1, i2⟩ := key k a ha hb
  have s1 : ∑ j ∈ Ico a (a + k), h j ≤ ∑ j ∈ J, h j :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => by
      rw [mem_Ico] at hj; exact hconv a ha _ hb _ (by omega) (by omega)) fun j hj _ => hh j hj
  have s2 : ∑ j ∈ Ico (a + 1) (a + k + 1), g j ≤ ∑ j ∈ J, g j :=
    sum_le_sum_of_subset_of_nonneg (fun j hj => by
      rw [mem_Ico] at hj; exact hconv a ha _ hb _ (by omega) (by omega)) fun j hj _ => hg j hj
  constructor <;> linarith

/-- mass of the slices outside the middle -/
theorem tail_mass (f : ℕ) (ε' : ℝ) {v : ℕ} (hv : 1 ≤ ε' * v) (hv1 : (1 : ℝ) ≤ v) (k : ℤ) :
    ∑ j ∈ (range (v + 1)).filter (fun j : ℕ => ¬ Mid f ε' v k j), Q v (f + 1) (k - j)
      ≤ 8 * ε' * 2 ^ f * (v : ℝ) ^ (f + 1) := by
  set B1 := (range (v + 1)).filter fun j : ℕ => (0 : ℝ) ≤ j ∧ (j : ℝ) ≤ ε' * v
  set B2 := (range (v + 1)).filter fun j : ℕ => (1 - ε') * v ≤ j ∧ (j : ℝ) ≤ v
  set B3 := (range (v + 1)).filter fun j : ℕ => (k : ℝ) - ε' * v ≤ j ∧ (j : ℝ) ≤ k
  set B4 := (range (v + 1)).filter fun j : ℕ => (k : ℝ) - (f + 1) * v ≤ j ∧
    (j : ℝ) ≤ k - (f + 1 - ε') * v
  have b1 : (#B1 : ℝ) ≤ 2 * (ε' * v) := by
    have := card_int_le (v := v) (x := 0) (y := ε' * v) (by linarith); linarith
  have b2 : (#B2 : ℝ) ≤ 2 * (ε' * v) := by
    have := card_int_le (v := v) (x := (1 - ε') * v) (y := v) (by nlinarith)
    have e : (v : ℝ) - (1 - ε') * v + 1 = ε' * v + 1 := by ring
    rw [e] at this; linarith
  have b3 : (#B3 : ℝ) ≤ 2 * (ε' * v) := by
    have := card_int_le (v := v) (x := (k : ℝ) - ε' * v) (y := k) (by linarith); linarith
  have b4 : (#B4 : ℝ) ≤ 2 * (ε' * v) := by
    have := card_int_le (v := v) (x := (k : ℝ) - (f + 1) * v) (y := k - (f + 1 - ε') * v)
      (by nlinarith)
    have e : (k : ℝ) - (f + 1 - ε') * v - (k - (f + 1) * v) + 1 = ε' * v + 1 := by ring
    rw [e] at this; linarith
  have hK : (0 : ℝ) ≤ ((v : ℝ) + 1) ^ f := by positivity
  have hsub : ∑ j ∈ (range (v + 1)).filter (fun j : ℕ => ¬ Mid f ε' v k j), Q v (f + 1) (k - j)
      ≤ ∑ j ∈ B1 ∪ B2 ∪ (B3 ∪ B4), Q v (f + 1) (k - j) := by
    rw [← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => Q_nonneg _ _ _
    rw [mem_filter] at hj
    obtain ⟨hj, hne⟩ := hj
    rw [mem_filter] at hj
    have r0 : (j : ℝ) ≤ v := by
      have := mem_range.1 hj.1; exact_mod_cast (by omega : j ≤ v)
    have r1 : 0 ≤ k - (j : ℤ) := by
      by_contra h; exact hne (Q_neg _ _ (by omega))
    have r2 : k - (j : ℤ) ≤ ((f + 1 : ℕ) : ℤ) * v := by
      by_contra h; exact hne (Q_large _ _ (by omega))
    have r1' : (j : ℝ) ≤ k := by have : (j : ℤ) ≤ k := by omega
                                 exact_mod_cast this
    have r2' : (k : ℝ) - j ≤ (f + 1) * v := by exact_mod_cast r2
    by_contra hcon
    simp only [B1, B2, B3, B4, mem_union, mem_filter, hj.1, true_and, not_or, not_and, not_le] at hcon
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hcon
    apply hj.2
    refine ⟨(c1 (Nat.cast_nonneg j)).le, ?_, ?_, ?_⟩
    · by_contra h; push Not at h; linarith [c2 h.le]
    · by_contra h; push Not at h; linarith [c3 (by linarith)]
    · by_contra h; push Not at h; linarith [c4 (by linarith)]
  have hcard : (#(B1 ∪ B2 ∪ (B3 ∪ B4)) : ℝ) ≤ 8 * (ε' * v) := by
    have h1 := card_union_le (B1 ∪ B2) (B3 ∪ B4)
    have h2 := card_union_le B1 B2
    have h3 := card_union_le B3 B4
    have : #(B1 ∪ B2 ∪ (B3 ∪ B4)) ≤ #B1 + #B2 + (#B3 + #B4) := by omega
    have : (#(B1 ∪ B2 ∪ (B3 ∪ B4)) : ℝ) ≤ #B1 + #B2 + (#B3 + #B4) := by exact_mod_cast this
    linarith
  calc _ ≤ _ := hsub
    _ ≤ ∑ j ∈ B1 ∪ B2 ∪ (B3 ∪ B4), ((v : ℝ) + 1) ^ f := sum_le_sum fun j _ => Q_le _ _ _
    _ = (#(B1 ∪ B2 ∪ (B3 ∪ B4)) : ℝ) * ((v : ℝ) + 1) ^ f := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 8 * (ε' * v) * (2 * v) ^ f := by
        apply mul_le_mul hcard _ hK (by linarith)
        gcongr; linarith
    _ = 8 * ε' * 2 ^ f * (v : ℝ) ^ (f + 1) := by rw [mul_pow]; ring

theorem card_mid_ge {f : ℕ} {ε ε' : ℝ} {v : ℕ} {k : ℤ} (he : 0 < ε') (h1 : 4 * ε' ≤ ε)
    (h2 : 8 * ε' ≤ 1) (hv : 1 ≤ ε' * v) (hk1 : ε * v ≤ k) (hk2 : (k : ℝ) ≤ (f + 2 - ε) * v) :
    ε' * v ≤ #((range (v + 1)).filter (Mid f ε' v k)) := by
  have hvn : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hfv : (0 : ℝ) ≤ f * v := by positivity
  have p1 : 4 * ε' * v ≤ ε * v := mul_le_mul_of_nonneg_right h1 hvn
  have p2 : 8 * ε' * v ≤ 1 * v := mul_le_mul_of_nonneg_right h2 hvn
  have hx0 : 0 ≤ max (ε' * v) (k - (f + 1 - ε') * v) := le_max_of_le_left (by positivity)
  have hy0 : min ((1 - ε') * v) (k - ε' * v) ≤ v := min_le_of_left_le (by nlinarith)
  have h3 := card_int (v := v) hx0 hy0
  have h4 : max (ε' * v) (k - (f + 1 - ε') * v) + 2 * (ε' * v)
      ≤ min ((1 - ε') * v) (k - ε' * v) := by
    rw [← max_add_add_right]
    refine max_le (le_min ?_ ?_) (le_min ?_ ?_) <;> nlinarith
  have h5 : (range (v + 1)).filter (fun j : ℕ => max (ε' * v) (k - (f + 1 - ε') * v) ≤ j ∧
      (j : ℝ) ≤ min ((1 - ε') * v) (k - ε' * v)) ⊆ (range (v + 1)).filter (Mid f ε' v k) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    obtain ⟨a, b, c⟩ := hj
    rw [max_le_iff] at b
    rw [le_min_iff] at c
    exact ⟨a, b.1, c.1, by linarith [c.2], by linarith [b.2]⟩
  have h6 : (#((range (v + 1)).filter (fun j : ℕ => max (ε' * v) (k - (f + 1 - ε') * v) ≤ j ∧
      (j : ℝ) ≤ min ((1 - ε') * v) (k - ε' * v))) : ℝ) ≤ #((range (v + 1)).filter (Mid f ε' v k)) := by
    exact_mod_cast card_le_card h5
  linarith

theorem gain_succ (f : ℕ) (IH : Gain (f + 1)) : Gain (f + 2) := by
  intro η hη ε hε
  obtain ⟨c0, hc0, v0, H0⟩ := Q_mid (f + 1) (ε / 2) (by positivity)
  obtain ⟨ε', he', e1, e2, e3⟩ : ∃ ε' > 0, 4 * ε' ≤ ε ∧ 8 * ε' ≤ 1 ∧ 8 * ε' * 2 ^ f ≤ η / 4 * c0 := by
    refine ⟨min (ε / 4) (min (1 / 8) (η * c0 / (32 * 2 ^ f))), by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (ε / 4) (min (1 / 8) (η * c0 / (32 * 2 ^ f)))]
    · linarith [min_le_right (ε / 4) (min (1 / 8) (η * c0 / (32 * 2 ^ f))),
        min_le_left (1 / 8 : ℝ) (η * c0 / (32 * 2 ^ f))]
    · have := (min_le_right (ε / 4) (min (1 / 8) (η * c0 / (32 * 2 ^ f)))).trans
        (min_le_right (1 / 8 : ℝ) (η * c0 / (32 * 2 ^ f)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  obtain ⟨a1, ha1, v1, H1⟩ := al_lower f ε' he'
  obtain ⟨b1, hb1, v2, H2⟩ := be_lower f ε' he'
  obtain ⟨c2, hc2, v3, H3⟩ := IH (η / 8) (by positivity) ε' he'
  obtain ⟨c1, hc1, hca, hcb⟩ : ∃ c1 > 0, c1 ≤ a1 ∧ c1 ≤ b1 :=
    ⟨min a1 b1, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, δ ≤ η / 8 ∧ δ ≤ ε' * c2 :=
    ⟨min (η / 8) (ε' * c2), by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨c1 * δ / 2 ^ (2 * f + 2), by positivity,
    max (max v0 v1) (max (max v2 v3) ⌈1 / ε'⌉₊), fun v hv k hk1 hk2 S hS hS1 hS2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hv
  obtain ⟨⟨w0, w1⟩, ⟨w2, w3⟩, w4⟩ := hv
  have hv3 : 1 ≤ ε' * v := by
    have := Nat.ceil_le.1 w4
    rw [div_le_iff₀ he'] at this; linarith
  have hvn : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hvR : (1 : ℝ) ≤ v := by nlinarith
  have hvpos : (0 : ℝ) < v := by linarith
  push_cast at hk2
  have hεv : 4 ≤ ε * v := by
    have := mul_le_mul_of_nonneg_right e1 hvn; linarith
  -- the sizes of the two levels
  have q1 : c0 * (v : ℝ) ^ (f + 1) ≤ Q v (f + 2) k :=
    H0 v w0 k (by linarith) (by push_cast; linarith)
  have q2 : c0 * (v : ℝ) ^ (f + 1) ≤ Q v (f + 2) (k + 1) :=
    H0 v w0 (k + 1) (by push_cast; linarith) (by push_cast; linarith)
  have q3 : ∀ s, Q v (f + 2) s ≤ 2 ^ (f + 1) * (v : ℝ) ^ (f + 1) := fun s =>
    (Q_le v (f + 1) s).trans (by rw [← mul_pow]; gcongr; linarith)
  have hvp : 0 < c0 * (v : ℝ) ^ (f + 1) := by positivity
  have p1 : 0 < Q v (f + 2) k := by linarith
  have p2 : 0 < Q v (f + 2) (k + 1) := by linarith
  have hη1 : η ≤ 1 / 2 := by
    by_contra h
    push Not at h
    nlinarith
  set T := upC v (f + 2) k S with hT
  -- it is enough to bound the gain
  suffices hG : c1 * δ * (v : ℝ) ^ (2 * f + 1)
      ≤ (#T : ℝ) * Q v (f + 2) k - #S * Q v (f + 2) (k + 1) by
    have h1 : Q v (f + 2) k * Q v (f + 2) (k + 1) ≤ 2 ^ (2 * f + 2) * (v : ℝ) ^ (2 * f + 2) :=
      (mul_le_mul (q3 k) (q3 (k + 1)) p2.le (by positivity)).trans (le_of_eq (by ring))
    have h2 : c1 * δ / 2 ^ (2 * f + 2) / v * (Q v (f + 2) k * Q v (f + 2) (k + 1))
        ≤ c1 * δ * (v : ℝ) ^ (2 * f + 1) := by
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
      field_simp
      ring
    rw [← sub_nonneg]
    have h3 : (#T : ℝ) / Q v (f + 2) (k + 1) - (#S / Q v (f + 2) k + c1 * δ / 2 ^ (2 * f + 2) / v)
        = ((#T : ℝ) * Q v (f + 2) k - #S * Q v (f + 2) (k + 1)
            - c1 * δ / 2 ^ (2 * f + 2) / v * (Q v (f + 2) k * Q v (f + 2) (k + 1)))
          / (Q v (f + 2) k * Q v (f + 2) (k + 1)) := by
      field_simp
      ring
    rw [h3]
    exact div_nonneg (by linarith) (by positivity)
  by_contra hG
  push Not at hG
  rw [hT, gain_identity hS] at hG
  rw [← hT] at hG
  set d := den v (f + 1) k S with hd
  set F := den v (f + 1) (k + 1) T with hF
  set J := (range (v + 1)).filter (Mid f ε' v k) with hJ
  have hJv : ∀ j ∈ J, j < v := by
    intro j hj
    rw [hJ, mem_filter] at hj
    have : (j : ℝ) < v := by have := hj.2.2.1; linarith
    exact_mod_cast this
  have A0 : ∀ j ∈ range (v + 1), 0 ≤ al v (f + 1) k j * (F j - d j) := fun j hj =>
    al_term_nonneg (nmp _) hS (by rw [mem_range] at hj; omega)
  have B0 : ∀ j ∈ range v, 0 ≤ be v (f + 1) k j * (F (j + 1) - d j) := fun j hj =>
    be_term_nonneg' hS (by rwa [mem_range] at hj)
  have hV : 0 < c1 * (v : ℝ) ^ (2 * f + 1) := by positivity
  have hal : ∀ j ∈ J, c1 * (v : ℝ) ^ (2 * f + 1) ≤ al v (f + 1) k j := fun j hj =>
    (by gcongr : c1 * (v : ℝ) ^ (2 * f + 1) ≤ a1 * (v : ℝ) ^ (2 * f + 1)).trans
      (H1 v w1 k j (mem_filter.1 hj).2)
  have hbe : ∀ j ∈ J, c1 * (v : ℝ) ^ (2 * f + 1) ≤ be v (f + 1) k j := fun j hj =>
    (by gcongr : c1 * (v : ℝ) ^ (2 * f + 1) ≤ b1 * (v : ℝ) ^ (2 * f + 1)).trans
      (H2 v w2 k j (mem_filter.1 hj).2)
  have g0 : ∀ j ∈ J, 0 ≤ F j - d j := fun j hj => by
    have h1 := A0 j (mem_filter.1 hj).1
    exact nonneg_of_mul_nonneg_right h1 (hV.trans_le (hal j hj))
  have h0 : ∀ j ∈ J, 0 ≤ F (j + 1) - d j := fun j hj => by
    have h1 := B0 j (mem_range.2 (hJv j hj))
    exact nonneg_of_mul_nonneg_right h1 (hV.trans_le (hbe j hj))
  have sA : (c1 * (v : ℝ) ^ (2 * f + 1)) * ∑ j ∈ J, (F j - d j)
      ≤ ∑ j ∈ range (v + 1), al v (f + 1) k j * (F j - d j) := by
    rw [mul_sum]
    refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hal j hj) (g0 j hj)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j hj _ => A0 j hj
  have sB : (c1 * (v : ℝ) ^ (2 * f + 1)) * ∑ j ∈ J, (F (j + 1) - d j)
      ≤ ∑ j ∈ range v, be v (f + 1) k j * (F (j + 1) - d j) := by
    rw [mul_sum]
    refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hbe j hj) (h0 j hj)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (hJv j hj)) fun j hj _ => B0 j hj
  have tA := sum_nonneg A0
  have tB := sum_nonneg B0
  have uA : ∑ j ∈ J, (F j - d j) < δ := by
    refine lt_of_mul_lt_mul_left (a := c1 * (v : ℝ) ^ (2 * f + 1)) ?_ hV.le
    calc _ ≤ _ := sA
      _ < c1 * δ * (v : ℝ) ^ (2 * f + 1) := by linarith
      _ = _ := by ring
  have uB : ∑ j ∈ J, (F (j + 1) - d j) < δ := by
    refine lt_of_mul_lt_mul_left (a := c1 * (v : ℝ) ^ (2 * f + 1)) ?_ hV.le
    calc _ ≤ _ := sB
      _ < c1 * δ * (v : ℝ) ^ (2 * f + 1) := by linarith
      _ = _ := by ring
  have hconv : ∀ a ∈ J, ∀ b ∈ J, ∀ j, a ≤ j → j ≤ b → j ∈ J := by
    intro a ha b hb j h1 h2
    rw [hJ, mem_filter] at ha hb ⊢
    have h1' : (a : ℝ) ≤ j := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ b := by exact_mod_cast h2
    refine ⟨by rw [mem_range] at hb ⊢; omega, ?_, ?_, ?_, ?_⟩
    · linarith [ha.2.1]
    · linarith [hb.2.2.1]
    · linarith [hb.2.2.2.1]
    · linarith [ha.2.2.2.2]
  have tv := tv_bound (d := d) (g := fun j => F j - d j) (h := fun j => F (j + 1) - d j) hconv g0 h0
    (fun j hj hj1 => by have := g0 _ hj1; linarith) (fun j hj hj1 => by
      have := g0 _ hj1; have := h0 _ hj; linarith) uA.le uB.le
  have tv' : ∀ a ∈ J, ∀ b ∈ J, d b ≤ d a + δ := by
    intro a ha b hb
    rcases le_total a b with h | h
    · exact (tv a ha b hb h).1
    · exact (tv b hb a ha h).2
  have hJcard : ε' * v ≤ #J := card_mid_ge he' e1 e2 hv3 hk1 hk2
  have hJne : J.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #J := by linarith
    exact_mod_cast this
  -- the size of `S` through its slices
  have tail := (tail_mass f ε' hv3 hvR k).trans
    (mul_le_mul_of_nonneg_right e3 (by positivity : (0 : ℝ) ≤ (v : ℝ) ^ (f + 1)))
  have tail2 : η / 4 * c0 * (v : ℝ) ^ (f + 1) ≤ η / 4 * Q v (f + 2) k := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left q1 (by positivity)
  have hSsum : (#S : ℝ) = ∑ j ∈ J, d j * Q v (f + 1) (k - j)
      + ∑ j ∈ (range (v + 1)).filter (fun j => ¬ Mid f ε' v k j), d j * Q v (f + 1) (k - j) := by
    rw [hJ, sum_filter_add_sum_filter_not, card_eq_sum_sl hS]
    push_cast
    exact sum_congr rfl fun j hj => (den_mul hS (by rw [mem_range] at hj; omega)).symm
  have hQsum : Q v (f + 2) k = ∑ j ∈ J, Q v (f + 1) (k - j)
      + ∑ j ∈ (range (v + 1)).filter (fun j => ¬ Mid f ε' v k j), Q v (f + 1) (k - j) := by
    rw [hJ, sum_filter_add_sum_filter_not]; rfl
  have r1 : ∑ j ∈ (range (v + 1)).filter (fun j => ¬ Mid f ε' v k j), d j * Q v (f + 1) (k - j)
      ≤ ∑ j ∈ (range (v + 1)).filter (fun j => ¬ Mid f ε' v k j), Q v (f + 1) (k - j) :=
    sum_le_sum fun j hj => mul_le_of_le_one_left (Q_nonneg _ _ _)
      (den_le_one hS (by have := mem_range.1 (mem_filter.1 hj).1; omega))
  have r2 : 0 ≤ ∑ j ∈ (range (v + 1)).filter (fun j => ¬ Mid f ε' v k j), d j * Q v (f + 1) (k - j) :=
    sum_nonneg fun j _ => mul_nonneg (den_nonneg _ _ _ _ _) (Q_nonneg _ _ _)
  have r3 : 0 ≤ ∑ j ∈ (range (v + 1)).filter (fun j => ¬ Mid f ε' v k j), Q v (f + 1) (k - j) :=
    sum_nonneg fun j _ => Q_nonneg _ _ _
  have r4 : 0 ≤ ∑ j ∈ J, Q v (f + 1) (k - j) := sum_nonneg fun j _ => Q_nonneg _ _ _
  by_cases hcase : ∃ j ∈ J, η / 4 ≤ d j ∧ d j ≤ 1 - η / 4
  · obtain ⟨j0, hj0, l1, l2⟩ := hcase
    have hall : ∀ j ∈ J, c2 / v ≤ F j - d j := by
      intro j hj
      have m1 := tv' j0 hj0 j hj
      have m2 := tv' j hj j0 hj0
      have hjm := (mem_filter.1 hj).2
      have hjv : j ≤ v := (hJv j hj).le
      have hQ0 : 0 < Q v (f + 1) (k - j) := by
        rcases (Q_nonneg v (f + 1) (k - j)).eq_or_lt with h | h
        · exfalso
          have : d j = 0 := by rw [hd]; unfold den; rw [← h, div_zero]
          linarith
        · exact h
      have hslc : sl S j ⊆ cube v (f + 1) (k - j) := by
        rw [← sl_cube v (f + 1) k hjv]; exact sl_mono hS j
      have hdj : d j * Q v (f + 1) (k - j) = #(sl S j) := den_mul hS hjv
      have m3 := H3 v w3 (k - j) (by push_cast; exact hjm.2.2.1) (by push_cast; exact hjm.2.2.2)
        (sl S j) hslc (by rw [← hdj]; exact mul_le_mul_of_nonneg_right (by linarith) hQ0.le)
        (by rw [← hdj]; exact mul_le_mul_of_nonneg_right (by linarith) hQ0.le)
      have e : k - (j : ℤ) + 1 = k + 1 - j := by ring
      rw [e] at m3
      have m4 : (#(upC v (f + 1) (k - j) (sl S j)) : ℝ) / Q v (f + 1) (k + 1 - j) ≤ F j := by
        rw [hF]; unfold den
        apply div_le_div_of_nonneg_right _ (Q_nonneg _ _ _)
        exact_mod_cast card_le_card (up_sl_subset S hjv)
      have m5 : d j = (#(sl S j) : ℝ) / Q v (f + 1) (k - j) := rfl
      rw [m5]; linarith
    have h1 := sum_le_sum hall
    rw [sum_const, nsmul_eq_mul] at h1
    have h2 : ε' * v * (c2 / v) ≤ #J * (c2 / v) := mul_le_mul_of_nonneg_right hJcard (by positivity)
    have h3 : ε' * v * (c2 / v) = ε' * c2 := by field_simp
    linarith
  · push Not at hcase
    obtain ⟨j0, hj0⟩ := hJne
    rcases lt_or_ge (d j0) (η / 4) with h | h
    · have hall : ∀ j ∈ J, d j ≤ η / 4 := by
        intro j hj
        by_contra hc
        push Not at hc
        have := hcase j hj hc.le
        have := tv' j0 hj0 j hj
        linarith
      have h1 : ∑ j ∈ J, d j * Q v (f + 1) (k - j) ≤ η / 4 * ∑ j ∈ J, Q v (f + 1) (k - j) := by
        rw [mul_sum]
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hall j hj) (Q_nonneg _ _ _)
      have h2 : η / 4 * ∑ j ∈ J, Q v (f + 1) (k - j) ≤ η / 4 * Q v (f + 2) k :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : 0 < η * Q v (f + 2) k := by positivity
      linarith
    · have hj0' := hcase j0 hj0 h
      have hall : ∀ j ∈ J, 1 - η / 4 ≤ d j := by
        intro j hj
        by_contra hc
        push Not at hc
        have h5 := tv' j hj j0 hj0
        rcases lt_or_ge (d j) (η / 4) with h' | h'
        · linarith
        · exact absurd (hcase j hj h') (by linarith)
      have h1 : (1 - η / 4) * ∑ j ∈ J, Q v (f + 1) (k - j) ≤ ∑ j ∈ J, d j * Q v (f + 1) (k - j) := by
        rw [mul_sum]
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hall j hj) (Q_nonneg _ _ _)
      have h3 : 0 < η * Q v (f + 2) k := by positivity
      nlinarith

theorem gain (f : ℕ) : Gain (f + 1) := by
  induction f with
  | zero => exact gain_one
  | succ f ih => exact gain_succ f ih

end StanleyLmn
