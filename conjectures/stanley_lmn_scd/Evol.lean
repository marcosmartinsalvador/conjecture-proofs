import conjectures.stanley_lmn_scd.RateB

/-!
# The rigid part disappears
-/

namespace StanleyLmn

open Finset

/-- size of the level `i`, no ceiling -/
noncomputable def ps (f i : ℕ) : ℝ := p i (f + 3) i

theorem ps_eq {f k : ℕ} : p (k + 1) (f + 3) k = ps f k := by
  unfold ps p; rw [srt_eq (v := k + 1) (v' := k) (Nat.le_succ k) le_rfl]

/-- how a predicate `Q level size` is passed on to the next level -/
def Rul (f i J : ℕ) (Q : ℕ → ℕ → Prop) : Prop := ∀ k u κ : ℕ, J ≤ k → k + 1 ≤ i → Q (k + 1) u →
  Gr (k + 1) (f + 3) k u κ → #(srt (k + 1) (f + 3) (k : ℤ)) + κ + 2 ≤ #(srt (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ)) →
  ∃ u', u' + κ = u ∧ Q k u'

theorem bern {c y : ℝ} {M : ℕ} (hc : 0 ≤ c) (hy : 0 ≤ y) (hy2 : y ≤ 1 / 2) (hcy : c * y ≤ 1) (hM : 2 ≤ M * c) :
    (1 - c * y) ^ M ≤ 1 - y := by
  have h1 : 1 + (M : ℝ) * (c * y) ≤ (1 + c * y) ^ M :=
    one_add_mul_le_pow (by have : 0 ≤ c * y := by positivity
                           linarith) M
  have h2 : (1 - c * y) ^ M * (1 + c * y) ^ M ≤ 1 := by
    rw [← mul_pow]
    refine pow_le_one₀ ?_ ?_
    · have : 0 ≤ c * y := by positivity
      exact mul_nonneg (by linarith) (by linarith)
    · nlinarith [sq_nonneg (c * y)]
  have h3 : 1 + 2 * y ≤ (1 + c * y) ^ M := by
    have : 2 * y ≤ M * c * y := mul_le_mul_of_nonneg_right hM hy
    linarith
  have h4 : 0 ≤ (1 - c * y) ^ M := pow_nonneg (by linarith) M
  have h5 : (1 - c * y) ^ M * (1 + 2 * y) ≤ 1 := (mul_le_mul_of_nonneg_left h3 h4).trans h2
  have h6 : 1 ≤ (1 - y) * (1 + 2 * y) := by nlinarith
  have h7 : (1 - c * y) ^ M * (1 + 2 * y) ≤ (1 - y) * (1 + 2 * y) := h5.trans h6
  exact le_of_mul_le_mul_right h7 (by linarith)

/-- **From a proportion `1 - τ` to a small proportion.** -/
theorem evol1 (f : ℕ) (hf : 2 ≤ f) (τ δ : ℝ) (hτ : 0 < τ) (hδ : 0 < δ) (J : ℕ) : ∃ I : ℕ, ∀ i ≥ I,
    ∀ Q : ℕ → ℕ → Prop, Rul f i J Q → ∀ u : ℕ, (u : ℝ) ≤ (1 - τ) * ps f i → Q i u →
      ∃ j, J ≤ j ∧ j ≤ i ∧ ∃ u' : ℕ, (u' : ℝ) ≤ δ * ps f j ∧ Q j u' := by
  obtain ⟨c, hc, n0, H⟩ := rate1 f hf τ δ hτ hδ
  obtain ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n1, HL⟩ := low_size f hf
  set M : ℕ := ⌈2 / c⌉₊ + 1 with hM
  have hM2 : 2 ≤ M * c := by
    have h1 : 2 / c ≤ M := (Nat.le_ceil _).trans (by rw [hM]; push_cast; linarith)
    exact (div_le_iff₀ hc).1 h1
  set Λ : ℕ := ⌈1 / δ ^ M⌉₊ + 1 with hΛ
  have hΛ1 : 1 ≤ δ ^ M * Λ := by
    have h1 : 1 / δ ^ M ≤ Λ := (Nat.le_ceil _).trans (by rw [hΛ]; push_cast; linarith)
    rw [div_le_iff₀ (by positivity)] at h1; linarith
  set J' : ℕ := J + n0 + n1 + ⌈c⌉₊ + 1 with hJ'
  refine ⟨Λ * J', fun i hi Q hQ u hu hQu => ?_⟩
  have hΛ0 : 0 < Λ := by omega
  set j1 : ℕ := i / Λ with hj1
  have hj1J : J' ≤ j1 := (Nat.le_div_iff_mul_le hΛ0).2 (by rw [mul_comm]; exact hi)
  have hj1i : j1 ≤ i := Nat.div_le_self _ _
  have hi0 : 0 < i := by omega
  have hi0' : (0 : ℝ) < i := by exact_mod_cast hi0
  have pspos : ∀ k, n1 ≤ k → 0 < ps f k := fun k hk => by rw [← ps_eq]; exact (HL k hk).p0
  have key : ∀ t, t ≤ i - j1 → (∃ j, J ≤ j ∧ j ≤ i ∧ ∃ u' : ℕ, (u' : ℝ) ≤ δ * ps f j ∧ Q j u') ∨
      ∃ u' : ℕ, Q (i - t) u' ∧ (u' : ℝ) ≤ (1 - τ) * ps f (i - t) ∧
        ((u' : ℝ) / ps f (i - t)) ^ M * i ≤ ((i - t : ℕ) : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      right
      refine ⟨u, hQu, hu, ?_⟩
      have h1 := pspos i (by omega)
      have h2 : (u : ℝ) / ps f i ≤ 1 := by
        rw [div_le_one h1]
        have := mul_le_mul_of_nonneg_right (by linarith : 1 - τ ≤ 1) h1.le
        linarith
      have h3 : ((u : ℝ) / ps f i) ^ M ≤ 1 := pow_le_one₀ (div_nonneg (Nat.cast_nonneg _) h1.le) h2
      have := mul_le_mul_of_nonneg_right h3 hi0'.le
      simpa using this
    | succ t ih =>
      intro ht
      rcases ih (by omega) with h | ⟨u1, a1, a2, a3⟩
      · exact Or.inl h
      obtain ⟨k, hk⟩ : ∃ k, i - t = k + 1 := ⟨i - t - 1, by omega⟩
      have hk' : i - (t + 1) = k := by omega
      rw [hk] at a1 a2 a3
      rw [hk']
      have hkJ : J' ≤ k := by omega
      by_cases hs : (u1 : ℝ) ≤ δ * ps f (k + 1)
      · exact Or.inl ⟨k + 1, by omega, by omega, u1, hs, a1⟩
      right
      obtain ⟨κ, b1, b2, b3⟩ := H k (by omega) u1 (le_of_not_ge hs) a2
      obtain ⟨u2, c1, c2⟩ := hQ k u1 κ (by omega) (by omega) a1 b1 b2
      have hL := HL k (by omega)
      set v : ℝ := ((k + 1 : ℕ) : ℝ) with hv
      have hv0 : 0 < v := by rw [hv]; positivity
      have e2 : (u2 : ℝ) = u1 - κ := by rw [← c1]; push_cast; ring
      rw [← e2] at b3
      have hr1 := hL.bl
      have hr0 := hL.r0
      have hrm := hL.rmul
      set r := rr (k + 1) (f + 3) k with hr
      rw [ps_eq] at hrm
      have hP1 : p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) = ps f (k + 1) := rfl
      rw [hP1] at hrm
      have q0 := pspos k (by omega)
      have q1 := pspos (k + 1) (by omega)
      have hcv : 0 < c / v := by positivity
      have hrlt : r ≤ 1 := by have : 0 < cb / v := by positivity
                              rw [← hv] at hr1; linarith
      have u0 : (0 : ℝ) ≤ u1 := Nat.cast_nonneg _
      have hcv1 : c / v ≤ 1 := by
        rw [div_le_one hv0]
        exact (Nat.le_ceil c).trans (by rw [hv]; exact_mod_cast (by omega : ⌈c⌉₊ ≤ k + 1))
      refine ⟨u2, c2, ?_, ?_⟩
      · have h1 : (r - c / v) * u1 ≤ r * u1 := mul_le_mul_of_nonneg_right (by linarith) u0
        have h2 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ r)
        have h3 : r * ((1 - τ) * ps f (k + 1)) = (1 - τ) * ps f k := by rw [← hrm]; ring
        linarith
      · have h1 : (u2 : ℝ) / ps f k ≤ (1 - c / v) * (u1 / ps f (k + 1)) := by
          rw [div_le_iff₀ q0, ← hrm]
          have e3 : (1 - c / v) * (u1 / ps f (k + 1)) * (r * ps f (k + 1)) = (r - r * (c / v)) * u1 := by
            field_simp
          rw [e3]
          refine b3.trans (mul_le_mul_of_nonneg_right ?_ u0)
          have := mul_le_mul_of_nonneg_right hrlt hcv.le
          linarith
        have h2 : ((u2 : ℝ) / ps f k) ^ M ≤ (1 - c / v) ^ M * (u1 / ps f (k + 1)) ^ M := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) q0.le) h1 M
        have h3 : (1 - c / v) ^ M ≤ 1 - 1 / v := by
          have := bern (c := c) (y := 1 / v) (M := M) hc.le (by positivity) (by
            rw [div_le_div_iff₀ hv0 (by norm_num)]
            have : (2 : ℝ) ≤ v := by rw [hv]; exact_mod_cast (by omega : 2 ≤ k + 1)
            linarith) (by rw [mul_one_div]; exact hcv1) hM2
          rwa [mul_one_div] at this
        have h4 : 0 ≤ (u1 / ps f (k + 1)) ^ M * i :=
          mul_nonneg (pow_nonneg (div_nonneg u0 q1.le) _) hi0'.le
        calc ((u2 : ℝ) / ps f k) ^ M * i ≤ (1 - c / v) ^ M * (u1 / ps f (k + 1)) ^ M * i :=
              mul_le_mul_of_nonneg_right h2 hi0'.le
          _ = (1 - c / v) ^ M * ((u1 / ps f (k + 1)) ^ M * i) := by ring
          _ ≤ (1 - 1 / v) * ((u1 / ps f (k + 1)) ^ M * i) := mul_le_mul_of_nonneg_right h3 h4
          _ ≤ (1 - 1 / v) * v := by
              refine mul_le_mul_of_nonneg_left a3 ?_
              have : 1 / v ≤ 1 := by rw [div_le_one hv0, hv]; exact_mod_cast (by omega : 1 ≤ k + 1)
              linarith
          _ = k := by rw [sub_mul, one_div_mul_cancel hv0.ne', hv]; push_cast; ring
  rcases key (i - j1) le_rfl with h | ⟨u1, a1, a2, a3⟩
  · exact h
  have e : i - (i - j1) = j1 := by omega
  rw [e] at a1 a2 a3
  refine ⟨j1, by omega, hj1i, u1, ?_, a1⟩
  have q0 := pspos j1 (by omega)
  have h1 : (j1 : ℝ) * Λ ≤ i := by exact_mod_cast Nat.div_mul_le_self i Λ
  have h2 : ((u1 : ℝ) / ps f j1) ^ M ≤ δ ^ M := by
    have h3 : ((u1 : ℝ) / ps f j1) ^ M * i ≤ δ ^ M * i := by
      refine a3.trans ?_
      have h4 := mul_le_mul_of_nonneg_left hΛ1 (Nat.cast_nonneg j1 : (0 : ℝ) ≤ j1)
      have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ ^ M)
      calc (j1 : ℝ) = j1 * 1 := (mul_one _).symm
        _ ≤ j1 * (δ ^ M * Λ) := h4
        _ = δ ^ M * (j1 * Λ) := by ring
        _ ≤ _ := h5
    exact le_of_mul_le_mul_right h3 hi0'
  have h6 : (u1 : ℝ) / ps f j1 ≤ δ :=
    le_of_pow_le_pow_left₀ (by omega : M ≠ 0) hδ.le h2
  exact (div_le_iff₀ q0).1 h6

/-- **From a small proportion to linear size.** -/
theorem evol2 (f : ℕ) (hf : 2 ≤ f) : ∃ δ : ℝ, 0 < δ ∧ ∀ c₅ : ℝ, 0 < c₅ → ∀ J : ℕ, ∃ I : ℕ, ∀ i ≥ I,
    ∀ Q : ℕ → ℕ → Prop, Rul f i J Q → ∀ u : ℕ, (u : ℝ) ≤ δ * ps f i → Q i u →
      ∃ j, J ≤ j ∧ j ≤ i ∧ ∃ u' : ℕ, (u' : ℝ) ≤ c₅ * j ∧ Q j u' := by
  set K : ℕ := 2 * (f + 2) with hK
  obtain ⟨δ0, hδ0, H⟩ := rate2 f hf K (by rw [hK]; positivity)
  obtain ⟨cb, CB, cP, CP, C, hcb, hCB, hcP, hCP, hC, n1, HL⟩ := low_size f hf
  refine ⟨min δ0 1, by positivity, fun c5 hc5 J => ?_⟩
  obtain ⟨n0, H⟩ := H c5 hc5
  set J' : ℕ := J + n0 + n1 + ⌈CP / c5⌉₊ + K + 1 with hJ'
  refine ⟨J' * J', fun i hi Q hQ u hu hQu => ?_⟩
  set j1 : ℕ := Nat.sqrt i with hj1
  have hj1J : J' ≤ j1 := Nat.le_sqrt.2 hi
  have hj1i : j1 ≤ i := Nat.sqrt_le_self i
  have hi0 : 0 < i := by omega
  have hi0' : (0 : ℝ) < i := by exact_mod_cast hi0
  have pspos : ∀ k, n1 ≤ k → 0 < ps f k := fun k hk => by rw [← ps_eq]; exact (HL k hk).p0
  have key : ∀ t, t ≤ i - j1 → (∃ j, J ≤ j ∧ j ≤ i ∧ ∃ u' : ℕ, (u' : ℝ) ≤ c5 * j ∧ Q j u') ∨
      ∃ u' : ℕ, Q (i - t) u' ∧ (u' : ℝ) ≤ min δ0 1 * ps f (i - t) ∧
        (u' : ℝ) * (i : ℝ) ^ K ≤ CP * (i : ℝ) ^ (f + 2) * ((i - t : ℕ) : ℝ) ^ K := by
    intro t
    induction t with
    | zero =>
      intro _
      right
      refine ⟨u, hQu, hu, ?_⟩
      have h1 := pspos i (by omega)
      have h2 : ps f i ≤ CP * (i : ℝ) ^ (f + 2) := by
        obtain ⟨k, hk⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        rw [hk]; exact (HL k (by omega)).hi
      have h3 : (u : ℝ) ≤ CP * (i : ℝ) ^ (f + 2) := by
        have := mul_le_mul_of_nonneg_right (min_le_right δ0 1) h1.le
        linarith
      simpa using mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (i : ℝ) ^ K)
    | succ t ih =>
      intro ht
      rcases ih (by omega) with h | ⟨u1, a1, a2, a3⟩
      · exact Or.inl h
      obtain ⟨k, hk⟩ : ∃ k, i - t = k + 1 := ⟨i - t - 1, by omega⟩
      have hk' : i - (t + 1) = k := by omega
      rw [hk] at a1 a2 a3
      rw [hk']
      have hkJ : J' ≤ k := by omega
      by_cases hs : (u1 : ℝ) ≤ c5 * ((k + 1 : ℕ) : ℝ)
      · exact Or.inl ⟨k + 1, by omega, by omega, u1, hs, a1⟩
      right
      have q0 := pspos k (by omega)
      have q1 := pspos (k + 1) (by omega)
      have a2' : (u1 : ℝ) ≤ δ0 * ps f (k + 1) := a2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) q1.le)
      obtain ⟨κ, b1, b2, b3, b4⟩ := H k (by omega) u1 (le_of_not_ge hs) a2'
      obtain ⟨u2, c1, c2⟩ := hQ k u1 κ (by omega) (by omega) a1 b1 b2
      have hL := HL k (by omega)
      set v : ℝ := ((k + 1 : ℕ) : ℝ) with hv
      have hv0 : 0 < v := by rw [hv]; positivity
      have e2 : (u2 : ℝ) = u1 - κ := by rw [← c1]; push_cast; ring
      rw [← e2] at b3 b4
      have hr0 := hL.r0
      have hrm := hL.rmul
      set r := rr (k + 1) (f + 3) k with hr
      rw [ps_eq] at hrm
      have hP1 : p (k + 1) (f + 3) ((k + 1 : ℕ) : ℤ) = ps f (k + 1) := rfl
      rw [hP1] at hrm
      have u0 : (0 : ℝ) ≤ u1 := Nat.cast_nonneg _
      refine ⟨u2, c2, ?_, ?_⟩
      · have h2 := mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ r)
        have h3 : r * (min δ0 1 * ps f (k + 1)) = min δ0 1 * ps f k := by rw [← hrm]; ring
        linarith
      · have h1 : 1 - (K : ℝ) / v ≤ ((k : ℝ) / v) ^ K := by
          have h2 := one_add_mul_le_pow (a := -(1 / v)) (by
            have : 1 / v ≤ 1 := by rw [div_le_one hv0, hv]; exact_mod_cast (by omega : 1 ≤ k + 1)
            linarith) K
          have e3 : 1 + -(1 / v) = (k : ℝ) / v := by
            rw [eq_div_iff hv0.ne', add_mul, neg_mul, one_div_mul_cancel hv0.ne', hv]; push_cast; ring
          rw [e3] at h2
          have e4 : 1 + (K : ℝ) * -(1 / v) = 1 - K / v := by ring
          rwa [e4] at h2
        have h2 : (u2 : ℝ) ≤ ((k : ℝ) / v) ^ K * u1 := b3.trans (mul_le_mul_of_nonneg_right h1 u0)
        calc (u2 : ℝ) * (i : ℝ) ^ K ≤ ((k : ℝ) / v) ^ K * u1 * (i : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = ((k : ℝ) / v) ^ K * (u1 * (i : ℝ) ^ K) := by ring
          _ ≤ ((k : ℝ) / v) ^ K * (CP * (i : ℝ) ^ (f + 2) * v ^ K) :=
              mul_le_mul_of_nonneg_left a3 (by positivity)
          _ = CP * (i : ℝ) ^ (f + 2) * (k : ℝ) ^ K := by rw [div_pow]; field_simp
  rcases key (i - j1) le_rfl with h | ⟨u1, a1, a2, a3⟩
  · exact h
  have e : i - (i - j1) = j1 := by omega
  rw [e] at a1 a2 a3
  refine ⟨j1, by omega, hj1i, u1, ?_, a1⟩
  have h1 : ((j1 : ℝ)) ^ K ≤ (i : ℝ) ^ (f + 2) := by
    rw [hK, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : j1 ^ 2 ≤ i := Nat.sqrt_le' i
    exact_mod_cast this
  have h2 : (u1 : ℝ) * (i : ℝ) ^ K ≤ CP * (i : ℝ) ^ K := by
    calc _ ≤ CP * (i : ℝ) ^ (f + 2) * (j1 : ℝ) ^ K := a3
      _ ≤ CP * (i : ℝ) ^ (f + 2) * (i : ℝ) ^ (f + 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = CP * (i : ℝ) ^ K := by rw [hK, two_mul, pow_add]; ring
  have h3 : (u1 : ℝ) ≤ CP := le_of_mul_le_mul_right h2 (by positivity)
  have h4 : CP / c5 ≤ j1 := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈CP / c5⌉₊ ≤ j1))
  rw [div_le_iff₀ hc5] at h4
  linarith

/-- **From linear size to nothing.** -/
theorem evol3 (f : ℕ) (hf : 2 ≤ f) : ∃ c₅ : ℝ, 0 < c₅ ∧ ∃ J₀ : ℕ, ∀ J ≥ J₀, ∃ I : ℕ, ∀ i ≥ I,
    ∀ Q : ℕ → ℕ → Prop, Rul f i J Q → ∀ u : ℕ, (u : ℝ) ≤ c₅ * i → Q i u → ∃ j, J < j ∧ j ≤ i ∧ Q j 0 := by
  obtain ⟨c, hc, k0, H⟩ := rate3 f hf
  refine ⟨min (c / 2) (1 / 8), by positivity, k0, fun J hJ => ⟨4 * J + 20, fun i hi Q hQ u hu hQu => ?_⟩⟩
  have key : ∀ u j : ℕ, J + 2 * u + 2 ≤ j → j ≤ i → (u : ℝ) ≤ c * ((j - 2 * u - 2 : ℕ) : ℝ) → Q j u →
      ∃ j, J < j ∧ j ≤ i ∧ Q j 0 := by
    intro u
    induction u with
    | zero => intro j h1 h2 _ h; exact ⟨j, by omega, h2, h⟩
    | succ u ih =>
      intro j h1 h2 h3 h
      have one : ∀ k : ℕ, J ≤ k → j ≤ k + 2 → k + 1 ≤ i → ¬ (f + 3) ∣ k → Q (k + 1) (u + 1) → Q k u := by
        intro k a1 a2 a3 a4 a5
        have h4 : ((u + 1 : ℕ) : ℝ) ≤ c * ((k + 1 : ℕ) : ℝ) :=
          h3.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : j - 2 * (u + 1) - 2 ≤ k + 1)) hc.le)
        obtain ⟨-, b2, b3⟩ := H k (by omega) (u + 1) h4
        obtain ⟨u', c1, c2⟩ := hQ k (u + 1) 1 a1 a3 a5 (b2 a4 (by omega)) b3
        have : u' = u := by omega
        rwa [this] at c2
      have h5 : ∀ j', j ≤ j' + 2 → (u : ℝ) ≤ c * ((j' - 2 * u - 2 : ℕ) : ℝ) := by
        intro j' hj'
        have e1 : ((u : ℝ)) ≤ ((u + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact (e1.trans h3).trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast (by omega : j - 2 * (u + 1) - 2 ≤ j' - 2 * u - 2)) hc.le)
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      by_cases hdv : (f + 3) ∣ (k + 1)
      · have hdv' : ¬ (f + 3) ∣ k := fun h => by
          have h6 := (Nat.dvd_add_right h).1 hdv
          have := Nat.le_of_dvd one_pos h6
          omega
        have h4 : ((u + 1 : ℕ) : ℝ) ≤ c * ((k + 1 + 1 : ℕ) : ℝ) :=
          h3.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : k + 2 - 2 * (u + 1) - 2 ≤ k + 1 + 1)) hc.le)
        obtain ⟨b1, -, b3⟩ := H (k + 1) (by omega) (u + 1) h4
        obtain ⟨u', c1, c2⟩ := hQ (k + 1) (u + 1) 0 (by omega) (by omega) h b1 (by omega)
        have : u' = u + 1 := by omega
        rw [this] at c2
        exact ih k (by omega) (by omega) (h5 k (by omega)) (one k (by omega) (by omega) (by omega) hdv' c2)
      · exact ih (k + 1) (by omega) (by omega) (h5 (k + 1) (by omega))
          (one (k + 1) (by omega) (by omega) (by omega) hdv h)
  have h1 : (u : ℝ) ≤ 1 / 8 * i := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))
  have h2 : 8 * u ≤ i := by
    have : 8 * (u : ℝ) ≤ i := by linarith
    exact_mod_cast this
  refine key u i (by omega) le_rfl ?_ hQu
  have h3 : (i : ℝ) ≤ 2 * ((i - 2 * u - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ 2 * (i - 2 * u - 2))
  have h4 : (u : ℝ) ≤ c / 2 * i := hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ c / 2)
  linarith

/-- **The rigid part disappears.** -/
theorem grow_all (f : ℕ) (hf : 2 ≤ f) (τ : ℝ) (hτ : 0 < τ) : ∃ I : ℕ, ∀ i ≥ I, ∀ n ≥ i,
    ∀ (U : Finset (Sl n (f + 3) i)) (ρ : Equiv.Perm (Sl n (f + 3) i)), (#U : ℝ) ≤ (1 - τ) * ps f i →
      FlxS (f + 3) n i U ρ → ∃ k, 2 * k ≤ (f + 3) * n ∧ St (f + 3) n k (Equiv.refl _) := by
  classical
  obtain ⟨i0, hSP⟩ := sp_up f hf
  obtain ⟨c5, hc5, J0, H3⟩ := evol3 f hf
  obtain ⟨c, hc, k0, HR⟩ := rate3 f hf
  obtain ⟨I3, H3⟩ := H3 (J0 + i0 + k0) (by omega)
  obtain ⟨δ, hδ, H2⟩ := evol2 f hf
  obtain ⟨I2, H2⟩ := H2 c5 hc5 (I3 + J0 + i0 + k0)
  obtain ⟨I1, H1⟩ := evol1 f hf τ δ hτ hδ (I2 + I3 + J0 + i0 + k0)
  refine ⟨I1 + 1, fun i hi n hn U ρ hU h => ?_⟩
  let Q : ℕ → ℕ → Prop := fun k u => ∃ (U : Finset (Sl n (f + 3) k)) (ρ : Equiv.Perm (Sl n (f + 3) k)),
    #U = u ∧ FlxS (f + 3) n k U ρ
  have hrul : ∀ i' ≤ i, ∀ J ≥ i0, Rul f i' J Q := by
    rintro i' hi' J hJ k u κ hk hki ⟨U, ρ, rfl, hF⟩ hG hD
    have e1 : ∀ j : ℕ, j ≤ k + 1 → srt n (f + 3) (j : ℤ) = srt (k + 1) (f + 3) (j : ℤ) := fun j hj =>
      srt_eq (by omega) hj
    obtain ⟨U', ρ', a1, a2⟩ := grow_step (by nlinarith) (hSP n k (by omega) (by omega) (by nlinarith)) hF
      (gr_congr le_rfl (by omega) hG) (by rw [e1 k (by omega), e1 (k + 1) le_rfl]; exact hD)
    exact ⟨_, a1, U', ρ', rfl, fun π h1 _ => a2 π h1⟩
  obtain ⟨j1, a1, a2, u1, a3, a4⟩ := H1 i (by omega) Q (hrul i le_rfl _ (by omega)) #U hU ⟨U, ρ, rfl, h⟩
  obtain ⟨j2, b1, b2, u2, b3, b4⟩ := H2 j1 (by omega) Q (hrul j1 a2 _ (by omega)) u1 a3 a4
  obtain ⟨j3, c1, c2, c3⟩ := H3 j2 (by omega) Q (hrul j2 (b2.trans a2) _ (by omega)) u2 b3 b4
  obtain ⟨k, rfl⟩ : ∃ k, j3 = k + 1 := ⟨j3 - 1, by omega⟩
  obtain ⟨U3, ρ3, d1, d2⟩ := c3
  obtain ⟨e1, -, e3⟩ := HR k (by omega) 0 (by push_cast; positivity)
  have e4 : ∀ j : ℕ, j ≤ k + 1 → srt n (f + 3) (j : ℤ) = srt (k + 1) (f + 3) (j : ℤ) := fun j hj =>
    srt_eq (by omega) hj
  obtain ⟨U', ρ', g1, g2⟩ := grow_step (κ := 0) (by nlinarith) (hSP n k (by omega) (by omega) (by nlinarith)) d2
    (by rw [d1]; exact gr_congr le_rfl (by omega) e1) (by rw [e4 k (by omega), e4 (k + 1) le_rfl]; omega)
  have hU' : U' = ∅ := card_eq_zero.1 (by omega)
  refine ⟨k, by nlinarith, g2 _ fun u hu => ?_⟩
  rw [hU'] at hu
  exact absurd hu (notMem_empty _)

end StanleyLmn
