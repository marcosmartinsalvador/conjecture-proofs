import conjectures.stanley_lmn_scd.CubeNmp

/-!
# Lower bounds for the transport weights `al` and `be` in the middle region
-/

namespace StanleyLmn

open Finset

theorem sum_lower {v : ℕ} {I : Finset ℕ} {T : ℕ → ℝ} {x y K : ℝ} (hx : 0 ≤ x) (hy : y ≤ v)
    (hK : 0 ≤ K) (h0 : ∀ j ∈ I, 0 ≤ T j) (h : ∀ j : ℕ, x ≤ j → (j : ℝ) ≤ y → j ∈ I ∧ K ≤ T j) :
    (y - x - 1) * K ≤ ∑ j ∈ I, T j := by
  have hJ := card_int (v := v) hx hy
  set J := (range (v + 1)).filter fun j : ℕ => x ≤ j ∧ (j : ℝ) ≤ y with hJdef
  calc (y - x - 1) * K ≤ (#J : ℝ) * K := mul_le_mul_of_nonneg_right hJ hK
    _ = ∑ j ∈ J, K := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ J, T j := sum_le_sum fun j hj => by
        rw [hJdef, mem_filter] at hj; exact (h j hj.2.1 hj.2.2).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun j hj => by
        rw [hJdef, mem_filter] at hj; exact (h j hj.2.1 hj.2.2).1) fun j hj _ => h0 j hj

/-- The region in which the weights are controlled. -/
def Mid (f : ℕ) (ε : ℝ) (v : ℕ) (k : ℤ) (j : ℕ) : Prop :=
  ε * v ≤ j ∧ (j : ℝ) ≤ (1 - ε) * v ∧ ε * v ≤ (k : ℝ) - j ∧ (k : ℝ) - j ≤ (f + 1 - ε) * v

theorem al_lower_zero (ε : ℝ) (hε : 0 < ε) : ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ (k : ℤ) (j : ℕ),
    Mid 0 ε v k j → c * (v : ℝ) ^ 1 ≤ al v 1 k j := by
  refine ⟨ε / 4, by positivity, ⌈8 / ε⌉₊, fun v hv k j ⟨h1, h2, h3, h4⟩ => ?_⟩
  have hv2 : 8 / ε ≤ v := Nat.ceil_le.1 hv
  have hv3 : 8 ≤ ε * v := by rw [div_le_iff₀ hε] at hv2; linarith
  have hvn : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  push_cast at h4
  unfold al
  have n1 : 0 ≤ ∑ a ∈ Ico j (v + 1), Q v 1 (k - a) := sum_nonneg fun _ _ => Q_nonneg _ _ _
  have n2 : 0 ≤ ∑ a ∈ range j, Q v 1 (k - a) := sum_nonneg fun _ _ => Q_nonneg _ _ _
  rcases le_or_gt (k + 1) v with hk | hk
  · have h5 : Q v 1 (k + 1) = 1 := by
      rw [Q_one, ite_eq_left]
      refine ⟨?_, hk⟩
      have : (0 : ℝ) ≤ k := by linarith
      have : (0 : ℤ) ≤ k := by exact_mod_cast this
      omega
    have h6 := sum_lower (v := v) (I := Ico j (v + 1)) (T := fun a : ℕ => Q v 1 (k - a)) (x := j)
      (y := j + ε / 2 * v) (K := 1) (Nat.cast_nonneg j) (by nlinarith) zero_le_one
      (fun _ _ => Q_nonneg _ _ _) (fun a ha1 ha2 => by
        have a1 : j ≤ a := by exact_mod_cast ha1
        have a2 : (a : ℝ) ≤ v := by nlinarith
        have a3 : a ≤ v := by exact_mod_cast a2
        refine ⟨by rw [mem_Ico]; omega, ?_⟩
        have a4 : (0 : ℝ) ≤ (k : ℝ) - a := by linarith
        have a5 : (0 : ℤ) ≤ k - a := by exact_mod_cast a4
        rw [Q_one, ite_eq_left ⟨a5, by omega⟩])
    rw [h5, one_mul, pow_one]
    have := mul_nonneg (Q_nonneg v 1 (k - v)) n2
    linarith
  · have h5 : Q v 1 (k - v) = 1 := by
      rw [Q_one, ite_eq_left]
      refine ⟨by omega, ?_⟩
      have : (k : ℝ) - v ≤ v := by nlinarith
      exact_mod_cast this
    have h6 := sum_lower (v := v) (I := range j) (T := fun a : ℕ => Q v 1 (k - a))
      (x := j - ε / 2 * v) (y := j - 1) (K := 1) (by linarith) (by nlinarith) zero_le_one
      (fun _ _ => Q_nonneg _ _ _) (fun a ha1 ha2 => by
        have a1 : (a : ℝ) + 1 ≤ j := by linarith
        have a2 : a + 1 ≤ j := by exact_mod_cast a1
        refine ⟨by rw [mem_range]; omega, ?_⟩
        have a4 : (0 : ℝ) ≤ (k : ℝ) - a := by linarith
        have a5 : (0 : ℤ) ≤ k - a := by exact_mod_cast a4
        have a6 : (k : ℝ) - a ≤ v := by nlinarith
        have a7 : k - a ≤ (v : ℤ) := by exact_mod_cast a6
        rw [Q_one, ite_eq_left ⟨a5, a7⟩])
    rw [h5, one_mul, pow_one]
    have := mul_nonneg (Q_nonneg v 1 (k + 1)) n1
    linarith

theorem al_lower_succ (f : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ (k : ℤ) (j : ℕ),
    Mid (f + 1) ε v k j → c * (v : ℝ) ^ (2 * (f + 1) + 1) ≤ al v (f + 2) k j := by
  obtain ⟨c, hc, v₀, h⟩ := Q_mid (f + 1) (ε / 4) (by positivity)
  refine ⟨ε / 4 * (c * c), by positivity, max v₀ ⌈8 / ε⌉₊, fun v hv k j ⟨h1, h2, h3, h4⟩ => ?_⟩
  have hv0 : v₀ ≤ v := le_trans (le_max_left _ _) hv
  have hv2 : 8 / ε ≤ v := Nat.ceil_le.1 (le_trans (le_max_right _ _) hv)
  have hv3 : 8 ≤ ε * v := by rw [div_le_iff₀ hε] at hv2; linarith
  have hvn : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hfv : (0 : ℝ) ≤ f * v := by positivity
  have hvpos : (0 : ℝ) < v := by
    rcases hvn.eq_or_lt with h0 | h0
    · rw [← h0] at hv3; linarith
    · exact h0
  have hε1 : ε * v ≤ v / 2 := by linarith
  push_cast at h4
  have h2' : (j : ℝ) ≤ v - ε * v := by linarith
  have h4' : (k : ℝ) - j ≤ f * v + 2 * v - ε * v := by linarith
  have hq : ∀ s : ℤ, ε / 4 * v ≤ s → (s : ℝ) ≤ f * v + 2 * v - ε / 4 * v →
      c * (v : ℝ) ^ (f + 1) ≤ Q v (f + 2) s := by
    intro s s1 s2
    exact h v hv0 s s1 (by push_cast; linarith)
  have hK : 0 ≤ c * (v : ℝ) ^ (f + 1) := by positivity
  unfold al
  have n1 : 0 ≤ ∑ a ∈ Ico j (v + 1), Q v (f + 2) (k - a) := sum_nonneg fun _ _ => Q_nonneg _ _ _
  have n2 : 0 ≤ ∑ a ∈ range j, Q v (f + 2) (k - a) := sum_nonneg fun _ _ => Q_nonneg _ _ _
  have fin : ∀ X Y : ℝ, c * (v : ℝ) ^ (f + 1) ≤ X → ε / 4 * v * (c * (v : ℝ) ^ (f + 1)) ≤ Y →
      ε / 4 * (c * c) * (v : ℝ) ^ (2 * (f + 1) + 1) ≤ X * Y := by
    intro X Y hX hY
    calc ε / 4 * (c * c) * (v : ℝ) ^ (2 * (f + 1) + 1)
        = (c * (v : ℝ) ^ (f + 1)) * (ε / 4 * v * (c * (v : ℝ) ^ (f + 1))) := by ring
      _ ≤ X * Y := mul_le_mul hX hY (by positivity) (hK.trans hX)
  rcases le_or_gt ((k : ℝ) + 1) (f * v + 2 * v - ε / 4 * v) with hk | hk
  · have h5 := hq (k + 1) (by push_cast; linarith) (by push_cast; linarith)
    have h6 := sum_lower (v := v) (I := Ico j (v + 1)) (T := fun a : ℕ => Q v (f + 2) (k - a))
      (x := j) (y := j + ε / 2 * v) (Nat.cast_nonneg j) (by linarith) hK
      (fun _ _ => Q_nonneg _ _ _) (fun a ha1 ha2 => by
        have a1 : j ≤ a := by exact_mod_cast ha1
        have a2 : (a : ℝ) ≤ v := by linarith
        have a3 : a ≤ v := by exact_mod_cast a2
        exact ⟨by rw [mem_Ico]; omega, hq _ (by push_cast; linarith) (by push_cast; linarith)⟩)
    have h7 := fin _ _ h5 (le_trans (mul_le_mul_of_nonneg_right (by linarith) hK) h6)
    have := mul_nonneg (Q_nonneg v (f + 2) (k - v)) n2
    linarith
  · have h5 := hq (k - v) (by push_cast; linarith) (by push_cast; linarith)
    have h6 := sum_lower (v := v) (I := range j) (T := fun a : ℕ => Q v (f + 2) (k - a))
      (x := j - ε / 2 * v) (y := j - 1) (by linarith) (by linarith) hK
      (fun _ _ => Q_nonneg _ _ _) (fun a ha1 ha2 => by
        have a1 : (a : ℝ) + 1 ≤ j := by linarith
        have a2 : a + 1 ≤ j := by exact_mod_cast a1
        exact ⟨by rw [mem_range]; omega, hq _ (by push_cast; linarith) (by push_cast; linarith)⟩)
    have h7 := fin _ _ h5 (le_trans (mul_le_mul_of_nonneg_right (by linarith) hK) h6)
    have := mul_nonneg (Q_nonneg v (f + 2) (k + 1)) n1
    linarith

theorem al_lower (f : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ (k : ℤ) (j : ℕ),
    Mid f ε v k j → c * (v : ℝ) ^ (2 * f + 1) ≤ al v (f + 1) k j := by
  rcases f with _ | f
  · exact al_lower_zero ε hε
  · exact al_lower_succ f ε hε

theorem be_lower_zero (ε : ℝ) (hε : 0 < ε) : ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ (k : ℤ) (j : ℕ),
    Mid 0 ε v k j → c * (v : ℝ) ^ 1 ≤ be v 1 k j := by
  refine ⟨ε / 4, by positivity, ⌈4 / ε⌉₊, fun v hv k j ⟨h1, h2, h3, h4⟩ => ?_⟩
  have hv2 : 4 / ε ≤ v := Nat.ceil_le.1 hv
  have hv3 : 4 ≤ ε * v := by rw [div_le_iff₀ hε] at hv2; linarith
  have hvn : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  push_cast at h4
  have hjv : (j : ℝ) + 1 ≤ v := by linarith
  have hjv' : j + 1 ≤ v := by exact_mod_cast hjv
  have hk0 : (0 : ℝ) ≤ (k : ℝ) - j := by linarith
  have hk0' : (0 : ℤ) ≤ k - j := by exact_mod_cast hk0
  have hkv : (k : ℝ) - j ≤ v := by linarith
  have hkv' : k - j ≤ (v : ℤ) := by exact_mod_cast hkv
  rw [pow_one]
  rcases le_or_gt (k + 1) v with hk | hk
  · -- use `b = k + 1`
    obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = k + 1 := ⟨(k + 1).toNat, by omega⟩
    have h5 : ∀ a ∈ range (j + 1), (1 : ℝ) ≤ ∑ b ∈ Ico (j + 1) (v + 1),
        (Q v 1 (k - a) * Q v 1 (k + 1 - b) - Q v 1 (k + 1 - a) * Q v 1 (k - b)) := by
      intro a ha
      rw [mem_range] at ha
      refine le_trans ?_ (single_le_sum (f := fun b : ℕ => Q v 1 (k - a) * Q v 1 (k + 1 - b)
        - Q v 1 (k + 1 - a) * Q v 1 (k - b)) (fun b hb => be_term_nonneg v 1 k (by
          rw [mem_Ico] at hb; omega)) (mem_Ico.2 (by omega : j + 1 ≤ b ∧ b < v + 1)))
      show (1 : ℝ) ≤ _
      rw [Q_one, Q_one, Q_one v (k - b), ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
      norm_num
    have h6 := sum_le_sum h5
    rw [sum_const, card_range, nsmul_eq_mul, mul_one] at h6
    push_cast at h6
    unfold be
    linarith
  · -- use `a = k - v`
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = k - v := ⟨(k - v).toNat, by omega⟩
    have h5 : ∑ b ∈ Ico (j + 1) (v + 1),
        (Q v 1 (k - a) * Q v 1 (k + 1 - b) - Q v 1 (k + 1 - a) * Q v 1 (k - b)) ≤ be v 1 k j := by
      unfold be
      exact single_le_sum (f := fun a : ℕ => ∑ b ∈ Ico (j + 1) (v + 1),
        (Q v 1 (k - a) * Q v 1 (k + 1 - b) - Q v 1 (k + 1 - a) * Q v 1 (k - b)))
        (fun a ha => sum_nonneg fun b hb => be_term_nonneg v 1 k (by
          rw [mem_range] at ha; rw [mem_Ico] at hb; omega)) (mem_range.2 (by omega))
    have h6 : ∀ b ∈ Ico (j + 1) (v + 1), (1 : ℝ) ≤
        (Q v 1 (k - a) * Q v 1 (k + 1 - b) - Q v 1 (k + 1 - a) * Q v 1 (k - b)) := by
      intro b hb
      rw [mem_Ico] at hb
      rw [Q_one, Q_one, Q_one v (k + 1 - a), ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega)]
      norm_num
    have h7 := sum_le_sum h6
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)] at h7
    push_cast at h7
    linarith

theorem be_lower_succ (f : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ (k : ℤ) (j : ℕ),
    Mid (f + 1) ε v k j → c * (v : ℝ) ^ (2 * (f + 1) + 1) ≤ be v (f + 2) k j := by
  obtain ⟨c, hc, v₀, h⟩ := strictLC2 f (ε / 4) (by positivity)
  refine ⟨ε / 8 * (ε / 8 * (c * (ε / 4))), by positivity, max v₀ ⌈16 / ε⌉₊,
    fun v hv k j ⟨h1, h2, h3, h4⟩ => ?_⟩
  have hv0 : v₀ ≤ v := le_trans (le_max_left _ _) hv
  have hv2 : 16 / ε ≤ v := Nat.ceil_le.1 (le_trans (le_max_right _ _) hv)
  have hv3 : 16 ≤ ε * v := by rw [div_le_iff₀ hε] at hv2; linarith
  have hvn : (0 : ℝ) ≤ v := Nat.cast_nonneg v
  have hfv : (0 : ℝ) ≤ f * v := by positivity
  push_cast at h4
  have h2' : (j : ℝ) ≤ v - ε * v := by linarith
  have h4' : (k : ℝ) - j ≤ f * v + 2 * v - ε * v := by linarith
  have hK : 0 ≤ c * (ε / 4 * v) * (v : ℝ) ^ (2 * f) := by positivity
  have inner : ∀ a : ℕ, (j : ℝ) - ε / 2 * v ≤ a → (a : ℝ) ≤ j - ε / 4 * v →
      ε / 8 * v * (c * (ε / 4 * v) * (v : ℝ) ^ (2 * f)) ≤ ∑ b ∈ Ico (j + 1) (v + 1),
        (Q v (f + 2) (k - a) * Q v (f + 2) (k + 1 - b)
          - Q v (f + 2) (k + 1 - a) * Q v (f + 2) (k - b)) := by
    intro a a1 a2
    have a3 : (a : ℝ) ≤ j := by linarith
    have a4 : a ≤ j := by exact_mod_cast a3
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hK) (sum_lower (v := v) (x := j + 1)
      (y := j + ε / 4 * v) (by positivity) (by linarith) hK
      (fun b hb => be_term_nonneg v _ k (by rw [mem_Ico] at hb; omega)) (fun b hb1 hb2 => ?_))
    · linarith
    · have b1 : j + 1 ≤ b := by exact_mod_cast hb1
      have b2 : (b : ℝ) ≤ v := by linarith
      have b3 : b ≤ v := by exact_mod_cast b2
      refine ⟨by rw [mem_Ico]; omega, ?_⟩
      have h5 := h v hv0 (k + 1 - b) (k - a) (by omega) (by push_cast; linarith)
        (by push_cast; linarith)
      have e1 : k + 1 - (b : ℤ) - 1 = k - b := by ring
      have e2 : k - (a : ℤ) + 1 = k + 1 - a := by ring
      rw [e1, e2] at h5
      have h6 : c * (ε / 4 * v) * (v : ℝ) ^ (2 * f)
          ≤ c * (((k - a : ℤ) : ℝ) + 1 - ((k + 1 - b : ℤ) : ℝ)) * (v : ℝ) ^ (2 * f) := by
        push_cast; gcongr; linarith
      linarith
  have hK2 : 0 ≤ ε / 8 * v * (c * (ε / 4 * v) * (v : ℝ) ^ (2 * f)) := by positivity
  calc ε / 8 * (ε / 8 * (c * (ε / 4))) * (v : ℝ) ^ (2 * (f + 1) + 1)
      = (ε / 8 * v) * (ε / 8 * v * (c * (ε / 4 * v) * (v : ℝ) ^ (2 * f))) := by ring
    _ ≤ ((j - ε / 4 * v) - (j - ε / 2 * v) - 1) * (ε / 8 * v * (c * (ε / 4 * v) * (v : ℝ) ^ (2 * f))) :=
        mul_le_mul_of_nonneg_right (by linarith) hK2
    _ ≤ _ := by
        unfold be
        refine sum_lower (v := v) (by linarith) (by linarith) hK2
          (fun a ha => sum_nonneg fun b hb => be_term_nonneg v _ k (by
            rw [mem_range] at ha; rw [mem_Ico] at hb; omega)) (fun a ha1 ha2 => ?_)
        have a3 : (a : ℝ) ≤ j := by linarith
        have a4 : a ≤ j := by exact_mod_cast a3
        exact ⟨by rw [mem_range]; omega, inner a ha1 ha2⟩

theorem be_lower (f : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ (k : ℤ) (j : ℕ),
    Mid f ε v k j → c * (v : ℝ) ^ (2 * f + 1) ≤ be v (f + 1) k j := by
  rcases f with _ | f
  · exact be_lower_zero ε hε
  · exact be_lower_succ f ε hε

end StanleyLmn
