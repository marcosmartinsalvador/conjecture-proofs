import conjectures.stanley_lmn_scd.BoxGain
import conjectures.stanley_lmn_scd.Ratio
import conjectures.stanley_lmn_scd.NmpS

/-!
# The part of a set below the threshold
-/

namespace StanleyLmn

open Finset

theorem srt_mono {q v v' : ℕ} (h : v ≤ v') (k : ℤ) : srt v q k ⊆ srt v' q k := by
  intro w hw
  obtain ⟨h1, h2⟩ := mem_srt.1 hw
  exact mem_srt.2 ⟨fun a => (h1 a).trans h, h2⟩

theorem srt_free {q v : ℕ} (k : ℕ) : srt v q (k : ℤ) ⊆ srt (k + 1) q (k : ℤ) := by
  intro w hw
  obtain ⟨h1, h2, h3⟩ := mem_srt.1 hw
  refine mem_srt.2 ⟨fun a => ?_, h2, h3⟩
  have h4 : ∑ a, w a = k := by exact_mod_cast h2
  have := single_le_sum (fun i _ => Nat.zero_le (w i)) (mem_univ a)
  omega

/-- large sets in fewer rows grow faster than the whole -/
theorem large_box (e g : ℕ) (c1 : ℝ) (hc1 : 0 < c1) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ κ : ℝ, 0 < κ ∧
    ∀ δ : ℝ, 0 < δ → ∀ J : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v ≤ n, (1 - κ) * n ≤ v → ∀ k k'' : ℤ,
    k'' ≤ k → (k : ℝ) ≤ k'' + κ * n → (k'' : ℝ) ≤ (e + 2) * n → c1 * n ≤ k →
    ∀ A ⊆ srt v (e + 3) k, δ * (n : ℝ) ^ (e + 2) ≤ #A →
      (n * gg n (e + 3 + (g + 1)) (k'' + (g + 1) * n) + ρ) * #A + J
        ≤ n * ((#(upS v (e + 3) k A) : ℝ) - #A) := by
  set ε : ℝ := min (c1 / 2) (1 / 4) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ c1 / 2 := min_le_left _ _
  have hε2 : ε ≤ 1 / 4 := min_le_right _ _
  obtain ⟨ρ, hρ, κ1, hκ1, n1, H1⟩ := ratio_cmp e g ε hε0
  obtain ⟨C, hC, v0, H2⟩ := nmpS e ε hε0
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  set κ : ℝ := min κ1 (min (c1 / 2) (1 / (4 * (e + 4)))) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκa : κ ≤ κ1 := min_le_left _ _
  have hκb : κ ≤ c1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκc : κ * (4 * (e + 4)) ≤ 1 := by
    have : κ ≤ 1 / (4 * (e + 4)) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hκd : κ ≤ 1 / 2 := by nlinarith
  refine ⟨ρ / 2, by positivity, κ, hκ0, fun δ hδ J => ?_⟩
  refine ⟨max (max n1 (2 * v0)) (max 1 ⌈(C + |J|) * 2 / (ρ * δ)⌉₊), ?_⟩
  intro n hn v hvn hv k k'' hk1 hk2 hk3 hk4 A hA hAδ
  have m1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have m2 : 2 * v0 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have m3 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have m4 : (C + |J|) * 2 / (ρ * δ) ≤ n :=
    Nat.ceil_le.1 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast m3
  have hvnR : (v : ℝ) ≤ n := by exact_mod_cast hvn
  have hv2 : (n : ℝ) ≤ 2 * v := by nlinarith
  have hv0 : v0 ≤ v := by
    have h : ((2 * v0 : ℕ) : ℝ) ≤ n := by exact_mod_cast m2
    have h' : (v0 : ℝ) ≤ v := by push_cast at h; linarith
    exact_mod_cast h'
  have t1 : ε * n ≤ c1 / 2 * n := mul_le_mul_of_nonneg_right hε1 (by linarith)
  have t2 : κ * n ≤ c1 / 2 * n := mul_le_mul_of_nonneg_right hκb (by linarith)
  have t3 : ε * n ≤ k'' := by linarith
  have t4 : (k : ℝ) ≤ (e + 3 - ε) * v := by
    have a1 : (e + 3 - ε) * ((1 - κ) * n) ≤ (e + 3 - ε) * v :=
      mul_le_mul_of_nonneg_left hv (by linarith)
    refine le_trans ?_ a1
    have a2 : ((e : ℝ) + 2 + κ) ≤ (e + 3 - ε) * (1 - κ) := by nlinarith
    calc (k : ℝ) ≤ (e + 2 + κ) * n := by linarith
      _ ≤ (e + 3 - ε) * (1 - κ) * n := mul_le_mul_of_nonneg_right a2 (by linarith)
      _ = _ := by ring
  have t5 : (1 - κ1) * (n : ℝ) ≤ v := le_trans (by nlinarith) hv
  have h1 := H1 n m1 v hvn t5 k k'' hk1 (by nlinarith) t3 t4
  have h2 := H2 v hv0 k (by nlinarith) t4 A hA
  set G := gg n (e + 3 + (g + 1)) (k'' + (g + 1) * n) with hG
  have h3 : Q v (e + 3) (k + 1) / Q v (e + 3) k = 1 + gg v (e + 3) k := by unfold gg; ring
  rw [h3] at h2
  set a : ℝ := (#A : ℝ) with ha
  have ha0 : 0 ≤ a := Nat.cast_nonneg _
  have h4 : (n * G + ρ) * a ≤ n * (gg v (e + 3) k * a) := by
    have : n * (G + ρ / n) = n * G + ρ := by field_simp
    calc (n * G + ρ) * a = n * ((G + ρ / n) * a) := by rw [← this]; ring
      _ ≤ _ := by gcongr
  have h5 : n * (gg v (e + 3) k * a) - C * (n : ℝ) ^ (e + 1)
      ≤ n * ((#(upS v (e + 3) k A) : ℝ) - a) := by
    have b1 : (v : ℝ) ^ e ≤ (n : ℝ) ^ e := pow_le_pow_left₀ (Nat.cast_nonneg v) hvnR e
    have b2 : gg v (e + 3) k * a - C * (n : ℝ) ^ e ≤ #(upS v (e + 3) k A) - a := by
      have := mul_le_mul_of_nonneg_left b1 hC.le
      linarith
    calc _ = n * (gg v (e + 3) k * a - C * (n : ℝ) ^ e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b2 (by linarith)
  have h6 : C * (n : ℝ) ^ (e + 1) + J ≤ ρ / 2 * a := by
    have b1 : (1 : ℝ) ≤ (n : ℝ) ^ (e + 1) := one_le_pow₀ hnR
    have b2 : (C + |J|) * 2 ≤ n * (ρ * δ) := (div_le_iff₀ (by positivity)).1 m4
    have b3 : |J| ≤ |J| * (n : ℝ) ^ (e + 1) := le_mul_of_one_le_right (abs_nonneg _) b1
    calc C * (n : ℝ) ^ (e + 1) + J ≤ (C + |J|) * (n : ℝ) ^ (e + 1) := by linarith [le_abs_self J]
      _ ≤ n * (ρ * δ) / 2 * (n : ℝ) ^ (e + 1) := by gcongr; linarith
      _ = ρ / 2 * (δ * (n : ℝ) ^ (e + 2)) := by ring
      _ ≤ _ := by gcongr
  linarith

/-- choice of the threshold -/
theorem box_pre (e : ℕ) (B J : ℝ) : ∃ c1 : ℝ, 0 < c1 ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ v ≤ n, (1 - κ) * n ≤ v → ∀ k : ℕ,
    (k : ℝ) ≤ (e + 2 + κ) * n → ∀ A ⊆ srt v (e + 3) k, ∃ t : ℕ, 1 ≤ t ∧ t ≤ v ∧
      (1 - 2 * κ) * n ≤ ((t - 1 : ℕ) : ℝ) ∧ (Cst (lowT A t) ∨
        B * #(lowT A t) + J ≤ n * ((#(upS (t - 1) (e + 3) k (lowT A t)) : ℝ) - #(lowT A t)) ∨
        (δ * (n : ℝ) ^ (e + 2) ≤ #(lowT A t) ∧ c1 * n ≤ k)) := by
  obtain ⟨c1, hc1, -, H⟩ := box_claim e B J
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  refine ⟨c1, hc1, 1 / (4 * (e + 4)), by positivity, fun κ hκ hκ0 => ?_⟩
  obtain ⟨δ, hδ, H2⟩ := H (κ / 2) (by positivity)
  obtain ⟨n0, H3⟩ := H2 δ le_rfl
  have hκc : κ * (4 * (e + 4)) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hκ0
  have hκd : κ ≤ 1 / 16 := by nlinarith
  refine ⟨δ, hδ, max n0 (max 1 ⌈2 / κ⌉₊), fun n hn v hvn hv k hk A hA => ?_⟩
  have m1 : n0 ≤ n := le_trans (le_max_left _ _) hn
  have m2 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have m3 : 2 / κ ≤ n := Nat.ceil_le.1 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
  have m4 : 2 ≤ n * κ := (div_le_iff₀ hκ).1 m3
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast m2
  set W : ℕ := ⌊κ * n⌋₊ with hW
  have w1 : (W : ℝ) ≤ κ * n := Nat.floor_le (by positivity)
  have w2 : κ * n < W + 1 := Nat.lt_floor_add_one _
  have w3 : (W : ℝ) ≤ v := by nlinarith
  have w4 : W ≤ v := by exact_mod_cast w3
  have w5 : ((v - W : ℕ) : ℝ) = v - W := Nat.cast_sub w4
  have w6 : (1 - 2 * κ) * n ≤ ((v - W : ℕ) : ℝ) := by rw [w5]; linarith
  have w7 : k < (e + 3) * (v - W) := by
    have : (k : ℝ) < ((e + 3) * (v - W) : ℕ) := by
      push_cast [w4]
      rw [w5] at w6
      have a1 : ((e : ℝ) + 3) * ((1 - 2 * κ) * n) ≤ (e + 3) * (v - W) :=
        mul_le_mul_of_nonneg_left w6 (by positivity)
      refine lt_of_lt_of_le ?_ a1
      have a2 : (e : ℝ) + 2 + κ < (e + 3) * (1 - 2 * κ) := by nlinarith
      calc (k : ℝ) ≤ (e + 2 + κ) * n := hk
        _ < (e + 3) * (1 - 2 * κ) * n := mul_lt_mul_of_pos_right a2 (by linarith)
        _ = _ := by ring
    exact_mod_cast this
  obtain ⟨j, hj1, hj2, h⟩ := H3 n m1 (v - W) W k (by nlinarith) (by omega) (by linarith) w7 A
    (hA.trans (srt_free k))
  refine ⟨v - W + j, by omega, by omega, w6.trans ?_, h⟩
  exact_mod_cast (by omega : v - W ≤ v - W + j - 1)

end StanleyLmn
