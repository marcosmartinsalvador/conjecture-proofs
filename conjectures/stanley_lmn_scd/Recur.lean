import conjectures.stanley_lmn_scd.BoxLarge
import conjectures.stanley_lmn_scd.Step

/-!
# Recursion on the number of rows
-/

namespace StanleyLmn

open Finset

/-- below level `(m - 2) n`: a set in `q` rows, just below the ceiling, grows faster than the whole
of `L(m,n)`, unless it consists of a few special tuples -/
def SI (m : ℕ) (B J ε : ℝ) (q : ℕ) : Prop := ∃ ρ : ℝ, 0 < ρ ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
  ∀ k'' : ℤ, (k'' : ℝ) ≤ (q - 2 - ε) * n → ∀ v ≤ n, (1 - κ) * n ≤ v → ∀ k : ℤ, k'' ≤ k →
  (k : ℝ) ≤ k'' + κ * n → ∀ A ⊆ srt v q k, ∀ β : ℝ, β ≤ B →
  β ≤ n * gg n m (k'' + ((m : ℤ) - q) * n) + ρ →
    (∀ y ∈ A, Zs q v y) ∨ β * #A + J ≤ n * ((#(upS v q k A) : ℝ) - #A)

theorem srt_neg {q v : ℕ} {k : ℤ} (hk : k < 0) : srt v q k = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  have := (mem_srt.1 hw).2.1
  omega

theorem si_two (m : ℕ) (B J ε : ℝ) (hε : 0 < ε) : SI m B J ε 2 := by
  refine ⟨1, one_pos, ε / 2, by positivity, 1, ?_⟩
  intro n hn k'' hk'' v _ _ k _ hk A hA β _ _
  left
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (k : ℝ) < 0 := by push_cast at hk''; nlinarith
  have h2 : k < 0 := by exact_mod_cast h1
  rw [srt_neg h2] at hA
  intro y hy
  exact absurd (hA hy) (notMem_empty _)

theorem lev_aux {e K t : ℕ} {ε κ n : ℝ} (hn : 1 ≤ n) (hκ : 0 < κ)
    (k4 : κ * (4 * (e + 4)) ≤ ε) (m7 : 4 * ((e : ℝ) + 3) ≤ n * ε)
    (hKn : (K : ℝ) ≤ (e + 1 - ε + κ) * n) (ht2 : (1 - 2 * κ) * n ≤ t - 1) :
    (K : ℤ) + 2 * ((e + 2 : ℕ) + 1) ≤ ((e + 2 : ℕ) + 1) * (t : ℤ) := by
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have : (K : ℝ) + 2 * ((e + 2 : ℕ) + 1) ≤ ((e + 2 : ℕ) + 1) * (t : ℝ) := by
    push_cast
    have a1 : ((e : ℝ) + 2 + 1) * ((1 - 2 * κ) * n) ≤ (e + 2 + 1) * t :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine le_trans ?_ a1
    have a2 : (e + 1 - ε + κ) + ε / 2 ≤ ((e : ℝ) + 2 + 1) * (1 - 2 * κ) := by linarith
    have a3 := mul_le_mul_of_nonneg_right a2 (show (0 : ℝ) ≤ n by linarith)
    linarith
  exact_mod_cast this

theorem si_succ {m e g : ℕ} (hm : m = e + 3 + (g + 1)) {B J ε : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hε : 0 < ε) (h : SI m B (J + 3 * (B * (e + 3))) ε (e + 2)) : SI m B J ε (e + 3) := by
  obtain ⟨ρ1, hρ1, κ1, hκ1, n1, H1⟩ := h
  set J' := J + 3 * (B * (e + 3)) with hJ'
  obtain ⟨c1, hc1, κ2, hκ2, H2⟩ := box_pre e B J'
  obtain ⟨ρ3, hρ3, κ3, hκ3, H3⟩ := large_box e g c1 hc1
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  set κ : ℝ := min (min (κ1 / 3) κ2) (min (κ3 / 2) (ε / (4 * (e + 4)))) with hκ
  have hκ0 : 0 < κ := by positivity
  have k1 : κ ≤ κ1 / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ ≤ κ2 := (min_le_left _ _).trans (min_le_right _ _)
  have k3 : κ ≤ κ3 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have k4 : κ * (4 * (e + 4)) ≤ ε := by
    have : κ ≤ ε / (4 * (e + 4)) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨δ, hδ, n2, H2⟩ := H2 κ hκ0 k2
  obtain ⟨n3, H3⟩ := H3 δ hδ J'
  refine ⟨min ρ1 ρ3, by positivity, κ, hκ0, max (max n1 n2) (max n3
    (max ⌈J'⌉₊ (max 1 ⌈4 * (e + 3) / ε⌉₊))), ?_⟩
  intro n hn k'' hk'' v hvn hv k hk1 hk2 A hA β hβB hβ
  have m1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have m2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have m0 := le_trans (le_max_right _ _) hn
  have m3 : n3 ≤ n := le_trans (le_max_left _ _) m0
  have m0' := le_trans (le_max_right _ _) m0
  have m4 : J' ≤ n := Nat.ceil_le.1 (le_trans (le_max_left _ _) m0')
  have m0'' := le_trans (le_max_right _ _) m0'
  have m5 : 1 ≤ n := le_trans (le_max_left _ _) m0''
  have m6 : 4 * (e + 3) / ε ≤ n := Nat.ceil_le.1 (le_trans (le_max_right _ _) m0'')
  have m7 : 4 * ((e : ℝ) + 3) ≤ n * ε := (div_le_iff₀ hε).1 m6
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast m5
  push_cast at hk''
  rcases lt_or_ge k 0 with hneg | hk0
  · left; rw [srt_neg hneg] at hA
    intro y hy; exact absurd (hA hy) (notMem_empty _)
  obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  have hkn : 0 < κ * n := by positivity
  have hK : ((K : ℤ) : ℝ) = K := by push_cast; rfl
  rw [hK] at hk2
  have hKn : (K : ℝ) ≤ (e + 1 - ε + κ) * n := by
    calc (K : ℝ) ≤ ((e : ℝ) + 3 - 2 - ε) * n + κ * n := by linarith
      _ = _ := by ring
  obtain ⟨t, ht1, htv, ht2, hbox⟩ := H2 n m2 v hvn hv K
    (hKn.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))) A hA
  have ht3 : ((t - 1 : ℕ) : ℝ) = t - 1 := by push_cast [ht1]; ring
  rw [ht3] at ht2
  have htv' : (t : ℝ) ≤ n := by exact_mod_cast htv.trans hvn
  have hlev := lev_aux hnR hκ0 k4 m7 hKn ht2
  have f1 : κ * n ≤ κ1 / 3 * n := mul_le_mul_of_nonneg_right k1 (by linarith)
  have f3 : κ * n ≤ κ3 / 2 * n := mul_le_mul_of_nonneg_right k3 (by linarith)
  have f5 : 0 < ε * n := by positivity
  have hq : (((e + 2 : ℕ) : ℝ) + 1) = e + 3 := by push_cast; ring
  have key := step1 (q := e + 2) (J := J') (n := n) (β := β) (B := B) hA (by omega) ht1 htv hlev hB hβB
    (by rw [hq, hJ']; linarith [mul_nonneg hB (show (0 : ℝ) ≤ e + 3 by positivity)]) m4 ?_ ?_
  · rw [hq] at key
    rcases key with key | key
    · exact Or.inl key
    · right; rw [hJ'] at key; linarith
  · rcases hbox with hb | hb | ⟨hb1, hb2⟩
    · exact Or.inl hb
    · right
      have : β * #(lowT A t) ≤ B * #(lowT A t) := mul_le_mul_of_nonneg_right hβB (Nat.cast_nonneg _)
      linarith
    · right
      have a1 := H3 n m3 (t - 1) (by omega) (by rw [ht3]; linarith) K k'' hk1
        (by rw [hK]; linarith) (by linarith) (by rw [hK]; exact hb2) (lowT A t) (lowT_srt hA) hb1
      have e1 : (g + 1 : ℤ) = (m : ℤ) - (e + 3 : ℕ) := by rw [hm]; push_cast; ring
      rw [e1, ← hm] at a1
      have a2 : β * #(lowT A t) ≤ (n * gg n m (k'' + ((m : ℤ) - (e + 3 : ℕ)) * n) + ρ3)
          * #(lowT A t) :=
        mul_le_mul_of_nonneg_right (hβ.trans (by linarith [min_le_right ρ1 ρ3])) (Nat.cast_nonneg _)
      linarith
  · intro f hf
    obtain ⟨hf1, hf2⟩ := mem_Icc.1 hf
    have hf1' : (t : ℝ) ≤ f := by exact_mod_cast hf1
    have hf2' : (f : ℝ) ≤ n := by exact_mod_cast hf2.trans hvn
    have hf2'' : (f : ℤ) ≤ n := by exact_mod_cast hf2.trans hvn
    refine H1 n m1 (k'' - n) ?_ f (hf2.trans hvn) (by linarith) (K - f) (by omega) ?_ _
      (tsl_srt hA f) β hβB ?_
    · push_cast; linarith
    · push_cast; linarith
    · have e1 : k'' - (n : ℤ) + ((m : ℤ) - (e + 2 : ℕ)) * n = k'' + ((m : ℤ) - (e + 3 : ℕ)) * n := by
        push_cast; ring
      rw [e1]
      exact hβ.trans (by linarith [min_le_left ρ1 ρ3])

theorem si_last {m e : ℕ} (hm : m = e + 3) {B J ε : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hε : 0 < ε) (h : SI m B (J + 3 * (B * (e + 3))) ε (e + 2)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ k : ℤ, (k : ℝ) ≤ (e + 3 - 2 - ε) * n → ∀ A ⊆ srt n (e + 3) k, #A < δ * (n : ℝ) ^ (e + 2) →
    ∀ β : ℝ, β ≤ B → β ≤ n * gg n m k + ρ →
      (∀ y ∈ A, Zs (e + 3) n y) ∨ β * #A + J ≤ n * ((#(upS n (e + 3) k A) : ℝ) - #A) := by
  obtain ⟨ρ1, hρ1, κ1, hκ1, n1, H1⟩ := h
  set J' := J + 3 * (B * (e + 3)) with hJ'
  obtain ⟨c1, hc1, κ2, hκ2, H2⟩ := box_pre e B J'
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  set κ : ℝ := min (min (κ1 / 3) κ2) (ε / (4 * (e + 4))) with hκ
  have hκ0 : 0 < κ := by positivity
  have k1 : κ ≤ κ1 / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have k2 : κ ≤ κ2 := (min_le_left _ _).trans (min_le_right _ _)
  have k4 : κ * (4 * (e + 4)) ≤ ε := by
    have : κ ≤ ε / (4 * (e + 4)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨δ, hδ, n2, H2⟩ := H2 κ hκ0 k2
  refine ⟨ρ1, hρ1, δ, hδ, max (max n1 n2) (max 0
    (max ⌈J'⌉₊ (max 1 ⌈4 * (e + 3) / ε⌉₊))), ?_⟩
  intro n hn k hk'' A hA hAδ β hβB hβ
  have hvn : n ≤ n := le_rfl
  have m1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have m2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have m0 := le_trans (le_max_right _ _) hn
  have m0' := le_trans (le_max_right _ _) m0
  have m4 : J' ≤ n := Nat.ceil_le.1 (le_trans (le_max_left _ _) m0')
  have m0'' := le_trans (le_max_right _ _) m0'
  have m5 : 1 ≤ n := le_trans (le_max_left _ _) m0''
  have m6 : 4 * (e + 3) / ε ≤ n := Nat.ceil_le.1 (le_trans (le_max_right _ _) m0'')
  have m7 : 4 * ((e : ℝ) + 3) ≤ n * ε := (div_le_iff₀ hε).1 m6
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast m5
  have hv : (1 - κ) * (n : ℝ) ≤ n := by nlinarith
  rcases lt_or_ge k 0 with hneg | hk0
  · left; rw [srt_neg hneg] at hA
    intro y hy; exact absurd (hA hy) (notMem_empty _)
  obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  have hkn : 0 < κ * n := by positivity
  have hK : ((K : ℤ) : ℝ) = K := by push_cast; rfl
  rw [hK] at hk''
  have hKn : (K : ℝ) ≤ (e + 1 - ε + κ) * n := by
    linarith
  obtain ⟨t, ht1, htv, ht2, hbox⟩ := H2 n m2 n hvn hv K
    (hKn.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))) A hA
  have ht3 : ((t - 1 : ℕ) : ℝ) = t - 1 := by push_cast [ht1]; ring
  rw [ht3] at ht2
  have htv' : (t : ℝ) ≤ n := by exact_mod_cast htv.trans hvn
  have hlev := lev_aux hnR hκ0 k4 m7 hKn ht2
  have f1 : κ * n ≤ κ1 / 3 * n := mul_le_mul_of_nonneg_right k1 (by linarith)
  have f5 : 0 < ε * n := by positivity
  have hq : (((e + 2 : ℕ) : ℝ) + 1) = e + 3 := by push_cast; ring
  have key := step1 (q := e + 2) (J := J') (n := n) (β := β) (B := B) hA (by omega) ht1 htv hlev hB hβB
    (by rw [hq, hJ']; linarith [mul_nonneg hB (show (0 : ℝ) ≤ e + 3 by positivity)]) m4 ?_ ?_
  · rw [hq] at key
    rcases key with key | key
    · exact Or.inl key
    · right; rw [hJ'] at key; linarith
  · rcases hbox with hb | hb | ⟨hb1, hb2⟩
    · exact Or.inl hb
    · right
      have : β * #(lowT A t) ≤ B * #(lowT A t) := mul_le_mul_of_nonneg_right hβB (Nat.cast_nonneg _)
      linarith
    · have a1 : (#(lowT A t) : ℝ) ≤ #A := by exact_mod_cast card_le_card (filter_subset _ _)
      linarith
  · intro f hf
    obtain ⟨hf1, hf2⟩ := mem_Icc.1 hf
    have hf1' : (t : ℝ) ≤ f := by exact_mod_cast hf1
    have hf2' : (f : ℝ) ≤ n := by exact_mod_cast hf2.trans hvn
    have hf2'' : (f : ℤ) ≤ n := by exact_mod_cast hf2.trans hvn
    refine H1 n m1 ((K : ℤ) - n) ?_ f (hf2.trans hvn) (by linarith) (K - f) (by omega) ?_ _
      (tsl_srt hA f) β hβB ?_
    · push_cast; linarith
    · push_cast; linarith
    · have e1 : (K : ℤ) - n + ((m : ℤ) - (e + 2 : ℕ)) * n = K := by
        rw [hm]; push_cast; ring
      rw [e1]
      exact hβ

theorem si_all {m : ℕ} {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) : ∀ e : ℕ, e + 2 < m → ∀ J : ℝ, 0 ≤ J →
    SI m B J ε (e + 2) := by
  intro e
  induction e with
  | zero => intro _ J _; exact si_two m B J ε hε
  | succ e ih =>
    intro hm J hJ
    exact si_succ (g := m - e - 4) (by omega) hB hJ hε (ih (by omega) _ (by positivity))

end StanleyLmn
