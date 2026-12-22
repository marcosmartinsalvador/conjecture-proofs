import conjectures.stanley_lmn_scd.Recur
import conjectures.stanley_lmn_scd.TopGG

/-!
# Recursion on the number of rows, near the top levels
-/

namespace StanleyLmn

open Finset

/-- near the top levels, where the whole shrinks: a set in `q` rows shrinks less than the whole -/
def SII (m q : ℕ) : Prop := ∃ ρ : ℝ, 0 < ρ ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
  ∀ k'' : ℤ, (k'' : ℝ) ≤ (q - 1) * n → ∀ v ≤ n, (1 - κ) * n ≤ v → ∀ k : ℤ, k'' ≤ k →
  (k : ℝ) ≤ k'' + κ * n → ∀ A ⊆ srt v q k, ∀ β : ℝ, β ≤ 0 →
  β ≤ n * gg n m (k'' + ((m : ℤ) - q) * n) + ρ →
    β * #A ≤ n * ((#(upS v q k A) : ℝ) - #A)

theorem two_rows {v k : ℕ} {A : Finset (Fin 2 → ℕ)} (hA : A ⊆ srt v 2 k) :
    #A ≤ #(upS v 2 k A) ∨ (#A ≤ #(upS v 2 k A) + 1 ∧ 2 * v ≤ k + 2 * #A) := by
  classical
  have hs : ∀ y ∈ A, y 0 + y 1 = k ∧ y 0 ≤ y 1 ∧ y 1 ≤ v := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := mem_srt.1 (hA hy)
    rw [Fin.sum_univ_two] at h2
    exact ⟨by exact_mod_cast h2, h3 (Fin.zero_le _), h1 1⟩
  have hext : ∀ y y' : Fin 2 → ℕ, y 0 = y' 0 → y 1 = y' 1 → y = y' := by
    intro y y' h0 h1; funext a; fin_cases a
    · exact h0
    · exact h1
  have hc1 : ∀ y ∈ A, y 1 < v → ad y 1 ∈ upS v 2 k A := fun y hy h =>
    ad_mem_upS hA hy (fun b hb => by
      exfalso; have := Fin.lt_def.1 hb; have := b.2; simp at *; omega) h
  have hc0 : ∀ y ∈ A, y 0 < y 1 → ad y 0 ∈ upS v 2 k A := fun y hy h =>
    ad_mem_upS hA hy (fun b hb => by
      have : b = 1 := by have := Fin.lt_def.1 hb; have := b.2; ext; simp at *; omega
      rw [this]; exact h) (by have := hs y hy; omega)
  have e01 : (0 : Fin 2) ≠ 1 := by decide
  by_cases hfull : ∃ x ∈ srt v 2 k, x ∉ A
  · left
    obtain ⟨x, hx, hxA⟩ := hfull
    obtain ⟨h1, h2, h3⟩ := mem_srt.1 hx
    rw [Fin.sum_univ_two] at h2
    have h2' : x 0 + x 1 = k := by exact_mod_cast h2
    have h3' : x 0 ≤ x 1 := h3 (Fin.zero_le _)
    have h1' := h1 1
    have hne : ∀ y ∈ A, y 0 ≠ x 0 := by
      intro y hy h
      have := hs y hy
      exact hxA (hext y x h (by omega) ▸ hy)
    refine card_le_card_of_injOn (fun y => if y 0 < x 0 then ad y 0 else ad y 1) (fun y hy => ?_) ?_
    · have := hs y hy; have := hne y hy
      simp only
      split_ifs with h
      · exact hc0 y hy (by omega)
      · exact hc1 y hy (by omega)
    · intro y hy y' hy' h
      have a1 := hs y hy; have a2 := hne y hy; have a1' := hs y' hy'; have a2' := hne y' hy'
      simp only at h
      have h0 := congrFun h 0
      split_ifs at h0 with b b'
      · rw [ad_self, ad_self] at h0; exact hext _ _ (by omega) (by omega)
      · rw [ad_self, ad_ne _ e01] at h0; omega
      · rw [ad_self, ad_ne _ e01] at h0; omega
      · rw [ad_ne _ e01, ad_ne _ e01] at h0; exact hext _ _ (by omega) (by omega)
  push Not at hfull
  by_cases hv : ∀ y ∈ A, y 1 < v
  · left
    refine card_le_card_of_injOn (fun y => ad y 1) (fun y hy => hc1 y hy (hv y hy)) ?_
    intro y hy y' hy' h
    have h0 := congrFun h 0
    simp only at h0
    rw [ad_ne _ e01, ad_ne _ e01] at h0
    have a1 := hs y hy; have a1' := hs y' hy'
    exact hext _ _ h0 (by omega)
  right
  push Not at hv
  obtain ⟨y0, hy0, hy0v⟩ := hv
  have b0 := hs y0 hy0
  constructor
  · have h1 : #(A.erase y0) ≤ #(upS v 2 k A) := by
      refine card_le_card_of_injOn (fun y => ad y 1) (fun y hy => ?_) ?_
      · obtain ⟨h1, h2⟩ := mem_erase.1 hy
        have a1 := hs y h2
        refine hc1 y h2 (lt_of_le_of_ne a1.2.2 fun h => h1 (hext _ _ (by omega) (by omega)))
      · intro y hy y' hy' h
        have h0 := congrFun h 0
        simp only at h0
        rw [ad_ne _ e01, ad_ne _ e01] at h0
        have a1 := hs y (mem_erase.1 hy).2; have a1' := hs y' (mem_erase.1 hy').2
        exact hext _ _ h0 (by omega)
    rw [card_erase_of_mem hy0] at h1
    omega
  · have h1 : #(range ((2 * v - k) / 2 + 1)) ≤ #A := by
      refine card_le_card_of_injOn (fun j => ![k - v + j, v - j]) (fun j hj => ?_) ?_
      · have hj' := mem_range.1 hj
        refine hfull _ (mem_srt.2 ⟨fun a => ?_, ?_, ?_⟩)
        · fin_cases a
          · simp; omega
          · simp
        · rw [Fin.sum_univ_two]; simp; omega
        · intro a b hab
          fin_cases a <;> fin_cases b <;> simp at hab ⊢; omega
      · intro j _ j' _ h
        have := congrFun h 0
        simp at this; exact this
    rw [card_range] at h1
    omega

theorem sii_two (f : ℕ) (hf : 2 ≤ f) : SII (f + 3) 2 := by
  obtain ⟨κ1, hκ1, hκ1', n1, H⟩ := top_gg f hf
  refine ⟨1 / 2, by norm_num, min (κ1 / 2) (1 / 9), by positivity, max n1 1, ?_⟩
  intro n hn k'' hk'' v hvn hv k hk1 hk2 A hA β hβ0 hβ
  have m1 : n1 ≤ n := le_trans (le_max_left _ _) hn
  have m2 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast m2
  set κ := min (κ1 / 2) (1 / 9 : ℝ) with hκ
  have t1 : κ * n ≤ κ1 / 2 * n := mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
  have t2 : κ * n ≤ 1 / 9 * n := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
  have hvnR : (v : ℝ) ≤ n := by exact_mod_cast hvn
  rcases lt_or_ge k 0 with hneg | hk0
  · rw [srt_neg hneg] at hA
    have : A = ∅ := subset_empty.1 hA
    subst this; simp only [card_empty, Nat.cast_zero, mul_zero, sub_zero]; positivity
  obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  have hbase : #A ≤ #(upS v 2 K A) → β * #A ≤ n * ((#(upS v 2 K A) : ℝ) - #A) := by
    intro h
    have h' : (#A : ℝ) ≤ #(upS v 2 K A) := by exact_mod_cast h
    have a1 : β * #A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ0 (Nat.cast_nonneg _)
    have a2 : 0 ≤ n * ((#(upS v 2 K A) : ℝ) - #A) := mul_nonneg (by linarith) (by linarith)
    linarith
  rcases two_rows hA with h | ⟨h1, h2⟩
  · exact hbase h
  by_cases hKv : K < v
  · -- no loss below the ceiling
    refine hbase ?_
    refine card_le_card_of_injOn (fun y => ad y 1) (fun y hy => ?_) ?_
    · obtain ⟨h1, h2, h3⟩ := mem_srt.1 (hA hy)
      rw [Fin.sum_univ_two] at h2
      have h2' : y 0 + y 1 = K := by exact_mod_cast h2
      exact ad_mem_upS hA hy (fun b hb => by
        exfalso; have := Fin.lt_def.1 hb; have := b.2; simp at *; omega) (by omega)
    · intro y _ y' _ h
      have := congrArg (fun z => dn z 1) h
      simpa only [dn_ad] using this
  have h1' : (#A : ℝ) ≤ #(upS v 2 K A) + 1 := by exact_mod_cast h1
  have h2' : 2 * (v : ℝ) ≤ K + 2 * #A := by exact_mod_cast h2
  have h3 : (v : ℝ) ≤ K := by exact_mod_cast not_lt.1 hKv
  have hK : ((K : ℤ) : ℝ) = K := by push_cast; rfl
  rw [hK] at hk2
  push_cast at hk''
  have h4 := H n m1 (k'' + (((f + 3 : ℕ) : ℤ) - (2 : ℕ)) * n) (by push_cast; linarith)
    (by push_cast; linarith)
  have h5 : β ≤ -3 := by linarith
  have h6 : (n : ℝ) / 3 ≤ #A := by linarith
  have h7 : β * #A ≤ -3 * #A := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg _)
  have h8 : (n : ℝ) * (-1) ≤ n * ((#(upS v 2 K A) : ℝ) - #A) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-- the step on the number of rows, up to large boxes -/
theorem sii_core {m e : ℕ} (h : SII m (e + 2)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ c1 : ℝ, 0 < c1 ∧ ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ k'' : ℤ, (k'' : ℝ) ≤ (e + 2) * n → ∀ v ≤ n, (1 - κ) * n ≤ v → ∀ k : ℤ, k'' ≤ k →
    (k : ℝ) ≤ k'' + κ * n → ∀ A ⊆ srt v (e + 3) k, ∀ β : ℝ, β ≤ 0 →
    β ≤ n * gg n m (k'' + ((m : ℤ) - (e + 3 : ℕ)) * n) + ρ →
    (∀ t : ℕ, t ≤ v → (1 - 2 * κ) * n ≤ ((t - 1 : ℕ) : ℝ) → δ * (n : ℝ) ^ (e + 2) ≤ #(lowT A t) →
      c1 * n ≤ k → β * #(lowT A t)
        ≤ n * ((#(upS (t - 1) (e + 3) k (lowT A t)) : ℝ) - #(lowT A t))) →
    β * #A ≤ n * ((#(upS v (e + 3) k A) : ℝ) - #A) := by
  obtain ⟨ρ1, hρ1, κ1, hκ1, n1, H1⟩ := h
  obtain ⟨c1, hc1, κ2, hκ2, H2⟩ := box_pre e 0 0
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  refine ⟨ρ1, hρ1, c1, hc1, min (min (κ1 / 3) κ2) (1 / (4 * (e + 4))), by positivity,
    fun κ hκ0 hκ => ?_⟩
  have k1 : κ ≤ κ1 / 3 := hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 : κ ≤ κ2 := hκ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k4 : κ * (4 * (e + 4)) ≤ 1 := by
    have : κ ≤ 1 / (4 * (e + 4)) := hκ.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨δ, hδ, n2, H2⟩ := H2 κ hκ0 k2
  refine ⟨δ, hδ, max (max n1 n2) 1, ?_⟩
  intro n hn k'' hk'' v hvn hv k hk1 hk2 A hA β hβ0 hβ HL
  have m1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have m2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have m5 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast m5
  have f1 : κ * n ≤ κ1 / 3 * n := mul_le_mul_of_nonneg_right k1 (by linarith)
  rcases lt_or_ge k 0 with hneg | hk0
  · rw [srt_neg hneg] at hA
    have : A = ∅ := subset_empty.1 hA
    subst this; simp only [card_empty, Nat.cast_zero, mul_zero, sub_zero]; positivity
  obtain ⟨K, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  have hK : ((K : ℤ) : ℝ) = K := by push_cast; rfl
  rw [hK] at hk2
  have hKn : (K : ℝ) ≤ (e + 2 + κ) * n := by linarith
  obtain ⟨t, ht1, htv, ht2, hbox⟩ := H2 n m2 v hvn hv K hKn A hA
  have ht3 : ((t - 1 : ℕ) : ℝ) = t - 1 := by push_cast [ht1]; ring
  refine step2 hA ht1 htv (by linarith) ?_ ?_
  · have hneg : β * #(lowT A t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hβ0 (Nat.cast_nonneg _)
    rcases hbox with hb | hb | ⟨hb1, hb2⟩
    · have a1 : (K : ℝ) < ((e + 2 + 1 : ℕ) : ℝ) * ((t - 1 : ℕ) : ℝ) := by
        push_cast
        have a2 : ((e : ℝ) + 2 + 1) * ((1 - 2 * κ) * n) ≤ (e + 2 + 1) * ((t - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left ht2 (by positivity)
        refine lt_of_lt_of_le ?_ a2
        have a3 : (e : ℝ) + 2 + κ < (e + 2 + 1) * (1 - 2 * κ) := by linarith
        calc (K : ℝ) ≤ (e + 2 + κ) * n := hKn
          _ < (e + 2 + 1) * (1 - 2 * κ) * n := mul_lt_mul_of_pos_right a3 (by linarith)
          _ = _ := by ring
      have a4 : #(lowT A t) ≤ #(upS (t - 1) (e + 2 + 1) K (lowT A t)) :=
        cst_nonneg (lowT_srt hA) (by exact_mod_cast a1) hb
      have a5 : (#(lowT A t) : ℝ) ≤ #(upS (t - 1) (e + 2 + 1) K (lowT A t)) := by exact_mod_cast a4
      have a6 := mul_nonneg (show (0 : ℝ) ≤ n by linarith) (sub_nonneg.2 a5)
      linarith
    · linarith
    · exact HL t htv ht2 hb1 (by rw [hK]; exact hb2)
  · intro f hf
    obtain ⟨hf1, hf2⟩ := mem_Icc.1 hf
    rw [ht3] at ht2
    have hf1' : (t : ℝ) ≤ f := by exact_mod_cast hf1
    have hf2' : (f : ℝ) ≤ n := by exact_mod_cast hf2.trans hvn
    have hf2'' : (f : ℤ) ≤ n := by exact_mod_cast hf2.trans hvn
    refine H1 n m1 (k'' - n) ?_ f (hf2.trans hvn) (by linarith) (K - f) (by omega) ?_ _
      (tsl_srt hA f) β hβ0 ?_
    · push_cast; linarith
    · push_cast; linarith
    · have e1 : k'' - (n : ℤ) + ((m : ℤ) - (e + 2 : ℕ)) * n = k'' + ((m : ℤ) - (e + 3 : ℕ)) * n := by
        push_cast; ring
      rw [e1]; exact hβ

theorem sii_succ {m e g : ℕ} (hm : m = e + 3 + (g + 1)) (h : SII m (e + 2)) : SII m (e + 3) := by
  obtain ⟨ρ1, hρ1, c1, hc1, κ0, hκ0, H⟩ := sii_core h
  obtain ⟨ρ3, hρ3, κ3, hκ3, H3⟩ := large_box e g c1 hc1
  have k1 : min κ0 (κ3 / 2) ≤ κ0 := min_le_left _ _
  have k2 : min κ0 (κ3 / 2) ≤ κ3 / 2 := min_le_right _ _
  have k0 : 0 < min κ0 (κ3 / 2) := by positivity
  set κ := min κ0 (κ3 / 2) with hκ
  obtain ⟨δ, hδ, n1, H⟩ := H κ k0 k1
  obtain ⟨n3, H3⟩ := H3 δ hδ 0
  refine ⟨min ρ1 ρ3, by positivity, κ, k0, max n1 n3, ?_⟩
  intro n hn k'' hk'' v hvn hv k hk1 hk2 A hA β hβ0 hβ
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have f1 : κ * n ≤ κ3 / 2 * n := mul_le_mul_of_nonneg_right k2 hnR
  have f2 : 0 ≤ κ3 * n := by positivity
  push_cast at hk''
  refine H n (le_trans (le_max_left _ _) hn) k'' (by linarith) v hvn hv k hk1 hk2 A hA β hβ0
    (hβ.trans (by linarith [min_le_left ρ1 ρ3])) ?_
  intro t htv ht2 hb1 hb2
  have a1 := H3 n (le_trans (le_max_right _ _) hn) (t - 1) (by omega) (by linarith) k k'' hk1
    (by linarith) (by linarith) hb2 (lowT A t) (lowT_srt hA) hb1
  have e1 : (g + 1 : ℤ) = (m : ℤ) - (e + 3 : ℕ) := by rw [hm]; push_cast; ring
  rw [e1, ← hm] at a1
  have a2 : β * #(lowT A t) ≤ (n * gg n m (k'' + ((m : ℤ) - (e + 3 : ℕ)) * n) + ρ3)
      * #(lowT A t) :=
    mul_le_mul_of_nonneg_right (hβ.trans (by linarith [min_le_right ρ1 ρ3])) (Nat.cast_nonneg _)
  linarith

theorem sii_last {e : ℕ} (h : SII (e + 3) (e + 2)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ k : ℤ, (k : ℝ) ≤ (e + 2) * n → ∀ A ⊆ srt n (e + 3) k, #A < δ * (n : ℝ) ^ (e + 2) →
    ∀ β : ℝ, β ≤ 0 → β ≤ n * gg n (e + 3) k + ρ →
      β * #A ≤ n * ((#(upS n (e + 3) k A) : ℝ) - #A) := by
  obtain ⟨ρ1, hρ1, c1, hc1, κ0, hκ0, H⟩ := sii_core h
  obtain ⟨δ, hδ, n1, H⟩ := H κ0 hκ0 le_rfl
  refine ⟨ρ1, hρ1, δ, hδ, n1, ?_⟩
  intro n hn k hk A hA hAδ β hβ0 hβ
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have f0 : 0 ≤ κ0 * n := by positivity
  refine H n hn k hk n le_rfl (by linarith) k le_rfl (by linarith) A hA β hβ0 (by simpa using hβ) ?_
  intro t _ _ hb1 _
  have a1 : (#(lowT A t) : ℝ) ≤ #A := by exact_mod_cast card_le_card (filter_subset _ _)
  linarith

theorem sii_all (f : ℕ) (hf : 2 ≤ f) : ∀ e : ℕ, e + 2 < f + 3 → SII (f + 3) (e + 2) := by
  intro e
  induction e with
  | zero => intro _; exact sii_two f hf
  | succ e ih => intro hm; exact sii_succ (g := f - e - 1) (by omega) (ih (by omega))

end StanleyLmn
