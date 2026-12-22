import conjectures.stanley_lmn_scd.Fixed

/-!
# Sizes of the levels of increasing tuples, and the gain for middle sets
-/

namespace StanleyLmn

open Finset

/-- number of increasing tuples -/
noncomputable def p (v q : ℕ) (k : ℤ) : ℝ := #(srt v q k)

theorem fix_le {v e : ℕ} {S : Finset (Fin (e + 3) → ℕ)} {k : ℤ} (hS : S ⊆ cube v (e + 3) k)
    (hi : Inv S) {σ : Equiv.Perm (Fin (e + 3))} (h1 : σ ≠ 1) :
    (#(fixS S σ) : ℝ) ≤ ((v : ℝ) + 1) ^ (e + 1) := by
  by_cases h2 : σ.IsSwap
  · rw [card_fix_swap (f := e + 1) hi h2]; exact swap01_le hS
  · refine (card_fix_other hS h1 h2).trans ?_
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg v : (0 : ℝ) ≤ v)]) (Nat.le_succ e)

theorem card_perms (e : ℕ) : (#(univ.erase (1 : Equiv.Perm (Fin (e + 3)))) : ℝ) ≤ (e + 3).factorial := by
  have : #(univ.erase (1 : Equiv.Perm (Fin (e + 3)))) ≤ (e + 3).factorial := by
    refine (card_erase_le).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast this

theorem burnside' {v e : ℕ} {k : ℤ} {T : Finset (Fin (e + 3) → ℕ)} (hT : T ⊆ srt v (e + 3) k) :
    ((e + 3).factorial : ℝ) * #T = #(orb v (e + 3) k T)
      + ∑ σ ∈ univ.erase (1 : Equiv.Perm (Fin (e + 3))), (#(fixS (orb v (e + 3) k T) σ) : ℝ) := by
  have h := burnside hT
  rw [← add_sum_erase univ _ (mem_univ (1 : Equiv.Perm (Fin (e + 3)))), fixS_one] at h
  exact_mod_cast h

theorem orb_subset (v q : ℕ) (k : ℤ) (T : Finset (Fin q → ℕ)) : orb v q k T ⊆ cube v q k :=
  filter_subset _ _

theorem orb_card_bounds {v e : ℕ} {k : ℤ} {T : Finset (Fin (e + 3) → ℕ)}
    (hT : T ⊆ srt v (e + 3) k) :
    (#(orb v (e + 3) k T) : ℝ) ≤ (e + 3).factorial * #T ∧
    ((e + 3).factorial : ℝ) * #T ≤ #(orb v (e + 3) k T)
      + (e + 3).factorial * ((v : ℝ) + 1) ^ (e + 1) := by
  have h := burnside' hT
  have h1 : 0 ≤ ∑ σ ∈ univ.erase (1 : Equiv.Perm (Fin (e + 3))),
      (#(fixS (orb v (e + 3) k T) σ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h2 : ∑ σ ∈ univ.erase (1 : Equiv.Perm (Fin (e + 3))), (#(fixS (orb v (e + 3) k T) σ) : ℝ)
      ≤ (e + 3).factorial * ((v : ℝ) + 1) ^ (e + 1) := by
    refine (sum_le_sum fun σ hσ => fix_le (orb_subset _ _ _ _) (inv_orb _ _ _ _)
      (ne_of_mem_erase hσ)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_perms e) (by positivity)
  constructor <;> linarith

/-- sizes of the levels -/
theorem p_bounds (v e : ℕ) (k : ℤ) :
    Q v (e + 3) k ≤ (e + 3).factorial * p v (e + 3) k ∧
    ((e + 3).factorial : ℝ) * p v (e + 3) k ≤ Q v (e + 3) k
      + (e + 3).factorial * ((v : ℝ) + 1) ^ (e + 1) := by
  have h := orb_card_bounds (subset_refl (srt v (e + 3) k))
  rw [orb_srt, card_cube] at h
  exact h

/-- differences of neighbouring levels -/
theorem p_diff (v e : ℕ) (k : ℤ) :
    |(e + 3).factorial * (p v (e + 3) (k + 1) - p v (e + 3) k)
      - (Q v (e + 3) (k + 1) - Q v (e + 3) k)| ≤ (e + 3).factorial * (2 * ((v : ℝ) + 1) ^ e) := by
  have h1 := burnside' (subset_refl (srt v (e + 3) (k + 1)))
  have h2 := burnside' (subset_refl (srt v (e + 3) k))
  rw [orb_srt, card_cube] at h1 h2
  have e1 : (e + 3).factorial * (p v (e + 3) (k + 1) - p v (e + 3) k)
      - (Q v (e + 3) (k + 1) - Q v (e + 3) k)
      = ∑ σ ∈ univ.erase (1 : Equiv.Perm (Fin (e + 3))),
        ((#(fixS (cube v (e + 3) (k + 1)) σ) : ℝ) - #(fixS (cube v (e + 3) k) σ)) := by
    rw [sum_sub_distrib]; unfold p; linarith
  rw [e1]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => 2 * ((v : ℝ) + 1) ^ e) fun σ hσ => ?_).trans ?_
  · by_cases h : σ.IsSwap
    · rw [card_fix_swap (f := e + 1) (inv_cube _ _ _) h,
        card_fix_swap (f := e + 1) (inv_cube _ _ _) h]
      exact swap01_level v e k
    · have h3 := card_fix_other (subset_refl (cube v (e + 3) (k + 1))) (ne_of_mem_erase hσ) h
      have h4 := card_fix_other (subset_refl (cube v (e + 3) k)) (ne_of_mem_erase hσ) h
      have h5 : (0 : ℝ) ≤ #(fixS (cube v (e + 3) (k + 1)) σ) := Nat.cast_nonneg _
      have h6 : (0 : ℝ) ≤ #(fixS (cube v (e + 3) k) σ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_perms e) (by positivity)

/-- Gain for sets of middle density among the increasing tuples. -/
theorem gainS (e : ℕ) : ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε → ∃ c > 0, ∃ v₀ : ℕ, ∀ v ≥ v₀, ∀ k : ℤ,
    ε * v ≤ k → (k : ℝ) ≤ (e + 3 - ε) * v → ∀ A ⊆ srt v (e + 3) k,
      η * Q v (e + 3) k ≤ (e + 3).factorial * #A → (e + 3).factorial * #A ≤ (1 - η) * Q v (e + 3) k →
      Q v (e + 3) (k + 1) / Q v (e + 3) k * #A + c * (v : ℝ) ^ (e + 1) ≤ #(upS v (e + 3) k A) := by
  intro η hη ε hε
  obtain ⟨c0, hc0, v0, H0⟩ := Q_mid (e + 2) (ε / 2) (by positivity)
  obtain ⟨c1, hc1, v1, H1⟩ := gain (e + 2) (η / 2) (by positivity) ε hε
  set N : ℝ := ((e + 3).factorial : ℝ) with hN
  have hN1 : 1 ≤ N := by
    rw [hN]; exact_mod_cast Nat.factorial_pos (e + 3)
  set P : ℝ := 2 ^ (e + 1) with hP
  have hP1 : 0 < P := by positivity
  -- thresholds
  obtain ⟨V, hV⟩ : ∃ V : ℕ, max (2 / ε) (max (2 * N * P / (η * c0)) (max (P / c0)
      (2 * N * (P / c0 * P + 2 * P) / (c1 * c0)))) ≤ V := exists_nat_ge _
  refine ⟨c1 * c0 / (2 * N), by positivity, max (max v0 v1) (max V 1),
    fun v hv k hk1 hk2 A hA hA1 hA2 => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hv
  obtain ⟨⟨w0, w1⟩, w2, w3⟩ := hv
  have hVv : (V : ℝ) ≤ v := by exact_mod_cast w2
  have hvR : (1 : ℝ) ≤ v := by exact_mod_cast w3
  simp only [max_le_iff] at hV
  obtain ⟨V1, V2, V3, V4⟩ := hV
  have hvpos : (0 : ℝ) < v := by linarith
  have u1 : 2 ≤ ε * v := by have := V1.trans hVv; rw [div_le_iff₀ hε] at this; linarith
  have u2 : 2 * N * P ≤ η * c0 * v := by
    have := V2.trans hVv; rw [div_le_iff₀ (by positivity)] at this; linarith
  have u3 : P ≤ c0 * v := by have := V3.trans hVv; rw [div_le_iff₀ hc0] at this; linarith
  have u4 : 2 * N * (P / c0 * P + 2 * P) ≤ c1 * c0 * v := by
    have := V4.trans hVv; rw [div_le_iff₀ (by positivity)] at this; linarith
  have hpow : ∀ j : ℕ, j ≤ e + 1 → ((v : ℝ) + 1) ^ j ≤ P * (v : ℝ) ^ j := by
    intro j hj
    calc ((v : ℝ) + 1) ^ j ≤ (2 * v) ^ j := by gcongr; linarith
      _ = 2 ^ j * (v : ℝ) ^ j := mul_pow _ _ _
      _ ≤ P * (v : ℝ) ^ j := by
          rw [hP]; gcongr; norm_num
  have q1 : c0 * (v : ℝ) ^ (e + 2) ≤ Q v (e + 3) k :=
    H0 v w0 k (by linarith) (by push_cast; linarith)
  have q2 : c0 * (v : ℝ) ^ (e + 2) ≤ Q v (e + 3) (k + 1) :=
    H0 v w0 (k + 1) (by push_cast; linarith) (by push_cast; linarith)
  set X := Q v (e + 3) k with hX
  set Y := Q v (e + 3) (k + 1) with hY
  have hve : 0 < (v : ℝ) ^ e := by positivity
  have pe1 : (v : ℝ) ^ (e + 1) = v * (v : ℝ) ^ e := by ring
  have pe2 : (v : ℝ) ^ (e + 2) = v * (v * (v : ℝ) ^ e) := by ring
  have hXp : 0 < X := lt_of_lt_of_le (by positivity) q1
  set S := orb v (e + 3) k A with hS
  set T := orb v (e + 3) (k + 1) (upS v (e + 3) k A) with hT
  have hTA : upS v (e + 3) k A ⊆ srt v (e + 3) (k + 1) := filter_subset _ _
  have hST : upC v (e + 3) k S ⊆ T := upC_orb_subset _ _ _ _
  obtain ⟨o1, o2⟩ := orb_card_bounds hA
  have hSc : S ⊆ cube v (e + 3) k := orb_subset _ _ _ _
  have hTc : T ⊆ cube v (e + 3) (k + 1) := orb_subset _ _ _ _
  -- density of `S`
  have d1 : η / 2 * X ≤ #S := by
    have h1 : N * ((v : ℝ) + 1) ^ (e + 1) ≤ N * (P * (v : ℝ) ^ (e + 1)) :=
      mul_le_mul_of_nonneg_left (hpow _ le_rfl) (by linarith)
    have h2 : N * (P * (v : ℝ) ^ (e + 1)) * 2 ≤ η * (c0 * (v : ℝ) ^ (e + 2)) := by
      have := mul_le_mul_of_nonneg_right u2 (by positivity : 0 ≤ (v : ℝ) ^ (e + 1))
      calc _ = 2 * N * P * (v : ℝ) ^ (e + 1) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have h3 := mul_le_mul_of_nonneg_left q1 hη.le
    linarith
  have d2 : (#S : ℝ) ≤ (1 - η / 2) * X := by
    have : 0 < η * X := by positivity
    linarith
  have g := H1 v w1 k hk1 (by push_cast; linarith) S hSc d1 d2
  -- the ratio
  set ρ := Y / X with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (Q_nonneg _ _ _) hXp.le
  have hρ1 : ρ - 1 ≤ P / c0 / v := by
    have h1 := Q_diff v (e + 2) k
    have h2 : Y - X ≤ P * (v : ℝ) ^ (e + 1) := by
      have h3 := (Q_le v (e + 1) (k + 1)).trans (hpow (e + 1) le_rfl)
      have h4 := Q_nonneg v (e + 2) (k - v)
      have h5 : Y - X = Q v (e + 2) (k + 1) - Q v (e + 2) (k - v) := h1
      linarith
    have h3 : ρ - 1 = (Y - X) / X := by rw [hρ]; field_simp
    rw [h3, div_div, div_le_div_iff₀ hXp (by positivity)]
    calc (Y - X) * (c0 * v) ≤ P * (v : ℝ) ^ (e + 1) * (c0 * v) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = P * (c0 * (v : ℝ) ^ (e + 2)) := by ring
      _ ≤ P * X := mul_le_mul_of_nonneg_left q1 hP1.le
  have hρ2 : ρ ≤ 2 := by
    have : P / c0 / v ≤ 1 := by rw [div_div, div_le_one (by positivity)]; exact u3
    linarith
  -- identity term
  have hid : ρ * #S + c1 * c0 * (v : ℝ) ^ (e + 1) ≤ #T := by
    have h1 : (#(upC v (e + 3) k S) : ℝ) ≤ #T := by exact_mod_cast card_le_card hST
    have hYp : 0 < Y := lt_of_lt_of_le (by positivity) q2
    have g' : (#S : ℝ) / X + c1 / v ≤ #(upC v (e + 3) k S) / Y := g
    rw [le_div_iff₀ hYp] at g'
    have h2 : c1 / v * (c0 * (v : ℝ) ^ (e + 2)) ≤ c1 / v * Y :=
      mul_le_mul_of_nonneg_left q2 (by positivity)
    have h3 : c1 / v * (c0 * (v : ℝ) ^ (e + 2)) = c1 * c0 * (v : ℝ) ^ (e + 1) := by
      rw [pe1, pe2]; field_simp
    have h4 : ρ * #S = #S / X * Y := by rw [hρ]; ring
    rw [h4, ← h3]
    linarith [add_mul ((#S : ℝ) / X) (c1 / v) Y]
  -- the other terms
  have hoth : ∀ σ ∈ univ.erase (1 : Equiv.Perm (Fin (e + 3))),
      ρ * #(fixS S σ) - #(fixS T σ) ≤ (P / c0 * P + 2 * P) * (v : ℝ) ^ e := by
    intro σ hσ
    have hσ1 := ne_of_mem_erase hσ
    have he := hpow e (Nat.le_succ e)
    have h0 : (0 : ℝ) ≤ #(fixS T σ) := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ #(fixS S σ) := Nat.cast_nonneg _
    have hpos : 0 ≤ P / c0 * P * (v : ℝ) ^ e := by positivity
    by_cases h : σ.IsSwap
    · have h1 := swap01_loss hSc hTc hST
      rw [← card_fix_swap (f := e + 1) (inv_orb _ _ _ _) h,
        ← card_fix_swap (f := e + 1) (inv_orb _ _ _ _) h] at h1
      have h2 := (fix_le hSc (inv_orb _ _ _ _) hσ1).trans (hpow (e + 1) le_rfl)
      have h3 : (ρ - 1) * #(fixS S σ) ≤ P / c0 / v * (P * (v : ℝ) ^ (e + 1)) :=
        (mul_le_mul_of_nonneg_right hρ1 h0').trans
          (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h4 : P / c0 / v * (P * (v : ℝ) ^ (e + 1)) = P / c0 * P * (v : ℝ) ^ e := by
        rw [pe1]; field_simp
      have h5 : 0 ≤ P * (v : ℝ) ^ e := by positivity
      linarith
    · have h1 := (card_fix_other hSc hσ1 h).trans he
      have h2 := mul_le_mul hρ2 h1 h0' (by norm_num)
      linarith
  have hsum := sum_le_sum hoth
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hC : 0 ≤ (P / c0 * P + 2 * P) * (v : ℝ) ^ e := by positivity
  have hsum2 := hsum.trans (mul_le_mul_of_nonneg_right (card_perms e) hC)
  have b1 := burnside' hA
  have b2 := burnside' hTA
  rw [← hN] at b1 b2 hsum2
  have fin : N * (ρ * #A) + c1 * c0 / 2 * (v : ℝ) ^ (e + 1) ≤ N * #(upS v (e + 3) k A) := by
    have h1 : N * ((P / c0 * P + 2 * P) * (v : ℝ) ^ e) ≤ c1 * c0 / 2 * (v : ℝ) ^ (e + 1) := by
      have := mul_le_mul_of_nonneg_right u4 hve.le
      calc _ = (2 * N * (P / c0 * P + 2 * P) * (v : ℝ) ^ e) / 2 := by ring
        _ ≤ (c1 * c0 * v * (v : ℝ) ^ e) / 2 := by linarith
        _ = _ := by ring
    have h2 : N * (ρ * #A) = ρ * (N * #A) := by ring
    rw [h2, b1, b2, mul_add]
    linarith
  have hNp : 0 < N := by linarith
  rw [← mul_le_mul_iff_right₀ hNp]
  refine le_trans (le_of_eq ?_) fin
  field_simp

end StanleyLmn
