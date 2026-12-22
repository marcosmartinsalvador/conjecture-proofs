import conjectures.stanley_lmn_scd.StF

/-!
# The step property from a constant level up to the middle
-/

namespace StanleyLmn

open Finset

theorem loS_eq {v v' q i : ℕ} (h : i ≤ v) (h' : i ≤ v') (F : Finset (Fin q → ℕ)) :
    loS v q (i : ℤ) F = loS v' q (i : ℤ) F := by
  unfold loS
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    have e : ∀ u : ℕ, srt u q ((0 : ℕ) - 1 : ℤ) = ∅ := by
      intro u
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have := (mem_srt.1 hx).2.1
      have h2 : (0 : ℤ) ≤ ((∑ a, x a : ℕ) : ℤ) := Int.natCast_nonneg _
      push_cast at this h2; omega
    rw [e, e]
  · have e : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by push_cast [h0]; ring
    rw [e, srt_eq (v := v) (v' := v') (by omega) (by omega)]

theorem sp_congr {v v' q i : ℕ} (h : i + 1 ≤ v) (h' : i + 1 ≤ v') (H : SP v q i) : SP v' q i := by
  intro A hA F hF
  rw [upS_eq (v := v') (v' := v) (by omega) (by omega), loS_eq h' h]
  rw [srt_eq (v := v') (v' := v) (by omega) (by omega)] at hA
  rw [srt_eq h' h] at hF
  exact H A hA F hF

theorem p_nonneg (v q : ℕ) (k : ℤ) : 0 ≤ p v q k := Nat.cast_nonneg _

/-- level sizes grow up to the middle -/
theorem p_mono {v q k : ℕ} (h : 2 * k < q * v) : p v q k ≤ p v q ((k + 1 : ℕ) : ℤ) := by
  have h1 := peck h (subset_refl (srt v q k))
  have h2 : #(upS v q k (srt v q k)) ≤ #(srt v q ((k + 1 : ℕ) : ℤ)) := card_le_card (filter_subset _ _)
  unfold p; exact_mod_cast h1.trans h2

/-- lower shadows give upper shadows -/
theorem up_of_lo {v q k : ℕ} {r ε : ℝ} (hr : r * p v q ((k + 1 : ℕ) : ℤ) = p v q k)
    (H : ∀ F ⊆ srt v q ((k + 1 : ℕ) : ℤ), r * #F ≤ #(loS v q ((k + 1 : ℕ) : ℤ) F) + ε)
    {A : Finset (Fin q → ℕ)} (hA : A ⊆ srt v q k) : (#A : ℝ) ≤ r * #(upS v q k A) + ε := by
  classical
  set F := srt v q ((k + 1 : ℕ) : ℤ) \ upS v q k A with hF
  have hU : upS v q k A ⊆ srt v q ((k + 1 : ℕ) : ℤ) := filter_subset _ _
  have h1 := H F sdiff_subset
  have h2 : (#F : ℝ) = p v q ((k + 1 : ℕ) : ℤ) - #(upS v q k A) := by
    rw [hF, card_sdiff_of_subset hU, Nat.cast_sub (card_le_card hU)]; rfl
  have e : (((k + 1 : ℕ) : ℤ) - 1) = k := by push_cast; ring
  have h3 : loS v q ((k + 1 : ℕ) : ℤ) F ⊆ srt v q k \ A := by
    intro y hy
    obtain ⟨h4, x, hx, hyx⟩ := mem_filter.1 hy
    rw [e] at h4
    refine mem_sdiff.2 ⟨h4, fun hyA => ?_⟩
    obtain ⟨h5, h6⟩ := mem_sdiff.1 hx
    exact h6 (mem_filter.2 ⟨h5, y, hyA, hyx⟩)
  have h4 : (#(loS v q ((k + 1 : ℕ) : ℤ) F) : ℝ) ≤ p v q k - #A := by
    have := card_le_card h3
    rw [card_sdiff_of_subset hA] at this
    have h5 := card_le_card hA
    have : (#(loS v q ((k + 1 : ℕ) : ℤ) F) : ℝ) ≤ ((#(srt v q k) - #A : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub h5] at this
  rw [h2] at h1
  linarith [mul_sub r (p v q ((k + 1 : ℕ) : ℤ)) (#(upS v q k A) : ℝ)]

theorem sp_of_lo {v q k : ℕ} {r ε : ℝ} (hr : r * p v q ((k + 1 : ℕ) : ℤ) = p v q k) (hr1 : r ≤ 1)
    (hε : 2 * ε < 1)
    (H : ∀ F ⊆ srt v q ((k + 1 : ℕ) : ℤ), r * #F ≤ #(loS v q ((k + 1 : ℕ) : ℤ) F) + ε) :
    SP v q k := by
  intro A hA F hF hFA
  have h1 := up_of_lo hr H hA
  have h2 := H F hF
  have h3 : (#F : ℝ) ≤ #(upS v q k A) := by exact_mod_cast hFA
  have h4 : (1 - r) * (#F : ℝ) ≤ (1 - r) * #(upS v q k A) := mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : (#A : ℝ) + #F < #(upS v q k A) + #(loS v q ((k + 1 : ℕ) : ℤ) F) + 1 := by linarith
  have h6 : #A + #F < #(upS v q k A) + #(loS v q ((k + 1 : ℕ) : ℤ) F) + 1 := by exact_mod_cast h5
  omega

/-- **The step property** at all levels from a constant one up to the middle. -/
theorem sp_up (f : ℕ) (hf : 2 ≤ f) : ∃ i₀ : ℕ, ∀ n i : ℕ, i₀ ≤ i → i₀ ≤ n → 2 * (i + 1) ≤ (f + 3) * n →
    SP n (f + 3) i := by
  obtain ⟨C, hC, n0, H⟩ := lo_all f hf
  refine ⟨max (max n0 1) (⌈2 * C⌉₊ + 1), fun n i hi hn h2 => ?_⟩
  have key : ∀ v : ℕ, max (max n0 1) (⌈2 * C⌉₊ + 1) ≤ v → v ≤ i + 1 → 2 * (i + 1) ≤ (f + 3) * v →
      SP v (f + 3) i := by
    intro v hv hvi h2v
    have m1 : n0 ≤ v := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hv
    have m2 : 1 ≤ v := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hv
    have m3 : 2 * C < v := by
      have : ⌈2 * C⌉₊ + 1 ≤ v := le_trans (le_max_right _ _) hv
      calc 2 * C ≤ ⌈2 * C⌉₊ := Nat.le_ceil _
        _ < v := by exact_mod_cast this
    have hvp : (0 : ℝ) < v := by exact_mod_cast m2
    have h3 := H v m1 ((i + 1 : ℕ) : ℤ) (by exact_mod_cast hvi) (by exact_mod_cast h2v)
    have e : (((i + 1 : ℕ) : ℤ) - 1) = i := by push_cast; ring
    rw [e] at h3
    have hp : 0 < p v (f + 3) ((i + 1 : ℕ) : ℤ) :=
      p_pos (Int.natCast_nonneg _) (by
        have : ((i + 1 : ℕ)) ≤ (f + 3) * v := by omega
        exact_mod_cast this)
    refine sp_of_lo (r := p v (f + 3) i / p v (f + 3) ((i + 1 : ℕ) : ℤ)) (ε := C / v) ?_ ?_ ?_ h3
    · field_simp
    · rw [div_le_one hp]; exact p_mono (by omega)
    · rw [← mul_div_assoc, div_lt_one hvp]; exact m3
  rcases le_total n (i + 1) with h | h
  · exact key n hn h h2
  · exact sp_congr le_rfl h (key (i + 1) (hi.trans (Nat.le_succ _)) le_rfl (by nlinarith))

/-- states exist at every level above a constant one -/
theorem st_exists (f : ℕ) (hf : 2 ≤ f) : ∃ i₀ : ℕ, ∀ n i : ℕ, i₀ ≤ i → i₀ ≤ n → 2 * i ≤ (f + 3) * n →
    ∃ P, St (f + 3) n i P := by
  obtain ⟨i0, H⟩ := sp_up f hf
  exact ⟨i0, fun n i hi hn h2 => st_all (fun j hj hj2 => H n j hj hn hj2) i hi h2⟩

end StanleyLmn
