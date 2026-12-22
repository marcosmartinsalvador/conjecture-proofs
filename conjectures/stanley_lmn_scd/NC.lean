import conjectures.stanley_lmn_scd.NmpS
import conjectures.stanley_lmn_scd.Iso
import conjectures.stanley_lmn_scd.Tight

/-!
# All sets of increasing tuples when there is no ceiling
-/

namespace StanleyLmn

open Finset

theorem srt_eq {v v' q k : ℕ} (h : k ≤ v) (h' : k ≤ v') : srt v q k = srt v' q k := by
  ext w
  rw [mem_srt, mem_srt]
  have key : ((∑ a, w a : ℕ) : ℤ) = k → ∀ a, w a ≤ k := by
    intro hs a
    have : w a ≤ ∑ a, w a := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
    omega
  constructor
  · rintro ⟨-, h2, h3⟩; exact ⟨fun a => (key h2 a).trans h', h2, h3⟩
  · rintro ⟨-, h2, h3⟩; exact ⟨fun a => (key h2 a).trans h, h2, h3⟩

theorem upS_eq {v v' q k : ℕ} (h : k < v) (h' : k < v') (A : Finset (Fin q → ℕ)) :
    upS v q k A = upS v' q k A := by
  unfold upS
  have := srt_eq (q := q) (k := k + 1) (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h')
  push_cast at this
  rw [this]

theorem card_srt_le (v e : ℕ) (k : ℤ) : (#(srt v (e + 3) k) : ℝ) ≤ ((v : ℝ) + 1) ^ (e + 2) := by
  refine le_trans ?_ (Q_le v (e + 2) k)
  rw [← card_cube]
  exact_mod_cast card_le_card (filter_subset _ _)

/-- constant -/
def Cst {q : ℕ} (A : Finset (Fin q → ℕ)) : Prop := ∀ y ∈ A, ∃ b : ℕ, y = fun _ => b

theorem one_le_of_not_cst {s v : ℕ} {k : ℤ} (hkv : k < v) {A : Finset (Fin (s + 3) → ℕ)}
    (hA : A ⊆ srt v (s + 3) k) (hc : ¬ Cst A) : #A + 1 ≤ #(upS v (s + 3) k A) := by
  by_contra h
  exact hc (tight hkv hA (by omega))

/-- the ratio of neighbouring levels without ceiling -/
theorem ratio_nc (e : ℕ) : ∃ c > 0, ∃ v₀ : ℕ, ∀ k : ℕ, v₀ ≤ k →
    c / ((k + 1 : ℕ) : ℝ) ≤ Q (k + 1) (e + 3) (k + 1) / Q (k + 1) (e + 3) k - 1 := by
  obtain ⟨c0, hc0, v0, H0⟩ := Q_mid (e + 1) (1 / 2) (by norm_num)
  refine ⟨c0 / 2 ^ (e + 2), by positivity, max v0 1, fun k hk => ?_⟩
  have hk0 : v0 ≤ k + 1 := (le_max_left _ _).trans (hk.trans (Nat.le_succ _))
  set v : ℕ := k + 1 with hv
  have hv1 : (1 : ℝ) ≤ v := by rw [hv]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hkz : ((k : ℤ) + 1) = (v : ℤ) := by rw [hv]; push_cast; rfl
  have h1 := Q_diff v (e + 2) (k : ℤ)
  have h2 : Q v (e + 2) ((k : ℤ) - v) = 0 := Q_neg _ _ (by omega)
  have hen : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h3 : c0 * (v : ℝ) ^ (e + 1) ≤ Q v (e + 2) ((k : ℤ) + 1) := by
    refine H0 v hk0 _ ?_ ?_
    · rw [hkz]; push_cast; linarith
    · rw [hkz]; push_cast; nlinarith [mul_nonneg hen (by linarith : (0 : ℝ) ≤ v)]
  have h4 : 0 < Q v (e + 3) (k : ℤ) := Q_pos _ _ (by omega) (by push_cast; nlinarith)
  have h5 : Q v (e + 3) (k : ℤ) ≤ 2 ^ (e + 2) * (v : ℝ) ^ (e + 2) := by
    refine (Q_le v (e + 2) k).trans ?_
    rw [← mul_pow]; gcongr; linarith
  have h6 : Q v (e + 3) ((k : ℤ) + 1) / Q v (e + 3) k - 1
      = Q v (e + 2) ((k : ℤ) + 1) / Q v (e + 3) k := by
    rw [div_sub_one h4.ne']
    congr 1
    rw [h2] at h1
    have : Q v (e + 3) ((k : ℤ) + 1) - Q v (e + 3) k = Q v (e + 2) ((k : ℤ) + 1) - 0 := h1
    linarith
  rw [h6, div_div, div_le_div_iff₀ (by positivity) h4]
  have hvp : (0 : ℝ) < v := by linarith
  calc c0 * Q v (e + 3) k ≤ c0 * (2 ^ (e + 2) * (v : ℝ) ^ (e + 2)) :=
        mul_le_mul_of_nonneg_left h5 hc0.le
    _ = c0 * (v : ℝ) ^ (e + 1) * (2 ^ (e + 2) * v) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)

theorem nc_small (e : ℕ) : ∃ c > 0, ∀ k : ℕ, ∀ A ⊆ srt (k + 1) (e + 3) k, ¬ Cst A →
    2 * ((e + 3).factorial * #A) ≤ (k / ((e + 3) * (e + 3))) ^ (e + 2) →
    c * ((#A : ℝ) + 1) ≤ ((k : ℝ) + 1) * (#(upS (k + 1) (e + 3) k A) - #A) := by
  set q := e + 3 with hq
  set cf : ℝ := cw (e + 1) with hcf
  have hcfp : 0 < cf := cw_pos _
  have hqp : (0 : ℝ) < q := by rw [hq]; positivity
  set C4 : ℝ := 2 * (q * (q * q.factorial)) with hC4
  have hC4p : 0 < C4 := by rw [hC4]; have := Nat.factorial_pos q; positivity
  refine ⟨min (1 / 2) (cf / (4 * C4)), by positivity, fun k A hA hcst hsm => ?_⟩
  set c : ℝ := min (1 / 2) (cf / (4 * C4)) with hc
  have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs1 : (1 : ℝ) ≤ #(upS (k + 1) (e + 3) k A) - #A := by
    have := one_le_of_not_cst (by push_cast; linarith) hA hcst
    have : (#A : ℝ) + 1 ≤ #(upS (k + 1) (e + 3) k A) := by exact_mod_cast this
    linarith
  set sA : ℝ := #(upS (k + 1) (e + 3) k A) - #A with hsA
  set R : ℕ := k / (q * q) with hR
  have hRk : q * (q * R) ≤ k := by
    rw [← mul_assoc, hR]; exact Nat.mul_div_le k (q * q)
  have hRkk : R ≤ k := Nat.div_le_self _ _
  have h1 := iso (Nat.lt_succ_self k) hA hsm hRk (by omega)
  have h2 := flow_bound1 (r := e + 1) (v := k + 1) (k := k) (by push_cast; linarith) hA
  have h4 : cf * Per (k + 1) k A - cf ≤ sA := by
    have h3 : (#A : ℝ) + cf * Per (k + 1) k A ≤ #(upS (k + 1) (e + 3) k A) + cf := h2
    rw [hsA]; linarith
  have hcf1 : cf ≤ 1 := cw_le_one _
  have h5 : cf * Per (k + 1) k A / 2 ≤ sA := by linarith
  have h6 : (#A : ℝ) ≤ C4 * k * Per (k + 1) k A := by
    have h7 : (#A : ℝ) ≤ 2 * R * (q * (q * (q.factorial * Per (k + 1) k A))) := by
      exact_mod_cast h1
    have h8 : (R : ℝ) ≤ k := by exact_mod_cast hRkk
    have h9 : (0 : ℝ) ≤ q * (q * (q.factorial * Per (k + 1) k A)) := by positivity
    calc (#A : ℝ) ≤ _ := h7
      _ = 2 * (q * (q * (q.factorial * Per (k + 1) k A))) * R := by ring
      _ ≤ 2 * (q * (q * (q.factorial * Per (k + 1) k A))) * k :=
          mul_le_mul_of_nonneg_left h8 (by linarith)
      _ = _ := by rw [hC4]; ring
  have h7 : cf / (4 * C4) * #A ≤ ((k : ℝ) + 1) * sA / 2 := by
    have hP0 : (0 : ℝ) ≤ Per (k + 1) k A := Nat.cast_nonneg _
    calc cf / (4 * C4) * #A ≤ cf / (4 * C4) * (C4 * k * Per (k + 1) k A) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = k * (cf * Per (k + 1) k A / 2) / 2 := by field_simp; ring
      _ ≤ (k + 1) * sA / 2 := by
          have : (k : ℝ) * (cf * Per (k + 1) k A / 2) ≤ (k + 1) * sA :=
            mul_le_mul (by linarith) h5 (by positivity) (by linarith)
          linarith
  have h8 : 1 / 2 * 1 ≤ ((k : ℝ) + 1) * sA / 2 := by nlinarith
  calc c * ((#A : ℝ) + 1) = c * #A + c * 1 := by ring
    _ ≤ cf / (4 * C4) * #A + 1 / 2 * 1 := by
        gcongr
        · exact min_le_right _ _
        · exact min_le_left _ _
    _ ≤ _ := by linarith

theorem nc_large (e : ℕ) : ∃ c > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ A ⊆ srt (k + 1) (e + 3) k,
    (k / ((e + 3) * (e + 3))) ^ (e + 2) < 2 * ((e + 3).factorial * #A) →
    c * ((#A : ℝ) + 1) ≤ ((k : ℝ) + 1) * (#(upS (k + 1) (e + 3) k A) - #A) := by
  obtain ⟨c1, hc1, v1, H1⟩ := ratio_nc e
  obtain ⟨C, hC, v2, H2⟩ := nmpS e (1 / 2) (by norm_num)
  set M : ℝ := 2 * ((e + 3).factorial : ℝ) with hM
  have hM1 : 0 < M := by rw [hM]; have := Nat.factorial_pos (e + 3); positivity
  set q : ℝ := (e : ℝ) + 3 with hq
  have hen : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hqp : (0 : ℝ) < q := by rw [hq]; positivity
  set c2 : ℝ := (1 / (4 * q ^ 2)) ^ (e + 2) / M with hc2
  have hc2p : 0 < c2 := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, max (2 * C / (c1 * c2)) (2 * q ^ 2) ≤ K := exists_nat_ge _
  refine ⟨c1 / 4, by positivity, max (max v1 v2) (max K 1), fun k hkk A hA hbg => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hkk
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := hkk
  simp only [max_le_iff] at hK
  have hKk : (K : ℝ) ≤ k := by exact_mod_cast w3
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast w4
  have hAn : (0 : ℝ) ≤ #A := Nat.cast_nonneg _
  have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set v : ℕ := k + 1 with hv
  have hvk : (v : ℝ) = k + 1 := by rw [hv]; push_cast; rfl
  have hvp : (0 : ℝ) < v := by linarith
  -- `A` is large
  have h4 : c2 * (v : ℝ) ^ (e + 2) ≤ #A := by
    set R : ℕ := k / ((e + 3) * (e + 3)) with hR
    have h5 : (R : ℝ) ^ (e + 2) ≤ M * #A := by
      have h := (Nat.cast_lt (α := ℝ)).2 hbg
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul] at h
      push_cast at h
      rw [hM]; linarith
    have hR2 : (k : ℝ) / (2 * q ^ 2) ≤ R := by
      have h1 : k < (e + 3) * (e + 3) * (R + 1) := by
        rw [hR]; exact Nat.lt_mul_div_succ k (by positivity)
      have h2 : (k : ℝ) < q * q * (R + 1) := by rw [hq]; exact_mod_cast h1
      have h3 := hK.2.trans hKk
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h6 : 1 / (4 * q ^ 2) * v ≤ R := by
      refine le_trans ?_ hR2
      rw [hvk, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg q]
    have h7 : (1 / (4 * q ^ 2) * v) ^ (e + 2) ≤ (R : ℝ) ^ (e + 2) := by gcongr
    rw [mul_pow] at h7
    rw [hc2, div_mul_eq_mul_div, div_le_iff₀ hM1]
    linarith
  have r1 : 1 / 2 * (v : ℝ) ≤ ((k : ℤ) : ℝ) := by rw [hvk]; push_cast; linarith
  have r2 : ((k : ℤ) : ℝ) ≤ ((e : ℝ) + 3 - 1 / 2) * v := by
    rw [hvk]; push_cast; have := mul_nonneg hen hkn; linarith
  have h1 := H2 v (w2.trans (Nat.le_succ k)) k r1 r2 A hA
  have h2 := H1 k w1
  have h3 : (1 + c1 / v) * #A ≤ #(upS v (e + 3) k A) + C * (v : ℝ) ^ e :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hAn) h1
  have h5 : C * (v : ℝ) ^ e ≤ c1 / (2 * v) * #A := by
    have h6 : 2 * C ≤ c1 * c2 * v := by
      have := hK.1.trans hKk
      rw [div_le_iff₀ (by positivity)] at this
      have h7 : 0 < c1 * c2 := by positivity
      rw [hvk]; nlinarith
    have h7 : c1 / (2 * v) * (c2 * (v : ℝ) ^ (e + 2)) ≤ c1 / (2 * v) * #A :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    refine le_trans ?_ h7
    have h8 : c1 / (2 * v) * (c2 * (v : ℝ) ^ (e + 2)) = c1 * c2 * v * (v : ℝ) ^ e / 2 := by
      have e1 : (v : ℝ) ^ (e + 2) = v * v * (v : ℝ) ^ e := by ring
      rw [e1]; field_simp
    rw [h8]
    have := mul_le_mul_of_nonneg_right h6 (by positivity : (0 : ℝ) ≤ (v : ℝ) ^ e)
    linarith
  set sA : ℝ := #(upS v (e + 3) k A) - #A with hsA
  have h6 : c1 / (2 * v) * #A ≤ sA := by
    have h7 : (1 + c1 / v) * #A = #A + 2 * (c1 / (2 * v) * #A) := by field_simp
    rw [hsA]; linarith
  have h7 : c1 / 2 * #A ≤ (k + 1) * sA := by
    have := mul_le_mul_of_nonneg_left h6 hvp.le
    rw [← hvk]
    calc c1 / 2 * #A = v * (c1 / (2 * v) * #A) := by field_simp
      _ ≤ _ := this
  have hA1 : (1 : ℝ) ≤ #A := by
    have : 0 < #A := by
      by_contra h
      have h0 : #A = 0 := by omega
      rw [h0] at hbg; omega
    exact_mod_cast this
  calc c1 / 4 * ((#A : ℝ) + 1) ≤ c1 / 4 * (#A + #A) := by gcongr
    _ = c1 / 2 * #A := by ring
    _ ≤ _ := h7

/-- Without ceiling: a set that is not the constant tuple gains at least `c (|A| + 1) / (k + 1)`. -/
theorem nc (e : ℕ) : ∃ c > 0, ∀ k v : ℕ, k < v → ∀ A ⊆ srt v (e + 3) k, ¬ Cst A →
    c * ((#A : ℝ) + 1) ≤ ((k : ℝ) + 1) * (#(upS v (e + 3) k A) - #A) := by
  obtain ⟨c1, hc1, H1⟩ := nc_small e
  obtain ⟨c2, hc2, k0, H2⟩ := nc_large e
  set B : ℝ := ((k0 : ℝ) + 2) ^ (e + 2) with hB
  have hBp : 0 < B := by positivity
  refine ⟨min (min c1 c2) (1 / (B + 1)), by positivity, fun k v hkv A hA hcst => ?_⟩
  rw [upS_eq hkv (Nat.lt_succ_self k)]
  rw [srt_eq hkv.le (Nat.le_succ k)] at hA
  have hAn : (0 : ℝ) ≤ (#A : ℝ) + 1 := by positivity
  rcases le_or_gt (2 * ((e + 3).factorial * #A)) ((k / ((e + 3) * (e + 3))) ^ (e + 2)) with h | h
  · exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hAn).trans
      (H1 k A hA hcst h)
  rcases le_or_gt k0 k with hk | hk
  · exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hAn).trans
      (H2 k hk A hA h)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hAn).trans ?_
    have hs1 : (1 : ℝ) ≤ #(upS (k + 1) (e + 3) k A) - #A := by
      have := one_le_of_not_cst (by push_cast; linarith) hA hcst
      have : (#A : ℝ) + 1 ≤ #(upS (k + 1) (e + 3) k A) := by exact_mod_cast this
      linarith
    have h1 : (#A : ℝ) ≤ B := by
      have h2 : (#A : ℝ) ≤ #(srt (k + 1) (e + 3) k) := by exact_mod_cast card_le_card hA
      refine h2.trans ((card_srt_le _ _ _).trans ?_)
      rw [hB]
      have : (k : ℝ) ≤ k0 := by exact_mod_cast hk.le
      refine pow_le_pow_left₀ (by positivity) ?_ _
      push_cast; linarith
    have hkn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc 1 / (B + 1) * ((#A : ℝ) + 1) ≤ 1 / (B + 1) * (B + 1) := by gcongr
      _ = 1 := by field_simp
      _ ≤ _ := by nlinarith

end StanleyLmn
