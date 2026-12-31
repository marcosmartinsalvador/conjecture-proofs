import conjectures.permutation_discrepancy.Bound

/-! The two parts of the claim. -/

namespace PermDisc

lemma lower_pow {m h k n : ℕ} (hk : 3 ^ (m + 1) ≤ k) (hn : 3 ^ m * 3 ^ h ≤ n) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ D : ℝ, Balanced π D → (h : ℝ) * 3 ^ m ≤ 549 * D ^ 2 := by
  classical
  let T := tern m h
  letI := T.fin
  letI := T.dec
  obtain ⟨ι⟩ : Nonempty ((V m × T.Q) ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, T.card]; simpa [ZMod.card] using hn)
  obtain ⟨φ⟩ : Nonempty ((V m × ZMod 3) ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    rwa [← pow_succ])
  choose P hP using fun j : V m × ZMod 3 => exists_perm_part ι (rank T j.1 j.2) (rank_inj T _ _)
  haveI : Nonempty (V m × ZMod 3) := ⟨(0, 0)⟩
  refine ⟨fun j => P (Function.invFun φ j), ?_⟩
  rintro D ⟨x, hx, hD⟩
  have hD' : ∀ j i, |(prefixSum (P j) x i : ℝ)| ≤ D := by
    intro j i
    have := hD (φ j) i
    have h1 : Function.invFun φ (φ j) = j := Function.leftInverse_invFun φ.injective j
    simpa only [h1] using this
  refine core T (fun z q => x (ι (z, q))) (fun z q => ?_) ((abs_nonneg _).trans (hD' (0, 0) 0)) fun a i θ => ?_
  · rcases hx (ι (z, q)) with h | h <;> rw [h] <;> decide
  · obtain ⟨l, hl⟩ := hP (a, i) θ
    have := hD' (a, i) l
    rw [← hl x] at this
    exact this

lemma lower (k n : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n) : ∃ π : Fin k → Equiv.Perm (Fin n), ∀ D : ℝ,
    Balanced π D → 1 / 122 * √(k * (1 + Real.log (n / k))) ≤ D := by
  set m := Nat.log 3 (k / 3) with hm
  have hb1 : 3 ^ m ≤ k / 3 := Nat.pow_log_le_self 3 (by omega)
  have hb2 : k / 3 < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hb3 : k < 9 * 3 ^ m := by rw [pow_succ] at hb2; omega
  have hb4 : 3 * 3 ^ m ≤ k := by omega
  have hb : 0 < 3 ^ m := by positivity
  have hn3 : 3 ≤ n / 3 ^ m := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  set h := Nat.log 3 (n / 3 ^ m) with hh
  have hh1 : 1 ≤ h := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by simpa using hn3)
  have hn1 : 3 ^ m * 3 ^ h ≤ n := by
    have := Nat.pow_log_le_self 3 (show n / 3 ^ m ≠ 0 by omega)
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hb).mp this
  have hn2 : n < 3 ^ h * k := by
    have h1 : n / 3 ^ m < 3 ^ (h + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 := (Nat.div_lt_iff_lt_mul hb).mp h1
    calc n < 3 ^ (h + 1) * 3 ^ m := h2
      _ = 3 ^ h * (3 * 3 ^ m) := by ring
      _ ≤ 3 ^ h * k := Nat.mul_le_mul_left _ hb4
  obtain ⟨π, hπ⟩ := lower_pow (k := k) (by rw [pow_succ]; omega) hn1
  refine ⟨π, fun D hD => ?_⟩
  have h1 := hπ D hD
  have hD0 : 0 ≤ D := by
    obtain ⟨x, -, hx⟩ := hD
    exact (abs_nonneg _).trans (hx ⟨0, by omega⟩ 0)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hh0 : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hl : Real.log (n / k) ≤ h * 2 := by
    have e1 : (n : ℝ) / k ≤ 3 ^ h := by
      rw [div_le_iff₀ hk0]; exact_mod_cast hn2.le
    calc Real.log (n / k) ≤ Real.log (3 ^ h) := Real.log_le_log (by positivity) e1
      _ = h * Real.log 3 := Real.log_pow _ _
      _ ≤ h * 2 := by
        gcongr
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        linarith
  have h2 : k * (1 + Real.log (n / k)) ≤ (122 * D) ^ 2 := by
    have hk1 : (k : ℝ) ≤ 9 * 3 ^ m := by exact_mod_cast hb3.le
    calc k * (1 + Real.log (n / k)) ≤ k * (3 * h) := by gcongr; linarith
      _ ≤ 9 * 3 ^ m * (3 * h) := by gcongr
      _ = 27 * (h * 3 ^ m) := by ring
      _ ≤ 27 * (549 * D ^ 2) := by gcongr
      _ ≤ (122 * D) ^ 2 := by nlinarith [sq_nonneg D]
  have h3 : √(k * (1 + Real.log (n / k))) ≤ 122 * D := (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by linarith))
  linarith

lemma no_sum : ¬ ∃ C : ℝ, ∀ k n : ℕ, 1 ≤ k → k ≤ n → ∀ π : Fin k → Equiv.Perm (Fin n), Balanced π (C * (√k + Real.log n)) := by
  rintro ⟨C, hC⟩
  obtain ⟨R, hR⟩ := exists_nat_gt (max 2 ((976 * |C|) ^ 2))
  have hR2 : (2 : ℝ) < R := (le_max_left _ _).trans_lt hR
  have hRC : (976 * |C|) ^ 2 < R := (le_max_right _ _).trans_lt hR
  have hR3 : 3 ≤ R := by
    have : (2 : ℕ) < R := by exact_mod_cast hR2
    omega
  have hk : 3 ≤ R ^ 2 := by nlinarith
  have hkn : R ^ 2 ≤ R ^ 2 * 3 ^ R := Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨π, hπ⟩ := lower (R ^ 2) (R ^ 2 * 3 ^ R) hk hkn
  have h1 := hπ _ (hC _ _ (by omega) hkn π)
  have hR0 : (0 : ℝ) < R := by linarith
  have hl3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le
  have hl3' : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    linarith
  have hlR : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR0).trans (by linarith)
  have e1 : √((R ^ 2 : ℕ) : ℝ) = R := by push_cast; exact Real.sqrt_sq hR0.le
  have e2 : Real.log ((R ^ 2 * 3 ^ R : ℕ) : ℝ) = 2 * Real.log R + R * Real.log 3 := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have e3 : Real.log (((R ^ 2 * 3 ^ R : ℕ) : ℝ) / ((R ^ 2 : ℕ) : ℝ)) = R * Real.log 3 := by
    push_cast
    rw [mul_div_cancel_left₀ _ (by positivity), Real.log_pow]
  rw [e1, e2, e3] at h1
  have h2 : (R : ℝ) * √R ≤ √(((R ^ 2 : ℕ) : ℝ) * (1 + R * Real.log 3)) := by
    rw [show (R : ℝ) * √R = √((R : ℝ) ^ 2 * R) by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR0.le]]
    apply Real.sqrt_le_sqrt
    push_cast
    gcongr
    nlinarith
  have h3 : C * (R + (2 * Real.log R + R * Real.log 3)) ≤ |C| * (5 * R) := by
    have h4 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have h5 : 0 ≤ (R : ℝ) + (2 * Real.log R + R * Real.log 3) := by positivity
    calc _ ≤ |C| * (R + (2 * Real.log R + R * Real.log 3)) := mul_le_mul_of_nonneg_right (le_abs_self C) h5
      _ ≤ _ := by gcongr; nlinarith
  have h5 : 976 * |C| < √(R : ℝ) := Real.lt_sqrt_of_sq_lt hRC
  have h6 : (R : ℝ) * √R ≤ R * (610 * |C|) := by nlinarith [h1.trans h3]
  have h7 := le_of_mul_le_mul_left h6 hR0
  linarith [abs_nonneg C]

end PermDisc

theorem result : Claim := ⟨⟨1 / 122, by norm_num, PermDisc.lower⟩, PermDisc.no_sum⟩
