import conjectures.angular_resolution.Coarse

/-!
The choice of the numbers: with `m` large, `D = 3 m ^ 60`, `E = 2 m ^ 30`, `N = m ^ 59`.
-/

open Finset

namespace AngRes

theorem SS_le {m : ℕ} (hm : 1 ≤ m) : SS (m ^ 59) (1 / (m : ℝ) ^ 15) ≤ 2041 * (m : ℝ) ^ 16 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 : Real.log m ≤ m := (Real.log_le_sub_one_of_pos hm0).trans (by linarith)
  have h2 : Real.log ((m ^ 59 : ℕ) : ℝ) = 59 * Real.log m := by push_cast; rw [Real.log_pow]; norm_num
  unfold SS
  rw [h2, div_div_eq_mul_div, div_one]
  have h3 : 34 * (m : ℝ) ^ 15 * (1 + 59 * Real.log m) ≤ 34 * (m : ℝ) ^ 15 * (60 * m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : (1 : ℝ) ≤ (m : ℝ) ^ 16 := one_le_pow₀ hm1
  calc _ ≤ (m : ℝ) ^ 16 + 34 * (m : ℝ) ^ 15 * (60 * m) := add_le_add h4 h3
    _ = 2041 * (m : ℝ) ^ 16 := by ring

theorem term1 {m : ℕ} (hm : 1000 ≤ m) :
    3 * ((3 * m ^ 60 : ℕ) : ℝ) * (P1 (m ^ 59) (1 / (m : ℝ) ^ 15) (1 / (m : ℝ) ^ 6) * 2 ^ 3)
      ≤ 1 / 8 := by
  have hm1 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h3 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have h53 : (1 : ℝ) ≤ (m : ℝ) ^ 53 := one_le_pow₀ (by linarith)
  have h2 : (1000 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by gcongr
  have h6 : 1 / (m : ℝ) ^ 6 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
  have a1 : 48 * (1 / (m : ℝ) ^ 6) ^ 2 / (1 / (m : ℝ) ^ 15) + 3 * (1 / (m : ℝ) ^ 6) + 18 ≤
      69 * (m : ℝ) ^ 3 := by
    have : 48 * (1 / (m : ℝ) ^ 6) ^ 2 / (1 / (m : ℝ) ^ 15) = 48 * (m : ℝ) ^ 3 := by
      field_simp
    rw [this]; linarith
  have a2 : 2 * (1 / (m : ℝ) ^ 6) * (m : ℝ) ^ 59 + 1 ≤ 3 * (m : ℝ) ^ 53 := by
    have : 2 * (1 / (m : ℝ) ^ 6) * (m : ℝ) ^ 59 = 2 * (m : ℝ) ^ 53 := by field_simp
    rw [this]; linarith
  unfold P1
  push_cast
  calc _ ≤ 3 * (3 * (m : ℝ) ^ 60) * (69 * (m : ℝ) ^ 3 / (m : ℝ) ^ 59 *
        (3 * (m : ℝ) ^ 53 / (m : ℝ) ^ 59) * 2 ^ 3) := by gcongr
    _ = 14904 / (m : ℝ) ^ 2 := by field_simp; ring
    _ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem term2 {m : ℕ} (hm : 1000 ≤ m) :
    4 * (((3 * m ^ 60 : ℕ) : ℝ) * ((2 * m ^ 30 : ℕ) : ℝ)) *
      (17 * SS (m ^ 59) (1 / (m : ℝ) ^ 15) / ((m ^ 59 : ℕ) : ℝ) ^ 2 * 2 ^ 4) ≤ 1 / 8 := by
  have hm1 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 := SS_le (m := m) (by omega)
  have h2 : (1000 : ℝ) ^ 12 ≤ (m : ℝ) ^ 12 := by gcongr
  push_cast
  calc _ ≤ 4 * (3 * (m : ℝ) ^ 60 * (2 * (m : ℝ) ^ 30)) *
        (17 * (2041 * (m : ℝ) ^ 16) / ((m : ℝ) ^ 59) ^ 2 * 2 ^ 4) := by gcongr
    _ = 13323648 / (m : ℝ) ^ 12 := by field_simp; ring
    _ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem term3 {m : ℕ} (hm : 1000 ≤ m) :
    4 * (((3 * m ^ 60 : ℕ) : ℝ) * ((2 * m ^ 30 : ℕ) : ℝ)) *
      ((17 / ((m ^ 59 : ℕ) : ℝ)) ^ 2 * 2 ^ 4) ≤ 1 / 8 := by
  have hm1 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h2 : (1000 : ℝ) ^ 28 ≤ (m : ℝ) ^ 28 := by gcongr
  push_cast
  calc _ = 110976 / (m : ℝ) ^ 28 := by field_simp; ring
    _ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem term4 {m : ℕ} (hm : 1000 ≤ m) :
    6 * (((3 * m ^ 60 : ℕ) : ℝ) * ((3 * m ^ 60 : ℕ) : ℝ) * ((2 * m ^ 30 : ℕ) : ℝ)) *
      (17 / ((m ^ 59 : ℕ) : ℝ) *
        (17 * SS (m ^ 59) (1 / (m : ℝ) ^ 15) / ((m ^ 59 : ℕ) : ℝ) ^ 2) * 2 ^ 6) ≤ 1 / 8 := by
  have hm1 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 := SS_le (m := m) (by omega)
  have h2 : (1000 : ℝ) ^ 11 ≤ (m : ℝ) ^ 11 := by gcongr
  push_cast
  calc _ ≤ 6 * (3 * (m : ℝ) ^ 60 * (3 * (m : ℝ) ^ 60) * (2 * (m : ℝ) ^ 30)) *
        (17 / (m : ℝ) ^ 59 * (17 * (2041 * (m : ℝ) ^ 16) / ((m : ℝ) ^ 59) ^ 2) * 2 ^ 6) := by gcongr
    _ = 4077036288 / (m : ℝ) ^ 11 := by field_simp; ring
    _ ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem term5 {m : ℕ} (hm : 1000 ≤ m) :
    (((3 * m ^ 60).choose (1632 * m) : ℕ) + 2 * (((3 * m ^ 60 : ℕ) : ℝ) *
      ((3 * m ^ 60).choose (1632 * m - 1) : ℕ))) *
      ((17 / ((m ^ 59 : ℕ) : ℝ)) ^ (1632 * m) * 2 ^ (2 * (1632 * m) + 1)) ≤ 1 / 2 := by
  have hm1 : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  obtain ⟨s, hs⟩ : ∃ s, 1632 * m = s + 1 := ⟨1632 * m - 1, by omega⟩
  have hsr : (s : ℝ) + 1 = 1632 * m := by exact_mod_cast hs.symm
  set K : ℕ := 3 * m ^ 60 with hK
  have hKr : (K : ℝ) = 3 * (m : ℝ) ^ 60 := by rw [hK]; push_cast; ring
  have c1 : ((K.choose (s + 1) : ℕ) : ℝ) ≤ (K : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) :=
    Nat.choose_le_pow_div _ _
  have c2 : ((K.choose s : ℕ) : ℝ) ≤ (K : ℝ) ^ s / (s.factorial : ℝ) := Nat.choose_le_pow_div _ _
  have hf : ((s + 1).factorial : ℝ) = (s + 1) * (s.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf0 : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast s.factorial_pos
  have c3 : (K : ℝ) * ((K.choose s : ℕ) : ℝ) ≤
      (s + 1) * ((K : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)) := by
    calc _ ≤ (K : ℝ) * ((K : ℝ) ^ s / (s.factorial : ℝ)) := by gcongr
      _ = _ := by rw [hf]; field_simp; ring
  rw [hs, Nat.add_sub_cancel]
  have e1 : (17 / ((m ^ 59 : ℕ) : ℝ)) ^ (s + 1) * 2 ^ (2 * (s + 1) + 1) * (K : ℝ) ^ (s + 1) =
      2 * ((816 * m : ℝ) ^ (s + 1) * (1 / 4) ^ (s + 1)) := by
    rw [pow_succ 2, pow_mul, ← mul_pow]
    have : (17 / ((m ^ 59 : ℕ) : ℝ)) * 2 ^ 2 * K = 816 * m * (1 / 4) := by
      rw [hKr]; push_cast; field_simp; ring
    rw [← this, mul_pow, mul_pow]; ring
  have e2 : (816 * m : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) ≤ Real.exp (816 * m) :=
    Real.pow_div_factorial_le_exp _ (by positivity) _
  have e3 : Real.exp (816 * m) ≤ 4 ^ (816 * m) := by
    have : Real.exp (816 * m) = Real.exp 1 ^ (816 * m) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have e4 : (1 / 4 : ℝ) ^ (s + 1) = (1 / 4) ^ (816 * m) * (1 / 4) ^ (816 * m) := by
    rw [← pow_add, ← hs]; congr 1; ring
  have e5 : (4 : ℝ) ^ (816 * m) * (1 / 4) ^ (816 * m) = 1 := by rw [← mul_pow]; norm_num
  have e6 : (816 * m : ℝ) ^ 2 ≤ 4 ^ (816 * m) := by
    have h1 : ((816 * m : ℕ) : ℝ) ≤ (2 : ℝ) ^ (816 * m) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := 816 * m)).le
    push_cast at h1
    calc (816 * m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (816 * m)) ^ 2 := by gcongr
      _ = 4 ^ (816 * m) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e7 : (1 / 4 : ℝ) ^ (816 * m) ≤ 1 / (816 * m) ^ 2 := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) e6
  have e8 : (816 * m : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) * (1 / 4) ^ (s + 1) ≤
      1 / (816 * m) ^ 2 := by
    calc _ ≤ 4 ^ (816 * m) * ((1 / 4) ^ (816 * m) * (1 / 4) ^ (816 * m)) := by
          rw [e4]; gcongr; exact e2.trans e3
      _ = (1 / 4 : ℝ) ^ (816 * m) := by rw [← mul_assoc, e5, one_mul]
      _ ≤ _ := e7
  calc _ ≤ ((K : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) +
        2 * ((s + 1) * ((K : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ)))) *
        ((17 / ((m ^ 59 : ℕ) : ℝ)) ^ (s + 1) * 2 ^ (2 * (s + 1) + 1)) := by gcongr
    _ = (1 + 2 * (s + 1)) / ((s + 1).factorial : ℝ) *
        ((17 / ((m ^ 59 : ℕ) : ℝ)) ^ (s + 1) * 2 ^ (2 * (s + 1) + 1) * (K : ℝ) ^ (s + 1)) := by ring
    _ = 2 * (1 + 2 * (s + 1)) *
        ((816 * m : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) * (1 / 4) ^ (s + 1)) := by
          rw [e1]; ring
    _ ≤ 2 * (1 + 2 * (s + 1)) * (1 / (816 * m) ^ 2) := by gcongr
    _ = (2 * (1 + 3264 * m)) / (816 * m) ^ 2 := by rw [hsr]; ring
    _ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 := mul_le_mul_of_nonneg_right hm1 hm0.le
        have h2 : (816 * (m : ℝ)) ^ 2 = 665856 * (m * m) := by ring
        rw [h2]; linarith

theorem load_le {m : ℕ} (hm : 1000 ≤ m) :
    Load (3 * m ^ 60) (2 * m ^ 30) (m ^ 59) (1632 * m) (1 / (m : ℝ) ^ 15) (1 / (m : ℝ) ^ 6) ≤ 1 := by
  unfold Load
  linarith [term1 hm, term2 hm, term3 hm, term4 hm, term5 hm]

end AngRes
