import conjectures.tilted_r_polynomial_comparison.AfTube2
import conjectures.tilted_r_polynomial_comparison.AfLen2

/-!
# Tube elements, part 3: reflections out of a tube

* Normal form relative to a tube: every reflection is `affRefl n (x i) (x j + m n)` with
  `i < j` (`isAffRefl_tube_normal`), and `T(x, z, ν) · affRefl n (x i) (x j + m n)` is again a
  tube element (`tubeEl_mul_affRefl`).
* Step records `st : Bool × PosRoot n × ℕ` (`true` = X-step with multiplicity `c`,
  `false` = Z-step with multiplicity `d`): `tubeStepRefl`, `tubeStepNext`,
  `tubeEl_mul_tubeStepRefl`.
* Classification (`tube_up_classify`): out of an affine tube with strictly decreasing levels,
  every reflection that raises the length is the reflection of a step record satisfying the
  "goes up" condition `tubeStepUp` (X: `x i < x j → c ≥ 1`; Z: `z j < z i → d ≥ 1`). The
  direction comes from `affLen_mul_affRefl_lt_iff` (`AfLen2.lean`).
-/

open Finset

namespace TiltedCore

variable {n : ℕ}

/-! ## Affine transpositions -/

theorem affRefl_add_mul (a b k : ℤ) : affRefl n (a + k * n) (b + k * n) = affRefl n a b := by
  by_cases hab : a % (n : ℤ) = b % (n : ℤ)
  · rw [affRefl_of_emod_eq hab, affRefl_of_emod_eq]
    rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right, hab]
  · have hab' : ¬ (a + k * n) % (n : ℤ) = (b + k * n) % (n : ℤ) := by
      rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]; exact hab
    ext p
    rw [affRefl_apply hab, affRefl_apply hab']
    unfold affReflFun
    rw [Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]
    split_ifs <;> ring

theorem exists_affRefl_of_isAffRefl (hn : 2 ≤ n) {t : Equiv.Perm ℤ} (ht : IsAffRefl n t) :
    ∃ a b : ℤ, ¬ a % (n : ℤ) = b % (n : ℤ) ∧ t = affRefl n a b := by
  obtain ⟨a, b, hab, e⟩ := (isAffRefl_iff hn t).1 ht
  exact ⟨a, b, hab, e⟩

theorem emod_fin_add_mul (j : Fin n) (m : ℤ) :
    (((j : ℕ) : ℤ) + m * n) % (n : ℤ) = ((j : ℕ) : ℤ) := by
  rw [Int.add_mul_emod_self_right, natCast_emod_fin]

theorem tube_refl_incongr (x : Perm n) {i j : Fin n} (hij : i ≠ j) (m : ℤ) :
    ¬ ((x i : ℕ) : ℤ) % (n : ℤ) = (((x j : ℕ) : ℤ) + m * n) % (n : ℤ) := by
  rw [emod_fin_add_mul, natCast_emod_fin, Nat.cast_inj, Fin.val_inj]
  exact fun e => hij (x.injective e)

/-- Normal form: `affRefl n a b = affRefl n (x i) (x j + m n)` with `i < j`. -/
theorem affRefl_tube_normal (hn : 0 < n) (x : Perm n) {a b : ℤ}
    (hab : ¬ a % (n : ℤ) = b % (n : ℤ)) :
    ∃ i j : Fin n, i < j ∧ ∃ m : ℤ,
      affRefl n a b = affRefl n ((x i : ℕ) : ℤ) ((x j : ℕ) + m * n) := by
  obtain ⟨qa, ra, rfl⟩ := exists_window_decomp hn a
  obtain ⟨qb, rb, rfl⟩ := exists_window_decomp hn b
  have hr : ra ≠ rb := by
    intro e; apply hab; rw [e, Int.add_mul_emod_self_right, Int.add_mul_emod_self_right]
  have e1 : affRefl n (((ra : ℕ) : ℤ) + qa * n) (((rb : ℕ) : ℤ) + qb * n) =
      affRefl n ((ra : ℕ) : ℤ) (((rb : ℕ) : ℤ) + (qb - qa) * n) := by
    rw [← affRefl_add_mul ((ra : ℕ) : ℤ) (((rb : ℕ) : ℤ) + (qb - qa) * n) qa]
    congr 1; ring
  have hi : x (x⁻¹ ra) = ra := by simp
  have hj : x (x⁻¹ rb) = rb := by simp
  have hne : x⁻¹ ra ≠ x⁻¹ rb := fun e => hr (x⁻¹.injective e)
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨x⁻¹ ra, x⁻¹ rb, h, qb - qa, ?_⟩
    rw [e1, hi, hj]
  · refine ⟨x⁻¹ rb, x⁻¹ ra, h, -(qb - qa), ?_⟩
    rw [e1, hi, hj, affRefl_comm, ← affRefl_add_mul ((rb : ℕ) : ℤ) (((ra : ℕ) : ℤ) + -(qb - qa) * n)
      (qb - qa)]
    congr 1; ring

/-- Every nontrivial reflection in tube normal form. -/
theorem isAffRefl_tube_normal (hn : 2 ≤ n) (x : Perm n) {t : Equiv.Perm ℤ} (ht : IsAffRefl n t) :
    ∃ i j : Fin n, i < j ∧ ∃ m : ℤ, t = affRefl n ((x i : ℕ) : ℤ) ((x j : ℕ) + m * n) := by
  obtain ⟨a, b, hab, rfl⟩ := exists_affRefl_of_isAffRefl hn ht
  exact affRefl_tube_normal (by omega) x hab

theorem isAffRefl_tube (hn : 2 ≤ n) (x : Perm n) {i j : Fin n} (hij : i ≠ j) (m : ℤ) :
    IsAffRefl n (affRefl n ((x i : ℕ) : ℤ) ((x j : ℕ) + m * n)) :=
  isAffRefl_affRefl hn (tube_refl_incongr x hij m)

/-- Values: position `x i` gets residue `z j` and level `ν_j + m`, position `x j` gets residue
`z i` and level `ν_i - m`. -/
theorem tubeEl_mul_affRefl (x z : Perm n) (ν : Fin n → ℤ) {i j : Fin n} (hij : i ≠ j) (m : ℤ) :
    tubeEl n x z ν * affRefl n ((x i : ℕ) : ℤ) ((x j : ℕ) + m * n) =
      tubeEl n x (z * Equiv.swap i j)
        (Function.update (Function.update ν i (ν j + m)) j (ν i - m)) := by
  have hn : 0 < n := by have := i.2; omega
  have hab := tube_refl_incongr x hij m
  apply IsPer.ext_window hn ((isPer_tubeEl x z ν).mul (isPer_affRefl n _ _)) (isPer_tubeEl _ _ _)
  intro r hr
  obtain ⟨k, hk⟩ : ∃ k : Fin n, x k = ⟨r, hr⟩ := ⟨x⁻¹ ⟨r, hr⟩, by simp⟩
  have hr' : (r : ℤ) = ((x k : ℕ) : ℤ) := by rw [hk]
  rw [hr', Equiv.Perm.mul_apply, affRefl_apply hab, tubeEl_apply_zero]
  unfold affReflFun
  rw [natCast_emod_fin, natCast_emod_fin, emod_fin_add_mul]
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, show ((x k : ℕ) : ℤ) - ((x k : ℕ) : ℤ) + (((x j : ℕ) : ℤ) + m * n) =
      ((x j : ℕ) : ℤ) + m * n by ring, tubeEl_apply]
    simp [Function.update_of_ne hij, Equiv.swap_apply_left]
  · have h1 : ¬ ((x k : ℕ) : ℤ) = ((x i : ℕ) : ℤ) := by
      rw [Nat.cast_inj, Fin.val_inj]; exact fun e => hki (x.injective e)
    rw [if_neg h1]
    by_cases hkj : k = j
    · subst hkj
      rw [if_pos rfl, show ((x k : ℕ) : ℤ) - (((x k : ℕ) : ℤ) + m * n) + ((x i : ℕ) : ℤ) =
        ((x i : ℕ) : ℤ) + (-m) * n by ring, tubeEl_apply]
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Function.update_self]
      ring
    · have h2 : ¬ ((x k : ℕ) : ℤ) = ((x j : ℕ) : ℤ) := by
        rw [Nat.cast_inj, Fin.val_inj]; exact fun e => hkj (x.injective e)
      rw [if_neg h2]
      simp [tubeEl_apply_zero, Function.update_of_ne hkj, Function.update_of_ne hki,
        Equiv.swap_apply_of_ne_of_ne hki hkj]

/-! ## X- and Z-steps -/

/-- X-step: `T(x,z,ν) · t_{x i, x j - c n} = T(x t_β, z, ν + c β^∨)`. -/
theorem tubeEl_mul_xRefl (x z : Perm n) (ν : Fin n → ℤ) (β : PosRoot n) (c : ℤ) :
    tubeEl n x z ν * affRefl n ((x β.1.1 : ℕ) : ℤ) ((x β.1.2 : ℕ) - c * n) =
      tubeEl n (mulRefl x β) z (ν + c • corootEps (coroot β)) := by
  have hij : β.1.1 ≠ β.1.2 := ne_of_lt β.2
  rw [show ((x β.1.2 : ℕ) : ℤ) - c * n = ((x β.1.2 : ℕ) : ℤ) + (-c) * n by ring,
    tubeEl_mul_affRefl x z ν hij, ← tubeEl_relabel x (z * Equiv.swap β.1.1 β.1.2)
      (Equiv.swap β.1.1 β.1.2)]
  rw [mul_assoc, Equiv.swap_mul_self, mul_one, mulRefl]
  congr 1
  funext k
  rw [corootEps_coroot]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
  by_cases h1 : k = β.1.1
  · subst h1
    simp [Equiv.swap_apply_left, hij]
  · by_cases h2 : k = β.1.2
    · subst h2
      simp [Equiv.swap_apply_right, hij, Ne.symm hij]
    · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]

/-- Z-step: `T(x,z,ν) · t_{x i, x j + (D + d) n} = T(x, z t_β, ν + d β^∨)`. -/
theorem tubeEl_mul_zRefl (x z : Perm n) (ν : Fin n → ℤ) (β : PosRoot n) (d : ℤ) :
    tubeEl n x z ν *
        affRefl n ((x β.1.1 : ℕ) : ℤ) ((x β.1.2 : ℕ) + (ν β.1.1 - ν β.1.2 + d) * n) =
      tubeEl n x (mulRefl z β) (ν + d • corootEps (coroot β)) := by
  have hij : β.1.1 ≠ β.1.2 := ne_of_lt β.2
  rw [tubeEl_mul_affRefl x z ν hij, mulRefl]
  congr 1
  funext k
  rw [corootEps_coroot]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
  by_cases h1 : k = β.1.1
  · subst h1
    simp [hij]
    ring
  · by_cases h2 : k = β.1.2
    · subst h2
      simp [Ne.symm hij]
      ring
    · simp [h1, h2]

/-! ## Step records -/

/-- The step with multiplicity `c` at `(i, j)` does not cross a neighbouring level. -/
def NonCross (ν : Fin n → ℤ) (i j : Fin n) (c : ℤ) : Prop :=
  (∀ k : Fin n, k < i → ν i + c < ν k) ∧ (∀ k : Fin n, j < k → ν k < ν j - c)

/-- The reflection of a step record out of a tube with data `x, ν`. -/
def tubeStepRefl (x : Perm n) (ν : Fin n → ℤ) (st : Bool × PosRoot n × ℕ) : Equiv.Perm ℤ :=
  if st.1 then
    affRefl n ((x st.2.1.1.1 : ℕ) : ℤ) ((x st.2.1.1.2 : ℕ) - (st.2.2 : ℤ) * n)
  else
    affRefl n ((x st.2.1.1.1 : ℕ) : ℤ)
      ((x st.2.1.1.2 : ℕ) + (ν st.2.1.1.1 - ν st.2.1.1.2 + st.2.2) * n)

/-- The "goes up" condition: X-type `c ≥ [x i < x j]`, Z-type `d ≥ [z i > z j]`. -/
def tubeStepUp (x z : Perm n) (st : Bool × PosRoot n × ℕ) : Prop :=
  if st.1 then (x st.2.1.1.1 < x st.2.1.1.2 → 1 ≤ st.2.2)
  else (z st.2.1.1.2 < z st.2.1.1.1 → 1 ≤ st.2.2)

/-- A non-crossing upward step. -/
def tubeStepOK (x z : Perm n) (ν : Fin n → ℤ) (st : Bool × PosRoot n × ℕ) : Prop :=
  NonCross ν st.2.1.1.1 st.2.1.1.2 st.2.2 ∧ tubeStepUp x z st

/-- The tube data after a step record. -/
def tubeStepNext (x z : Perm n) (ν : Fin n → ℤ) (st : Bool × PosRoot n × ℕ) :
    Perm n × Perm n × (Fin n → ℤ) :=
  if st.1 then (mulRefl x st.2.1, z, ν + (st.2.2 : ℤ) • corootEps (coroot st.2.1))
  else (x, mulRefl z st.2.1, ν + (st.2.2 : ℤ) • corootEps (coroot st.2.1))

/-- `T(x, z, ν) · (step reflection) = T(next data)` (both kinds; no hypothesis). -/
theorem tubeEl_mul_tubeStepRefl (x z : Perm n) (ν : Fin n → ℤ) (st : Bool × PosRoot n × ℕ) :
    tubeEl n x z ν * tubeStepRefl x ν st =
      tubeEl n (tubeStepNext x z ν st).1 (tubeStepNext x z ν st).2.1
        (tubeStepNext x z ν st).2.2 := by
  unfold tubeStepRefl tubeStepNext
  cases st.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact tubeEl_mul_zRefl x z ν st.2.1 st.2.2
  · simp only [↓reduceIte]
    exact tubeEl_mul_xRefl x z ν st.2.1 st.2.2

/-- Non-crossing steps keep the levels strictly decreasing. -/
theorem strictAnti_add_eps {ν : Fin n → ℤ} (hν : StrictAnti ν) (β : PosRoot n) {c : ℤ}
    (hc : 0 ≤ c) (hnc : NonCross ν β.1.1 β.1.2 c) :
    StrictAnti (ν + c • corootEps (coroot β)) := by
  have hij : β.1.1 < β.1.2 := β.2
  have hval : ∀ k, (ν + c • corootEps (coroot β)) k =
      ν k + (if k = β.1.1 then c else 0) - (if k = β.1.2 then c else 0) := by
    intro k
    rw [corootEps_coroot]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> ring
  intro a b hab
  rw [hval, hval]
  have h1 := hν hab
  have hne : β.1.1 ≠ β.1.2 := ne_of_lt hij
  by_cases ha1 : a = β.1.1
  · rw [ha1] at hab h1 ⊢
    have hb1 : b ≠ β.1.1 := ne_of_gt hab
    rw [if_pos rfl, if_neg hne, if_neg hb1]
    by_cases hb2 : b = β.1.2
    · rw [hb2] at h1 ⊢; rw [if_pos rfl]; linarith
    · rw [if_neg hb2]; linarith
  · by_cases ha2 : a = β.1.2
    · rw [ha2] at hab h1 ⊢
      have hb2 : b ≠ β.1.2 := ne_of_gt hab
      have hb1 : b ≠ β.1.1 := fun e => by rw [e] at hab; exact lt_asymm hij hab
      rw [if_neg (Ne.symm hne), if_pos rfl, if_neg hb1, if_neg hb2]
      have := hnc.2 b hab
      linarith
    · rw [if_neg ha1, if_neg ha2]
      by_cases hb1 : b = β.1.1
      · rw [hb1] at hab h1 ⊢
        rw [if_pos rfl, if_neg hne]
        have := hnc.1 a hab
        linarith
      · by_cases hb2 : b = β.1.2
        · rw [if_neg hb1, if_pos hb2]; linarith
        · rw [if_neg hb1, if_neg hb2]; linarith

/-! ## Classification of the upward steps -/

theorem lt_of_add_mul_lt {p q r s : ℤ} (hn : 0 < n) (hr : 0 ≤ r) (hs : s < n)
    (h : r + p * n < s + q * n) : p ≤ q ∧ (p = q → r < s) := by
  refine ⟨?_, fun e => by subst e; linarith⟩
  by_contra hpq
  have : (q + 1) * (n : ℤ) ≤ p * n := mul_le_mul_of_nonneg_right (by omega) (by positivity)
  nlinarith

/-- Out of an affine tube with strictly decreasing levels, a reflection that raises the length
is the reflection of a step record that satisfies `tubeStepUp`. -/
theorem tube_up_classify (hn : 2 ≤ n) (x z : Perm n) {ν : Fin n → ℤ} (hν : StrictAnti ν)
    (hsum : ∑ k, ν k = 0) {t : Equiv.Perm ℤ} (ht : IsAffRefl n t)
    (hup : affLen n (tubeEl n x z ν) < affLen n (tubeEl n x z ν * t)) :
    ∃ st : Bool × PosRoot n × ℕ, tubeStepUp x z st ∧ t = tubeStepRefl x ν st := by
  have hn0 : 0 < n := by omega
  obtain ⟨i, j, hij, m, rfl⟩ := isAffRefl_tube_normal hn x ht
  set β : PosRoot n := ⟨(i, j), hij⟩ with hβ
  have hf := isAff_tubeEl x z hsum
  have hab := tube_refl_incongr x (ne_of_lt hij) m
  have hxi := (x i).isLt
  have hxj := (x j).isLt
  have hzi := (z i).isLt
  have hzj := (z j).isLt
  -- the direction when `x i < x j + m n`
  have hdir : ((x i : ℕ) : ℤ) < ((x j : ℕ) : ℤ) + m * n →
      ((z i : ℕ) : ℤ) + ν i * n < ((z j : ℕ) : ℤ) + (ν j + m) * n := by
    intro hlt
    have h1 := (affLen_mul_affRefl_lt_iff hn hf hlt hab).not.1 (by omega)
    rw [tubeEl_apply_zero, tubeEl_apply] at h1
    have hne : ((z i : ℕ) : ℤ) + ν i * n ≠ ((z j : ℕ) : ℤ) + (ν j + m) * n := by
      intro e
      rw [← tubeEl_apply_zero, ← tubeEl_apply] at e
      have := (tubeEl n x z ν).injective e
      exact hab (by rw [this])
    omega
  have hνij := hν hij
  rcases lt_trichotomy m 0 with hm | hm | hm
  · -- X-step with `c = -m ≥ 1`
    refine ⟨(true, β, (-m).toNat), ?_, ?_⟩
    · simp only [tubeStepUp, ↓reduceIte]; intro _; omega
    · simp only [tubeStepRefl, ↓reduceIte, hβ]
      congr 1
      rw [Int.toNat_of_nonneg (by omega)]; ring
  · subst hm
    rcases lt_or_gt_of_ne (fun e : x i = x j => (ne_of_lt hij) (x.injective e)) with hx | hx
    · exfalso
      have hlt : ((x i : ℕ) : ℤ) < ((x j : ℕ) : ℤ) + 0 * n := by
        have : (x i : ℕ) < x j := hx; push_cast; omega
      have := lt_of_add_mul_lt hn0 (by positivity) (by exact_mod_cast (z j).isLt) (hdir hlt)
      omega
    · refine ⟨(true, β, 0), ?_, ?_⟩
      · simp only [tubeStepUp, ↓reduceIte]; intro h; exact absurd h (not_lt_of_gt hx)
      · simp only [tubeStepRefl, ↓reduceIte, hβ]; congr 1; push_cast; ring
  · -- Z-step: `m ≥ D`
    have hlt : ((x i : ℕ) : ℤ) < ((x j : ℕ) : ℤ) + m * n := by
      have : (n : ℤ) ≤ m * n := by nlinarith
      omega
    obtain ⟨h1, h2⟩ := lt_of_add_mul_lt hn0 (by positivity) (by exact_mod_cast (z j).isLt)
      (hdir hlt)
    refine ⟨(false, β, (m - (ν i - ν j)).toNat), ?_, ?_⟩
    · simp only [tubeStepUp, Bool.false_eq_true, ↓reduceIte]
      intro hz
      by_contra hc
      have hd : m - (ν i - ν j) = 0 := by omega
      have := h2 (by omega)
      have hz' : (z j : ℕ) < z i := hz
      omega
    · simp only [tubeStepRefl, Bool.false_eq_true, ↓reduceIte, hβ]
      congr 1
      rw [Int.toNat_of_nonneg (by omega)]; ring

end TiltedCore
