import conjectures.tilted_r_polynomial_comparison.AfLen
import conjectures.tilted_r_polynomial_comparison.TcExchangeCondition

/-!
# The affine symmetric group is a Coxeter group of type `Ã_{n-1}` (Theorem B job)

`affCox n hn : CoxeterSystem (affMatrix n) (affPerm n)`, built with TauCeti's
`CoxeterSystem.ofExchange` from Mathlib's presented group of `affMatrix n`: the simple reflections
are `affSimple n i` (`affCox_simple`) and the length is `affLen` (`affCox_length`).
-/

namespace TiltedCore

open Finset

/-! ## The Coxeter matrix -/

/-- neighbours in the cycle `0, 1, …, n-1, 0` -/
def affNbr (n : ℕ) (i j : Fin n) : Prop := ((j : ℕ) + 1) % n = i ∨ ((i : ℕ) + 1) % n = j

instance (n : ℕ) (i j : Fin n) : Decidable (affNbr n i j) := by unfold affNbr; infer_instance

/-- the Coxeter matrix of type `Ã_{n-1}` on `Fin n`: `3` for neighbours in the cycle (`0`, i.e.
`∞`, if `n = 2`), `2` otherwise -/
def affMatrix (n : ℕ) : CoxeterMatrix (Fin n) where
  M := Matrix.of fun i j : Fin n =>
    if i = j then 1 else if affNbr n i j then (if n = 2 then 0 else 3) else 2
  isSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : i = j
    · simp [h]
    · have e : affNbr n j i ↔ affNbr n i j := by unfold affNbr; tauto
      simp only [h, Ne.symm h, ite_false, e]
  diagonal := by simp
  off_diagonal := by
    intro i j h
    simp only [Matrix.of_apply, h, ite_false]
    split_ifs <;> omega

theorem affMatrix_apply (n : ℕ) (i j : Fin n) : affMatrix n i j =
    if i = j then 1 else if affNbr n i j then (if n = 2 then 0 else 3) else 2 := rfl

/-! ## Relations among the simple reflections, on `ℤ` -/

theorem affSimple_fix {n : ℕ} (hn : 2 ≤ n) {k p : ℤ} (h1 : ¬ p % (n : ℤ) = k % (n : ℤ))
    (h2 : ¬ p % (n : ℤ) = (k + 1) % (n : ℤ)) : affSimple n k p = p := by
  rw [affSimple_apply hn]; unfold affSimpleFun; rw [ite_eq_right h1, ite_eq_right h2]

theorem affSimple_conj_eq {n : ℕ} (hn : 2 ≤ n) (i j : ℤ) :
    affSimple n i * affSimple n j * affSimple n i =
      affRefl n (affSimple n i j) (affSimple n i (j + 1)) := by
  conv_lhs => rw [show affSimple n i * affSimple n j * affSimple n i =
    affSimple n i * affSimple n j * (affSimple n i)⁻¹ by rw [affSimple_inv]]
  rw [affSimple_eq_affRefl hn j, (isAff_affSimple n i).per.conj_affRefl]

/-- the braid relation `s_i s_{i+1} s_i = s_{i+1} s_i s_{i+1}` for `n ≥ 3` -/
theorem affSimple_braid {n : ℕ} (hn : 3 ≤ n) (i : ℤ) :
    affSimple n i * affSimple n (i + 1) * affSimple n i =
      affSimple n (i + 1) * affSimple n i * affSimple n (i + 1) := by
  rw [affSimple_conj_eq (by omega), affSimple_conj_eq (by omega)]
  rw [affSimple_apply_succ (by omega), affSimple_apply_self (by omega)]
  have e2 : affSimple n i (i + 1 + 1) = i + 1 + 1 := by
    rw [show i + 1 + 1 = i + 2 by ring]
    exact affSimple_apply_other (by omega) i (le_refl _) (by omega)
  have e3 : affSimple n (i + 1) i = i := by
    apply affSimple_fix (by omega)
    · exact fun h => emod_add_ne i one_pos (by omega) h.symm
    · intro h
      rw [show i + 1 + 1 = i + 2 by ring] at h
      exact emod_add_ne i (by norm_num) (by omega) h.symm
  rw [e2, e3]

/-- `s_i s_j s_i = s_j` when `j` and `i` are not neighbours and not equal mod `n` -/
theorem affSimple_comm {n : ℕ} (hn : 2 ≤ n) (i j : ℤ) (h1 : ¬ j % (n : ℤ) = i % (n : ℤ))
    (h2 : ¬ j % (n : ℤ) = (i + 1) % (n : ℤ)) (h3 : ¬ (j + 1) % (n : ℤ) = i % (n : ℤ)) :
    affSimple n i * affSimple n j * affSimple n i = affSimple n j := by
  rw [affSimple_conj_eq hn, affSimple_fix hn h1 h2]
  have h4 : ¬ (j + 1) % (n : ℤ) = (i + 1) % (n : ℤ) := by
    intro h; apply h1
    have := Int.ModEq.sub_right 1 h
    rw [add_sub_cancel_right, add_sub_cancel_right] at this
    exact this
  rw [affSimple_fix hn h3 h4, affSimple_eq_affRefl hn]

theorem pow_three_of_braid {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (h : a * b * a = b * a * b) : (a * b) ^ 3 = 1 := by
  have : (a * b) ^ 3 = (a * b * a) * (b * a * b) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [this, h, show b * a * b * (b * a * b) = b * a * (b * b) * a * b by simp only [mul_assoc],
    hb, mul_one, mul_assoc b a a, ha, mul_one, hb]

theorem pow_two_of_comm {G : Type*} [Group G] {a b : G} (hb : b * b = 1)
    (h : a * b * a = b) : (a * b) ^ 2 = 1 := by
  rw [pow_two, ← mul_assoc, h, hb]

/-! ## The generators in `affPerm n` -/

/-- `s_i` as an element of the affine symmetric group, indexed by `Fin n` -/
def affGen (n : ℕ) (i : Fin n) : affPerm n := ⟨affSimple n ((i : ℕ) : ℤ), isAff_affSimple n _⟩

theorem affGen_coe (n : ℕ) (i : Fin n) : (affGen n i : Equiv.Perm ℤ) = affSimple n ((i : ℕ) : ℤ) :=
  rfl

theorem natCast_emod_fin {n : ℕ} (i : Fin n) : ((i : ℕ) : ℤ) % (n : ℤ) = ((i : ℕ) : ℤ) :=
  Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)

theorem succ_emod_fin {n : ℕ} (i : Fin n) :
    (((i : ℕ) : ℤ) + 1) % (n : ℤ) = ((((i : ℕ) + 1) % n : ℕ) : ℤ) := by
  push_cast; rfl

theorem fin_emod_eq_iff {n : ℕ} (i j : Fin n) :
    ((i : ℕ) : ℤ) % (n : ℤ) = ((j : ℕ) : ℤ) % (n : ℤ) ↔ i = j := by
  rw [natCast_emod_fin, natCast_emod_fin, Nat.cast_inj, Fin.val_inj]

theorem fin_emod_eq_succ_iff {n : ℕ} (i j : Fin n) :
    ((j : ℕ) : ℤ) % (n : ℤ) = (((i : ℕ) : ℤ) + 1) % (n : ℤ) ↔ ((i : ℕ) + 1) % n = j := by
  rw [natCast_emod_fin, succ_emod_fin, Nat.cast_inj, eq_comm]

theorem affSimple_ne {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    affSimple n ((i : ℕ) : ℤ) * affSimple n ((j : ℕ) : ℤ) ≠ 1 := by
  intro h
  have h' : affSimple n ((i : ℕ) : ℤ) = affSimple n ((j : ℕ) : ℤ) := by
    have := congrArg (· * affSimple n ((j : ℕ) : ℤ)) h
    simpa [mul_assoc, affSimple_mul_self] using this
  have e := congrArg (fun f => f ((i : ℕ) : ℤ)) h'
  rw [affSimple_apply_self hn, affSimple_apply hn] at e
  unfold affSimpleFun at e
  split_ifs at e with c1 c2
  · exact hij ((fin_emod_eq_iff i j).1 c1)
  · omega
  · omega

/-- abbreviation: `s_i` for `i : Fin n`, as a permutation of `ℤ` -/
abbrev affS (n : ℕ) (i : Fin n) : Equiv.Perm ℤ := affSimple n ((i : ℕ) : ℤ)

theorem two_le_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) : 2 ≤ n := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  simp only [ne_eq, Fin.mk.injEq] at h
  omega

/-- neighbours: the braid relation gives `(s_i s_j)^3 = 1` -/
theorem affS_pow_three_of_nbr {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (h : affNbr n i j) :
    (affS n i * affS n j) ^ 3 = 1 := by
  rcases h with h | h
  · have e : affS n i = affSimple n (((j : ℕ) : ℤ) + 1) :=
      affSimple_congr ((fin_emod_eq_succ_iff j i).2 h)
    rw [e]
    exact pow_three_of_braid (affSimple_mul_self n _) (affSimple_mul_self n _)
      (affSimple_braid hn _).symm
  · have e : affS n j = affSimple n (((i : ℕ) : ℤ) + 1) :=
      affSimple_congr ((fin_emod_eq_succ_iff i j).2 h)
    rw [e]
    exact pow_three_of_braid (affSimple_mul_self n _) (affSimple_mul_self n _)
      (affSimple_braid hn _)

/-- non-neighbours commute -/
theorem affS_pow_two_of_not_nbr {n : ℕ} {i j : Fin n} (hij : i ≠ j) (h : ¬ affNbr n i j) :
    (affS n i * affS n j) ^ 2 = 1 := by
  have hn := two_le_of_ne hij
  unfold affNbr at h
  push Not at h
  apply pow_two_of_comm (affSimple_mul_self n _)
  apply affSimple_comm hn
  · rw [fin_emod_eq_iff]; exact Ne.symm hij
  · rw [fin_emod_eq_succ_iff]; exact h.2
  · intro h'; exact h.1 ((fin_emod_eq_succ_iff j i).1 h'.symm)

theorem pow_apply_of_shift (x : Equiv.Perm ℤ) (c : ℤ) (hc : c % 2 = 0)
    (h : ∀ p : ℤ, p % 2 = 0 → x p = p + c) (m : ℕ) : (x ^ m) 0 = c * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, h _ (by rw [Int.mul_emod, hc]; simp)]
    push_cast; ring

/-- for `n = 2` the product of the two generators has infinite order -/
theorem affS_orderOf_two {i j : Fin 2} (hij : i ≠ j) : orderOf (affS 2 i * affS 2 j) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro m hm hpow
  have key : ∃ c : ℤ, c ≠ 0 ∧ c % 2 = 0 ∧ ∀ p : ℤ, p % 2 = 0 → (affS 2 i * affS 2 j) p = p + c := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine ⟨-2, by norm_num, by norm_num, fun p hp => ?_⟩
      simp only [Equiv.Perm.mul_apply, affS, Nat.cast_zero, Nat.cast_one]
      rw [affSimple_apply (le_refl _), affSimple_apply (le_refl _)]
      unfold affSimpleFun
      split_ifs <;> omega
    · refine ⟨2, by norm_num, by norm_num, fun p hp => ?_⟩
      simp only [Equiv.Perm.mul_apply, affS, Nat.cast_zero, Nat.cast_one]
      rw [affSimple_apply (le_refl _), affSimple_apply (le_refl _)]
      unfold affSimpleFun
      split_ifs <;> omega
    · exact absurd rfl hij
  obtain ⟨c, hc0, hc, hx⟩ := key
  have := pow_apply_of_shift _ c hc hx m
  rw [hpow, Equiv.Perm.one_apply] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · exact hc0 h
  · omega

theorem affS_pow_matrix (n : ℕ) (i j : Fin n) : (affS n i * affS n j) ^ (affMatrix n i j) = 1 := by
  rw [affMatrix_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, pow_one]; exact affSimple_mul_self n _
  rw [ite_eq_right hij]
  have hn := two_le_of_ne hij
  by_cases hnb : affNbr n i j
  · rw [ite_eq_left hnb]
    by_cases h2 : n = 2
    · rw [ite_eq_left h2, pow_zero]
    · rw [ite_eq_right h2]; exact affS_pow_three_of_nbr (by omega) hnb
  · rw [ite_eq_right hnb]; exact affS_pow_two_of_not_nbr hij hnb

theorem affS_orderOf (n : ℕ) (i j : Fin n) : orderOf (affS n i * affS n j) = affMatrix n i j := by
  rw [affMatrix_apply]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, affSimple_mul_self, orderOf_one]
  rw [ite_eq_right hij]
  have hn := two_le_of_ne hij
  have hne := affSimple_ne hn hij
  by_cases hnb : affNbr n i j
  · rw [ite_eq_left hnb]
    by_cases h2 : n = 2
    · rw [ite_eq_left h2]; subst h2; exact affS_orderOf_two hij
    · rw [ite_eq_right h2]
      exact orderOf_eq_prime (affS_pow_three_of_nbr (by omega) hnb) hne
  · rw [ite_eq_right hnb]; exact orderOf_eq_prime (affS_pow_two_of_not_nbr hij hnb) hne

theorem affGen_isLiftable (n : ℕ) : (affMatrix n).IsLiftable (affGen n) := by
  intro i j
  apply Subtype.ext
  simp only [Subgroup.coe_pow, Subgroup.coe_mul, OneMemClass.coe_one, affGen_coe]
  exact affS_pow_matrix n i j

theorem affGen_orderOf (n : ℕ) (i j : Fin n) : orderOf (affGen n i * affGen n j) = affMatrix n i j := by
  rw [← Subgroup.orderOf_coe]
  exact affS_orderOf n i j

/-! ## The exchange condition -/

/-- if left multiplication by `s_c` reverses the order of `p < q`, then `q = p + 1 ≡ c + 1` -/
theorem affSimple_flip {n : ℕ} (hn : 2 ≤ n) {c p q : ℤ} (hpq : p < q)
    (h : affSimple n c q < affSimple n c p) : q = p + 1 ∧ p % (n : ℤ) = c % (n : ℤ) := by
  rw [affSimple_apply hn, affSimple_apply hn] at h
  unfold affSimpleFun at h
  by_cases hp1 : p % (n : ℤ) = c % (n : ℤ)
  · rw [ite_eq_left hp1] at h; refine ⟨?_, hp1⟩; split_ifs at h <;> omega
  · rw [ite_eq_right hp1] at h
    exfalso
    by_cases hp2 : p % (n : ℤ) = (c + 1) % (n : ℤ)
    · rw [ite_eq_left hp2] at h; split_ifs at h <;> omega
    · rw [ite_eq_right hp2] at h
      split_ifs at h with hq1 hq2
      · omega
      · have hq : q = p + 1 := by omega
        subst hq
        apply hp1
        have := Int.ModEq.sub_right 1 hq2
        rw [add_sub_cancel_right, add_sub_cancel_right] at this
        exact this
      · omega

/-- the exchange condition, for any word and any descent `k` of its product -/
theorem affWord_exchange_of_desc {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n)) (k : ℤ)
    (h : affWord n ω (k + 1) < affWord n ω k) :
    ∃ j < ω.length, affWord n (ω.eraseIdx j) = affWord n ω * affSimple n k := by
  classical
  let P : ℕ → Prop := fun m => affWord n (ω.drop m) (k + 1) < affWord n (ω.drop m) k
  have hex : ∃ m, ¬ P m := ⟨ω.length, by simp [P, affWord_nil]⟩
  set m0 := Nat.find hex with hm0
  have hP0 : P 0 := by simpa [P] using h
  have hm0pos : m0 ≠ 0 := by
    intro h0; exact (Nat.find_spec hex) (by rw [← hm0, h0]; exact hP0)
  have hm0le : m0 ≤ ω.length := Nat.find_min' hex (by simp [P, affWord_nil])
  obtain ⟨j, hj⟩ : ∃ j, m0 = j + 1 := ⟨m0 - 1, by omega⟩
  have hjlt : j < ω.length := by omega
  have hPj : P j := by
    have := Nat.find_min hex (show j < m0 by omega)
    simpa using this
  have hPj1 : ¬ P (j + 1) := by rw [← hj, hm0]; exact Nat.find_spec hex
  set x := affWord n (ω.drop (j + 1)) with hx
  have hdrop : ω.drop j = ω[j] :: ω.drop (j + 1) := List.drop_eq_getElem_cons hjlt
  have hvj : affWord n (ω.drop j) = affS n ω[j] * x := by rw [hdrop, affWord_cons]
  have hlt : x k < x (k + 1) := by
    have h1 : ¬ x (k + 1) < x k := hPj1
    have h2 : x k ≠ x (k + 1) := fun e => by have := x.injective e; omega
    omega
  have hflip := affSimple_flip hn hlt (by
    have : P j := hPj
    simp only [P, hvj, Equiv.Perm.mul_apply] at this
    exact this)
  have hconj : affS n ω[j] * x = x * affSimple n k := by
    have e1 : affS n ω[j] = affRefl n (x k) (x (k + 1)) := by
      rw [affS, affSimple_congr hflip.2.symm, affSimple_eq_affRefl hn, ← hflip.1]
    rw [e1, ← (isAff_affWord n _).per.conj_affRefl, ← affSimple_eq_affRefl hn, mul_assoc,
      inv_mul_cancel, mul_one]
  refine ⟨j, hjlt, ?_⟩
  have hω : affWord n ω = affWord n (ω.take j) * (affS n ω[j] * x) := by
    rw [← hvj, ← affWord_append, List.take_append_drop]
  rw [List.eraseIdx_eq_take_drop_succ, affWord_append, hω, hconj, ← hx, mul_assoc, mul_assoc,
    affSimple_mul_self, mul_one]

theorem affWord_exchange {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n)) (k : ℤ)
    (h : affLen n (affWord n ω * affSimple n k) ≤ affLen n (affWord n ω)) :
    ∃ j < ω.length, affWord n (ω.eraseIdx j) = affWord n ω * affSimple n k := by
  apply affWord_exchange_of_desc hn ω k
  rcases lt_trichotomy (affWord n ω k) (affWord n ω (k + 1)) with h1 | h1 | h1
  · have := affLen_mul_simple_of_lt hn (isAff_affWord n ω) h1; omega
  · exact absurd ((affWord n ω).injective h1) (by omega)
  · exact h1

/-! ## The Coxeter system -/

/-- the homomorphism from the abstract Coxeter group of `affMatrix n` -/
noncomputable def affLift (n : ℕ) : (affMatrix n).Group →* affPerm n :=
  (affMatrix n).toCoxeterSystem.lift ⟨affGen n, affGen_isLiftable n⟩

theorem affLift_simple (n : ℕ) (i : Fin n) :
    affLift n ((affMatrix n).toCoxeterSystem.simple i) = affGen n i :=
  CoxeterSystem.lift_apply_simple _ _ _

theorem affLift_wordProd (n : ℕ) (ω : List (Fin n)) :
    ((affLift n ((affMatrix n).toCoxeterSystem.wordProd ω) : affPerm n) : Equiv.Perm ℤ) =
      affWord n ω := by
  induction ω with
  | nil => simp [affWord_nil]
  | cons i ω ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, Subgroup.coe_mul, ih, affLift_simple, affGen_coe,
      affWord_cons]

theorem affLift_horder (n : ℕ) (i j : Fin n) :
    orderOf (affLift n ((affMatrix n).toCoxeterSystem.simple i) *
      affLift n ((affMatrix n).toCoxeterSystem.simple j)) = affMatrix n i j := by
  rw [affLift_simple, affLift_simple, affGen_orderOf]

theorem affLift_hlen {n : ℕ} (hn : 2 ≤ n) (g : affPerm n) :
    IsLeast {m | ∃ ω : List (Fin n), affLift n ((affMatrix n).toCoxeterSystem.wordProd ω) = g ∧
      ω.length = m} (affLen n g) := by
  have e : {m | ∃ ω : List (Fin n), affLift n ((affMatrix n).toCoxeterSystem.wordProd ω) = g ∧
      ω.length = m} = {m | ∃ ω : List (Fin n), affWord n ω = g ∧ ω.length = m} := by
    ext m
    simp only [Set.mem_ofPred_eq, Subtype.ext_iff, affLift_wordProd]
  rw [e]
  exact affLen_isLeast hn g.2

theorem affLift_hexch {n : ℕ} (hn : 2 ≤ n) (ω : List (Fin n)) (i : Fin n)
    (h1 : affLen n (affLift n ((affMatrix n).toCoxeterSystem.wordProd ω)) = ω.length)
    (h2 : affLen n (affLift n ((affMatrix n).toCoxeterSystem.wordProd ω *
      (affMatrix n).toCoxeterSystem.simple i)) ≤ ω.length) :
    ∃ j < ω.length, affLift n ((affMatrix n).toCoxeterSystem.wordProd (ω.eraseIdx j)) =
      affLift n ((affMatrix n).toCoxeterSystem.wordProd ω * (affMatrix n).toCoxeterSystem.simple i) := by
  rw [map_mul, Subgroup.coe_mul, affLift_wordProd, affLift_simple, affGen_coe] at h2
  rw [affLift_wordProd] at h1
  obtain ⟨j, hj, e⟩ := affWord_exchange hn ω ((i : ℕ) : ℤ) (by omega)
  refine ⟨j, hj, Subtype.ext ?_⟩
  rw [map_mul, Subgroup.coe_mul, affLift_wordProd, affLift_wordProd, affLift_simple, affGen_coe, e]

/-- the affine symmetric group `affPerm n` is the Coxeter group of type `Ã_{n-1}` -/
noncomputable def affCox (n : ℕ) (hn : 2 ≤ n) : CoxeterSystem (affMatrix n) (affPerm n) :=
  (affMatrix n).toCoxeterSystem.ofExchange (affLift n) (fun g => affLen n g)
    (affLift_horder n) (affLift_hlen hn) (affLift_hexch hn)

theorem affCox_simple (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    (affCox n hn).simple i = ⟨affSimple n ((i : ℕ) : ℤ), isAff_affSimple n _⟩ := by
  rw [affCox, CoxeterSystem.ofExchange_simple, affLift_simple]; rfl

theorem affCox_length (n : ℕ) (hn : 2 ≤ n) (w : affPerm n) :
    (affCox n hn).length w = affLen n w := by
  rw [affCox, CoxeterSystem.length_ofExchange]

theorem affCox_wordProd (n : ℕ) (hn : 2 ≤ n) (ω : List (Fin n)) :
    (((affCox n hn).wordProd ω : affPerm n) : Equiv.Perm ℤ) = affWord n ω := by
  rw [affCox, CoxeterSystem.ofExchange_wordProd, affLift_wordProd]

end TiltedCore
