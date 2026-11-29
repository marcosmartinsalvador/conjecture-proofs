import Mathlib
import conjectures.unfair_zero_one_polynomial.Statement

open Polynomial Finset

namespace UnfairZeroOne

/-- `c` is `0` or `1`. -/
def Bin (c : ℝ) : Prop := c = 0 ∨ c = 1

/-- Column form of a coefficient of a product: the pairs `(n - j, j)`. -/
lemma coeff_mul_col (P Q : ℝ[X]) (n : ℕ) :
    (P * Q).coeff n = ∑ j ∈ range (n + 1), P.coeff (n - j) * Q.coeff j := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

/-- A sub-sum of a fibre is at most the coefficient of the product. -/
lemma sum_le {P Q : ℝ[X]} (pnn : ∀ i, 0 ≤ P.coeff i) (qnn : ∀ i, 0 ≤ Q.coeff i)
    (n : ℕ) (J : Finset ℕ) (hJ : J ⊆ range (n + 1)) :
    ∑ j ∈ J, P.coeff (n - j) * Q.coeff j ≤ (P * Q).coeff n := by
  rw [coeff_mul_col]
  exact Finset.sum_le_sum_of_subset_of_nonneg hJ
    (fun j _ _ => mul_nonneg (pnn _) (qnn _))

lemma term_le {P Q : ℝ[X]} (pnn : ∀ i, 0 ≤ P.coeff i) (qnn : ∀ i, 0 ≤ Q.coeff i)
    {n j : ℕ} (hj : j ≤ n) : P.coeff (n - j) * Q.coeff j ≤ (P * Q).coeff n := by
  have := sum_le pnn qnn n {j} (by simpa using Nat.lt_succ_of_le hj)
  simpa using this

/-- The normalised situation: constant terms 1, non-negative coefficients, binary product. -/
structure Good (P Q : ℝ[X]) : Prop where
  p0 : P.coeff 0 = 1
  q0 : Q.coeff 0 = 1
  pnn : ∀ i, 0 ≤ P.coeff i
  qnn : ∀ i, 0 ≤ Q.coeff i
  r : ∀ n, Bin ((P * Q).coeff n)

variable {P Q : ℝ[X]}

lemma Good.symm (h : Good P Q) : Good Q P :=
  ⟨h.q0, h.p0, h.qnn, h.pnn, by simpa [mul_comm] using h.r⟩

lemma Good.r_le_one (h : Good P Q) (n : ℕ) : (P * Q).coeff n ≤ 1 := by
  rcases h.r n with h0 | h1 <;> linarith

lemma Good.p_le_one (h : Good P Q) (i : ℕ) : P.coeff i ≤ 1 := by
  have := term_le h.pnn h.qnn (n := i) (j := 0) (Nat.zero_le _)
  simp [h.q0] at this
  linarith [h.r_le_one i]

lemma Good.add_le_one (h : Good P Q) {j : ℕ} (hj : j ≠ 0) :
    P.coeff j + Q.coeff j ≤ 1 := by
  have := sum_le h.pnn h.qnn j {0, j} (by intro x; simp; omega)
  rw [Finset.sum_pair (Ne.symm hj)] at this
  simp [h.p0, h.q0] at this
  linarith [h.r_le_one j]

/-- The coefficient of `P` that is paired with column `j` in the fibre of `n`. -/
noncomputable def cP (P : ℝ[X]) (n j : ℕ) : ℝ := if j ≤ n then P.coeff (n - j) else 0

/-- The fibre lemma. If outside the columns in `J` both coefficients are binary, and some
column of `J` contributes a positive term, then the columns of `J` sum to exactly 1. -/
lemma Good.fibre (h : Good P Q) (n : ℕ) (J : Finset ℕ)
    (hJ : ∀ j, j ≤ n → j ∉ J → Bin (P.coeff (n - j)) ∧ Bin (Q.coeff j))
    (hpos : ∃ j ∈ J, j ≤ n ∧ 0 < P.coeff (n - j) * Q.coeff j) :
    ∑ j ∈ J, cP P n j * Q.coeff j = 1 := by
  obtain ⟨j0, hj0J, hj0n, hj0pos⟩ := hpos
  have hr1 : (P * Q).coeff n = 1 := by
    rcases h.r n with h0 | h1
    · have := term_le h.pnn h.qnn hj0n
      linarith
    · exact h1
  have hout : ∀ j ∈ range (n + 1), j ∉ J → P.coeff (n - j) * Q.coeff j = 0 := by
    intro j hj hjJ
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    obtain ⟨hp, hq⟩ := hJ j hjn hjJ
    have hbin : P.coeff (n - j) * Q.coeff j = 0 ∨ P.coeff (n - j) * Q.coeff j = 1 := by
      rcases hp with hp | hp <;> rcases hq with hq | hq <;> simp [hp, hq]
    rcases hbin with h0 | h1
    · exact h0
    · exfalso
      have hne : j ≠ j0 := fun e => hjJ (e ▸ hj0J)
      have := sum_le h.pnn h.qnn n {j, j0} (by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp <;> omega)
      rw [Finset.sum_pair hne] at this
      linarith
  have e1 : ∑ j ∈ J, cP P n j * Q.coeff j
      = ∑ j ∈ J.filter (· ≤ n), P.coeff (n - j) * Q.coeff j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hjn : j ≤ n <;> simp [cP, hjn]
  rw [e1, ← hr1, coeff_mul_col]
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [mem_filter] at hj
    simp only [mem_range]
    omega
  · intro j hj hjJ
    apply hout j hj
    intro hJmem
    apply hjJ
    simp only [mem_filter]
    exact ⟨hJmem, Nat.lt_succ_iff.mp (mem_range.mp hj)⟩

/-- At the first index where `P` has a non-binary coefficient (both factors being binary
below it), the two coefficients add up to 1. -/
lemma Good.first (h : Good P Q) {k : ℕ}
    (hlow : ∀ i < k, Bin (P.coeff i) ∧ Bin (Q.coeff i)) (hk : ¬ Bin (P.coeff k)) :
    Q.coeff k = 1 - P.coeff k := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hk (Or.inr h.p0)
  have hpk : 0 < P.coeff k := lt_of_le_of_ne (h.pnn k) (fun e => hk (Or.inl e.symm))
  have key := h.fibre k {0, k} (by
    intro j hjk hj
    simp only [mem_insert, mem_singleton, not_or] at hj
    have hjk' : j < k := lt_of_le_of_ne hjk hj.2
    exact ⟨(hlow (k - j) (by omega)).1, (hlow j hjk').2⟩)
    ⟨0, by simp, Nat.zero_le _, by simpa [h.q0] using hpk⟩
  rw [Finset.sum_pair (Ne.symm hk0)] at key
  simp [cP, h.p0, h.q0] at key
  linarith

/-- If `P` is binary then so is `Q`. -/
lemma Good.bin_of_bin (h : Good P Q) (hP : ∀ i, Bin (P.coeff i)) : ∀ j, Bin (Q.coeff j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_contra hj
    have e := h.symm.first (k := j) (fun i hi => ⟨ih i hi, hP i⟩) hj
    rcases hP j with h0 | h1
    · exact hj (Or.inr (by linarith))
    · exact hj (Or.inl (by linarith))

/-- The set of indices of the non-binary coefficients. -/
noncomputable def NB (P : ℝ[X]) : Finset ℕ := P.support.filter (fun i => P.coeff i ≠ 1)

lemma mem_NB {P : ℝ[X]} {i : ℕ} : i ∈ NB P ↔ ¬ Bin (P.coeff i) := by
  simp [NB, Bin, mem_support_iff, not_or]

lemma Good.pos_of_mem (h : Good P Q) {i : ℕ} (hi : i ∈ NB P) :
    0 < P.coeff i ∧ P.coeff i < 1 := by
  have hb := mem_NB.mp hi
  exact ⟨lt_of_le_of_ne (h.pnn i) (fun e => hb (Or.inl e.symm)),
    lt_of_le_of_ne (h.p_le_one i) (fun e => hb (Or.inr e))⟩

/-- The first non-binary index is common to both factors, and there the two coefficients
add up to 1. -/
lemma Good.bottom (h : Good P Q) (hne : (NB P ∪ NB Q).Nonempty) :
    ∃ k, k ∈ NB P ∧ k ∈ NB Q ∧ (∀ i ∈ NB P, k ≤ i) ∧ (∀ j ∈ NB Q, k ≤ j) ∧
      P.coeff k + Q.coeff k = 1 := by
  have hkmem : (NB P ∪ NB Q).min' hne ∈ NB P ∪ NB Q := Finset.min'_mem _ _
  have hmin : ∀ i ∈ NB P ∪ NB Q, (NB P ∪ NB Q).min' hne ≤ i :=
    fun i hi => Finset.min'_le _ i hi
  generalize (NB P ∪ NB Q).min' hne = k at hkmem hmin
  have hlow : ∀ i < k, Bin (P.coeff i) ∧ Bin (Q.coeff i) := by
    intro i hi
    constructor
    · by_contra hb
      have := hmin i (mem_union_left _ (mem_NB.mpr hb))
      omega
    · by_contra hb
      have := hmin i (mem_union_right _ (mem_NB.mpr hb))
      omega
  have key : ¬ Bin (P.coeff k) ∧ ¬ Bin (Q.coeff k) ∧ P.coeff k + Q.coeff k = 1 := by
    rcases mem_union.mp hkmem with hP | hQ
    · have hp := mem_NB.mp hP
      have e := h.first hlow hp
      refine ⟨hp, ?_, by linarith⟩
      rintro (h0 | h1)
      · exact hp (Or.inr (by linarith))
      · exact hp (Or.inl (by linarith))
    · have hq := mem_NB.mp hQ
      have e := h.symm.first (fun i hi => (hlow i hi).symm) hq
      refine ⟨?_, hq, by linarith⟩
      rintro (h0 | h1)
      · exact hq (Or.inr (by linarith))
      · exact hq (Or.inl (by linarith))
  exact ⟨k, mem_NB.mpr key.1, mem_NB.mpr key.2.1, fun i hi => hmin i (mem_union_left _ hi),
    fun j hj => hmin j (mem_union_right _ hj), key.2.2⟩

lemma Good.reverse (h : Good P Q) (hP : P.Monic) (hQ : Q.Monic) :
    Good P.reverse Q.reverse := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [coeff_zero_reverse]; exact hP.leadingCoeff
  · rw [coeff_zero_reverse]; exact hQ.leadingCoeff
  · intro i; rw [coeff_reverse]; exact h.pnn _
  · intro i; rw [coeff_reverse]; exact h.qnn _
  · intro n; rw [← reverse_mul_of_domain, coeff_reverse]; exact h.r _

lemma mem_NB_reverse {P : ℝ[X]} {i : ℕ} (hi : i ∈ NB P) :
    i ≤ P.natDegree ∧ P.natDegree - i ∈ NB P.reverse := by
  have hb := mem_NB.mp hi
  have hle : i ≤ P.natDegree := le_natDegree_of_ne_zero (fun e => hb (Or.inl e))
  refine ⟨hle, mem_NB.mpr ?_⟩
  rw [coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hle]
  exact hb

lemma mem_NB_of_reverse {P : ℝ[X]} {K : ℕ} (hK : K ∈ NB P.reverse) :
    K ≤ P.natDegree ∧ P.natDegree - K ∈ NB P ∧
      P.reverse.coeff K = P.coeff (P.natDegree - K) := by
  have hb := mem_NB.mp hK
  have hle : K ≤ P.natDegree := by
    by_contra hlt
    rw [not_le] at hlt
    apply hb
    left
    rw [coeff_reverse, revAt_eq_self_of_lt hlt]
    exact coeff_eq_zero_of_natDegree_lt hlt
  have e : P.reverse.coeff K = P.coeff (P.natDegree - K) := by
    rw [coeff_reverse, revAt_le hle]
  exact ⟨hle, mem_NB.mpr (e ▸ hb), e⟩

/-- The last non-binary coefficients of the two factors add up to 1. -/
lemma Good.top (h : Good P Q) (hP : P.Monic) (hQ : Q.Monic) (hne : (NB P ∪ NB Q).Nonempty) :
    ∃ i j, i ∈ NB P ∧ j ∈ NB Q ∧ (∀ i' ∈ NB P, i' ≤ i) ∧ (∀ j' ∈ NB Q, j' ≤ j) ∧
      P.coeff i + Q.coeff j = 1 := by
  have hne' : (NB P.reverse ∪ NB Q.reverse).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rcases mem_union.mp hx with hx | hx
    · exact ⟨_, mem_union_left _ (mem_NB_reverse hx).2⟩
    · exact ⟨_, mem_union_right _ (mem_NB_reverse hx).2⟩
  obtain ⟨K, hKP, hKQ, hminP, hminQ, hsum⟩ := (h.reverse hP hQ).bottom hne'
  obtain ⟨hKa, hiP, eP⟩ := mem_NB_of_reverse hKP
  obtain ⟨hKb, hjQ, eQ⟩ := mem_NB_of_reverse hKQ
  refine ⟨P.natDegree - K, Q.natDegree - K, hiP, hjQ, ?_, ?_, by rw [← eP, ← eQ]; exact hsum⟩
  · intro i' hi'
    obtain ⟨hle, hmem⟩ := mem_NB_reverse hi'
    have := hminP _ hmem
    omega
  · intro j' hj'
    obtain ⟨hle, hmem⟩ := mem_NB_reverse hj'
    have := hminQ _ hmem
    omega

/-- Outside its non-binary set, a coefficient is binary. -/
lemma bin_of_not_mem {P : ℝ[X]} {i : ℕ} (hi : i ∉ NB P) : Bin (P.coeff i) := by
  by_contra hb
  exact hi (mem_NB.mpr hb)

/-- Where `Q` has a non-binary coefficient and `P` a binary one, the latter is 0. -/
lemma Good.zero_of_mem (h : Good P Q) {j : ℕ} (hj : j ∈ NB Q) (hjP : j ∉ NB P) :
    P.coeff j = 0 := by
  have hq := h.symm.pos_of_mem hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    exact (mem_NB.mp hj) (Or.inr h.q0)
  rcases bin_of_not_mem hjP with h0 | h1
  · exact h0
  · have := h.add_le_one hj0
    linarith

/-- If `P` has exactly one non-binary coefficient, then `Q` has at least four. -/
lemma Good.one_three (h : Good P Q) {k : ℕ} (hP : NB P = {k}) (hQ : (NB Q).card ≤ 3) :
    False := by
  have hkP : k ∈ NB P := by rw [hP]; exact mem_singleton_self k
  obtain ⟨ht0, ht1⟩ := h.pos_of_mem hkP
  have hPb : ∀ i, i ≠ k → Bin (P.coeff i) := by
    intro i hi
    apply bin_of_not_mem
    rw [hP]
    simpa using hi
  obtain ⟨k', hk'P, hkQ, -, -, hsum⟩ := h.bottom ⟨k, mem_union_left _ hkP⟩
  obtain rfl : k' = k := by
    rw [hP] at hk'P
    simpa using hk'P
  have hqk : Q.coeff k' = 1 - P.coeff k' := by linarith
  -- the fibre through the pair `(k, j0)`, for `j0` a non-binary index of `Q`
  have F : ∀ j0 ∈ NB Q, ∑ j ∈ NB Q, cP P (k' + j0) j * Q.coeff j = 1 := by
    intro j0 hj0
    apply h.fibre (k' + j0) (NB Q)
    · intro j hjn hj
      refine ⟨hPb _ ?_, bin_of_not_mem hj⟩
      intro e
      have : j = j0 := by omega
      exact hj (this ▸ hj0)
    · refine ⟨j0, hj0, Nat.le_add_left _ _, ?_⟩
      rw [Nat.add_sub_cancel]
      exact mul_pos ht0 (h.symm.pos_of_mem hj0).1
  have cPk : ∀ j0, cP P (k' + j0) j0 = P.coeff k' := by
    intro j0
    simp [cP]
  have cPj : ∀ j0, cP P (k' + j0) k' = P.coeff j0 := by
    intro j0
    simp [cP]
  have cPbin : ∀ j0 j, j ≠ j0 → Bin (cP P (k' + j0) j) := by
    intro j0 j hne
    unfold cP
    split_ifs with hle
    · apply hPb
      omega
    · exact Or.inl rfl
  have hQ0 : ∀ j ∈ NB Q, j ≠ k' → P.coeff j = 0 := by
    intro j hj hjk
    apply h.zero_of_mem hj
    rw [hP]
    simpa using hjk
  have hins : insert k' ((NB Q).erase k') = NB Q := Finset.insert_erase hkQ
  have hcard : ((NB Q).erase k').card + 1 = (NB Q).card :=
    Finset.card_erase_add_one hkQ
  have hG : ∀ j ∈ (NB Q).erase k', j ≠ k' ∧ j ∈ NB Q :=
    fun j hj => ⟨(mem_erase.mp hj).1, (mem_erase.mp hj).2⟩
  have hcases : ((NB Q).erase k').card = 0 ∨ ((NB Q).erase k').card = 1 ∨
      ((NB Q).erase k').card = 2 := by omega
  rcases hcases with hc0 | hc1 | hc2
  · -- `Q` has one non-binary coefficient
    have hNQ : NB Q = {k'} := by
      rw [← hins, Finset.card_eq_zero.mp hc0]
      rfl
    have e := F k' hkQ
    rw [hNQ, Finset.sum_singleton, cPk, hqk] at e
    nlinarith [mul_pos ht0 ht0]
  · -- `Q` has two non-binary coefficients
    obtain ⟨j2, hj2⟩ := Finset.card_eq_one.mp hc1
    have hj2' := hG j2 (by rw [hj2]; exact mem_singleton_self _)
    have hNQ : NB Q = {k', j2} := by rw [← hins, hj2]
    obtain ⟨hu0, hu1⟩ := h.symm.pos_of_mem hj2'.2
    have e := F j2 hj2'.2
    rw [hNQ, Finset.sum_pair (Ne.symm hj2'.1), cPk, cPj, hQ0 j2 hj2'.2 hj2'.1] at e
    nlinarith [mul_pos ht0 (sub_pos.mpr hu1)]
  · -- `Q` has three non-binary coefficients
    obtain ⟨j2, j3, hne, hj23⟩ := Finset.card_eq_two.mp hc2
    have hj2' := hG j2 (by rw [hj23]; simp)
    have hj3' := hG j3 (by rw [hj23]; simp)
    have hNQ : NB Q = {k', j2, j3} := by rw [← hins, hj23]
    obtain ⟨hu0, hu1⟩ := h.symm.pos_of_mem hj2'.2
    obtain ⟨hv0, hv1⟩ := h.symm.pos_of_mem hj3'.2
    have sum3 : ∀ f : ℕ → ℝ,
        ∑ j ∈ ({k', j2, j3} : Finset ℕ), f j = f k' + (f j2 + f j3) := by
      intro f
      rw [Finset.sum_insert (by simp [Ne.symm hj2'.1, Ne.symm hj3'.1]), Finset.sum_pair hne]
    have e2 := F j2 hj2'.2
    have e3 := F j3 hj3'.2
    have ek := F k' hkQ
    rw [hNQ, sum3] at e2 e3 ek
    rw [cPk, cPj, hQ0 j2 hj2'.2 hj2'.1] at e2
    rw [cPk, cPj, hQ0 j3 hj3'.2 hj3'.1] at e3
    rw [cPk, hqk] at ek
    have b23 := cPbin j2 j3 (Ne.symm hne)
    have b32 := cPbin j3 j2 hne
    have bk2 := cPbin k' j2 hj2'.1
    have bk3 := cPbin k' j3 hj3'.1
    generalize cP P (k' + j2) j3 = c23 at e2 b23
    generalize cP P (k' + j3) j2 = c32 at e3 b32
    generalize cP P (k' + k') j2 = c2 at ek bk2
    generalize cP P (k' + k') j3 = c3 at ek bk3
    generalize P.coeff k' = t at *
    generalize Q.coeff j2 = u at *
    generalize Q.coeff j3 = v at *
    have htu : t * u < 1 := by nlinarith [mul_pos ht0 (sub_pos.mpr hu1)]
    have htv : t * v < 1 := by nlinarith [mul_pos ht0 (sub_pos.mpr hv1)]
    have hc23 : c23 = 1 := by
      rcases b23 with c | c
      · rw [c] at e2
        linarith
      · exact c
    have hc32 : c32 = 1 := by
      rcases b32 with c | c
      · rw [c] at e3
        linarith
      · exact c
    rw [hc23] at e2
    rw [hc32] at e3
    have huv : u = v := by
      have hz : (1 - t) * (u - v) = 0 := by linear_combination e3 - e2
      rcases mul_eq_zero.mp hz with h1 | h2
      · linarith
      · linarith
    subst huv
    have hu : u * (1 + t) = 1 := by linear_combination e3
    have h3 : t ^ 3 = c2 + c3 - 1 := by
      linear_combination (-(1 + t)) * ek + (c2 + c3) * hu
    have hpos3 : 0 < t ^ 3 := pow_pos ht0 3
    have hlt3 : t ^ 3 < 1 := by
      nlinarith [mul_pos ht0 (sub_pos.mpr ht1),
        mul_pos (mul_pos ht0 ht0) (sub_pos.mpr ht1)]
    rcases bk2 with c | c <;> rcases bk3 with d | d <;> rw [c, d] at h3 <;> linarith

/-- The two factors cannot both have exactly two non-binary coefficients. -/
lemma Good.two_two (h : Good P Q) (hP : P.Monic) (hQ : Q.Monic)
    (hPc : (NB P).card = 2) (hQc : (NB Q).card = 2) : False := by
  have hne : (NB P ∪ NB Q).Nonempty := by
    have hPne : (NB P).Nonempty := Finset.card_pos.mp (by omega)
    exact hPne.mono subset_union_left
  obtain ⟨k, hkP, hkQ, hminP, hminQ, hsum⟩ := h.bottom hne
  have hcP : ((NB P).erase k).card = 1 := by
    have := Finset.card_erase_add_one hkP
    omega
  have hcQ : ((NB Q).erase k).card = 1 := by
    have := Finset.card_erase_add_one hkQ
    omega
  obtain ⟨i2, hi2⟩ := Finset.card_eq_one.mp hcP
  obtain ⟨j2, hj2⟩ := Finset.card_eq_one.mp hcQ
  have hNP : NB P = {k, i2} := by rw [← Finset.insert_erase hkP, hi2]
  have hNQ : NB Q = {k, j2} := by rw [← Finset.insert_erase hkQ, hj2]
  have hi2m : i2 ∈ (NB P).erase k := by rw [hi2]; exact mem_singleton_self _
  have hj2m : j2 ∈ (NB Q).erase k := by rw [hj2]; exact mem_singleton_self _
  have hi2k : i2 ≠ k := (mem_erase.mp hi2m).1
  have hi2P : i2 ∈ NB P := (mem_erase.mp hi2m).2
  have hj2k : j2 ≠ k := (mem_erase.mp hj2m).1
  have hj2Q : j2 ∈ NB Q := (mem_erase.mp hj2m).2
  obtain ⟨ht0, ht1⟩ := h.pos_of_mem hkP
  obtain ⟨hs0, hs1⟩ := h.pos_of_mem hi2P
  obtain ⟨hu0, hu1⟩ := h.symm.pos_of_mem hj2Q
  have hPb : ∀ i, i ≠ k → i ≠ i2 → Bin (P.coeff i) := by
    intro i h1 h2
    apply bin_of_not_mem
    rw [hNP]
    simp [h1, h2]
  have hQb : ∀ j, j ≠ k → j ≠ j2 → Bin (Q.coeff j) := by
    intro j h1 h2
    apply bin_of_not_mem
    rw [hNQ]
    simp [h1, h2]
  by_cases hij : i2 = j2
  · -- the second non-binary coefficients sit at the same index
    subst hij
    have e := h.fibre (k + i2) {k, i2} (by
      intro j hjn hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      exact ⟨hPb _ (by omega) (by omega), hQb j hj.1 hj.2⟩)
      ⟨i2, by simp, Nat.le_add_left _ _, by
        rw [Nat.add_sub_cancel]
        exact mul_pos ht0 hu0⟩
    rw [Finset.sum_pair (Ne.symm hi2k)] at e
    have c1 : cP P (k + i2) k = P.coeff i2 := by simp [cP]
    have c2 : cP P (k + i2) i2 = P.coeff k := by simp [cP]
    rw [c1, c2] at e
    have hqk : Q.coeff k = 1 - P.coeff k := by linarith
    rw [hqk] at e
    nlinarith [mul_pos (sub_pos.mpr hs1) (sub_pos.mpr ht1), mul_pos ht0 (sub_pos.mpr hu1)]
  · -- they sit at different indices
    have hPj2 : P.coeff j2 = 0 :=
      h.zero_of_mem hj2Q (by rw [hNP]; simp [hj2k, Ne.symm hij])
    have e := h.symm.fibre (k + j2) {k, i2, j2} (by
      intro i hin hi
      simp only [mem_insert, mem_singleton, not_or] at hi
      exact ⟨hQb _ (by omega) (by omega), hPb i hi.1 hi.2.1⟩)
      ⟨k, by simp, Nat.le_add_right _ _, by
        rw [Nat.add_sub_cancel_left]
        exact mul_pos hu0 ht0⟩
    rw [Finset.sum_insert (by simp [Ne.symm hi2k, Ne.symm hj2k]), Finset.sum_pair hij] at e
    have c1 : cP Q (k + j2) k = Q.coeff j2 := by simp [cP]
    have c3 : cP Q (k + j2) j2 = Q.coeff k := by simp [cP]
    have cb : Bin (cP Q (k + j2) i2) := by
      unfold cP
      split_ifs with hle
      · apply hQb <;> omega
      · exact Or.inl rfl
    rw [c1, c3, hPj2] at e
    obtain ⟨i, j, hiP, hjQ, hmaxP, hmaxQ, htop⟩ := h.top hP hQ hne
    have hi : i = i2 := by
      have h1 := hmaxP i2 hi2P
      have h2 := hminP i2 hi2P
      rw [hNP] at hiP
      simp only [mem_insert, mem_singleton] at hiP
      rcases hiP with rfl | rfl
      · omega
      · rfl
    have hj : j = j2 := by
      have h1 := hmaxQ j2 hj2Q
      have h2 := hminQ j2 hj2Q
      rw [hNQ] at hjQ
      simp only [mem_insert, mem_singleton] at hjQ
      rcases hjQ with rfl | rfl
      · omega
      · rfl
    subst hi hj
    rcases cb with c | c <;> rw [c] at e <;> nlinarith [mul_pos hu0 (sub_pos.mpr ht1)]

/-- The partial theorem in the normalised situation. -/
lemma Good.main (h : Good P Q) (hP : P.Monic) (hQ : Q.Monic)
    (hc : (NB P).card + (NB Q).card ≤ 4) :
    (∀ i, Bin (P.coeff i)) ∧ ∀ j, Bin (Q.coeff j) := by
  by_cases hP0 : (NB P).card = 0
  · have hPb : ∀ i, Bin (P.coeff i) := fun i =>
      bin_of_not_mem (by rw [Finset.card_eq_zero.mp hP0]; simp)
    exact ⟨hPb, h.bin_of_bin hPb⟩
  by_cases hQ0 : (NB Q).card = 0
  · have hQb : ∀ j, Bin (Q.coeff j) := fun j =>
      bin_of_not_mem (by rw [Finset.card_eq_zero.mp hQ0]; simp)
    exact ⟨h.symm.bin_of_bin hQb, hQb⟩
  exfalso
  by_cases hP1 : (NB P).card = 1
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hP1
    exact h.one_three hk (by omega)
  by_cases hQ1 : (NB Q).card = 1
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hQ1
    exact h.symm.one_three hk (by omega)
  exact h.two_two hP hQ (by omega) (by omega)

/-- Split off the power of `X` dividing a nonzero polynomial. -/
lemma exists_strip (P : ℝ[X]) (hP : P ≠ 0) :
    ∃ (u : ℕ) (P1 : ℝ[X]), P = X ^ u * P1 ∧ P1.coeff 0 ≠ 0 := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  refine ⟨_, q, by simpa using hq, ?_⟩
  intro h0
  apply hnd
  simpa using X_dvd_iff.mpr h0

/-- Monic factors with nonzero constant terms are in the normalised situation. -/
lemma good_of {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (pnn : ∀ i, 0 ≤ P.coeff i) (qnn : ∀ i, 0 ≤ Q.coeff i)
    (rb : ∀ n, Bin ((P * Q).coeff n)) (hp0 : P.coeff 0 ≠ 0) (hq0 : Q.coeff 0 ≠ 0) :
    Good P Q := by
  have hp : 0 < P.coeff 0 := lt_of_le_of_ne (pnn 0) (Ne.symm hp0)
  have hq : 0 < Q.coeff 0 := lt_of_le_of_ne (qnn 0) (Ne.symm hq0)
  have rle : ∀ n, (P * Q).coeff n ≤ 1 := fun n => by
    rcases rb n with h0 | h1 <;> linarith
  have h00 : P.coeff 0 * Q.coeff 0 = 1 := by
    have h := rb 0
    rw [mul_coeff_zero] at h
    rcases h with h0 | h1
    · exact absurd h0 (mul_pos hp hq).ne'
    · exact h1
  have hple : P.coeff 0 ≤ 1 := by
    have h := term_le pnn qnn (n := Q.natDegree) (j := Q.natDegree) le_rfl
    rw [Nat.sub_self, hQ.coeff_natDegree, mul_one] at h
    linarith [rle Q.natDegree]
  have hqle : Q.coeff 0 ≤ 1 := by
    have h := term_le pnn qnn (n := P.natDegree) (j := 0) (Nat.zero_le _)
    rw [Nat.sub_zero, hP.coeff_natDegree, one_mul] at h
    linarith [rle P.natDegree]
  have hp1 : P.coeff 0 = 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqle) hp.le, mul_nonneg (sub_nonneg.mpr hple) hq.le]
  have hq1 : Q.coeff 0 = 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hqle) hp.le, mul_nonneg (sub_nonneg.mpr hple) hq.le]
  exact ⟨hp1, hq1, pnn, qnn, rb⟩

end UnfairZeroOne

open UnfairZeroOne in
theorem result : Claim := by
  intro P Q R hP hQ hPnn hQnn hR hRb hc
  subst hR
  have pnn : ∀ i, 0 ≤ P.coeff i := by
    intro i
    by_cases h0 : P.coeff i = 0
    · rw [h0]
    · exact hPnn _ (coeff_mem_coeffs h0)
  have qnn : ∀ i, 0 ≤ Q.coeff i := by
    intro i
    by_cases h0 : Q.coeff i = 0
    · rw [h0]
    · exact hQnn _ (coeff_mem_coeffs h0)
  have rb : ∀ n, Bin ((P * Q).coeff n) := by
    intro n
    by_cases h0 : (P * Q).coeff n = 0
    · exact Or.inl h0
    · exact Or.inr (by simpa using hRb (coeff_mem_coeffs h0))
  have hc' : (NB P).card + (NB Q).card ≤ 4 := hc
  obtain ⟨u, P1, hP1, hP10⟩ := exists_strip P hP.ne_zero
  obtain ⟨v, Q1, hQ1, hQ10⟩ := exists_strip Q hQ.ne_zero
  have cP1 : ∀ i, P1.coeff i = P.coeff (i + u) := fun i => by
    rw [hP1, coeff_X_pow_mul]
  have cQ1 : ∀ i, Q1.coeff i = Q.coeff (i + v) := fun i => by
    rw [hQ1, coeff_X_pow_mul]
  have hP1m : P1.Monic := Monic.of_mul_monic_left (monic_X_pow u) (hP1 ▸ hP)
  have hQ1m : Q1.Monic := Monic.of_mul_monic_left (monic_X_pow v) (hQ1 ▸ hQ)
  have hprod : P * Q = X ^ (u + v) * (P1 * Q1) := by
    rw [hP1, hQ1]
    ring
  have cR1 : ∀ n, (P1 * Q1).coeff n = (P * Q).coeff (n + (u + v)) := fun n => by
    rw [hprod, coeff_X_pow_mul]
  have hgood : Good P1 Q1 :=
    good_of hP1m hQ1m (fun i => by rw [cP1]; exact pnn _) (fun i => by rw [cQ1]; exact qnn _)
      (fun n => by rw [cR1]; exact rb _) hP10 hQ10
  have hcP : (NB P1).card ≤ (NB P).card := by
    apply Finset.card_le_card_of_injOn (fun i => i + u)
    · intro i hi
      have hi' : i ∈ NB P1 := by simpa using hi
      have hmem : i + u ∈ NB P := by
        rw [mem_NB] at hi' ⊢
        rwa [← cP1]
      simpa using hmem
    · intro a _ b _ hab
      simpa using hab
  have hcQ : (NB Q1).card ≤ (NB Q).card := by
    apply Finset.card_le_card_of_injOn (fun i => i + v)
    · intro i hi
      have hi' : i ∈ NB Q1 := by simpa using hi
      have hmem : i + v ∈ NB Q := by
        rw [mem_NB] at hi' ⊢
        rwa [← cQ1]
      simpa using hmem
    · intro a _ b _ hab
      simpa using hab
  obtain ⟨hPb1, hQb1⟩ := hgood.main hP1m hQ1m (by omega)
  have hPb : ∀ i, Bin (P.coeff i) := by
    intro i
    rw [hP1, coeff_X_pow_mul']
    split_ifs
    · exact hPb1 _
    · exact Or.inl rfl
  have hQb : ∀ i, Bin (Q.coeff i) := by
    intro i
    rw [hQ1, coeff_X_pow_mul']
    split_ifs
    · exact hQb1 _
    · exact Or.inl rfl
  constructor
  · intro c hcmem
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hcmem
    rcases hPb n with h0 | h1
    · exact absurd h0 (mem_support_iff.mp hn)
    · simp [h1]
  · intro c hcmem
    obtain ⟨n, hn, rfl⟩ := mem_coeffs_iff.mp hcmem
    rcases hQb n with h0 | h1
    · exact absurd h0 (mem_support_iff.mp hn)
    · simp [h1]
