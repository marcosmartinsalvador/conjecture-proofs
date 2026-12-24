import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! Averages over independent keys: slot `i` is uniform on the finite set `A i`. -/

namespace Coin

open Finset Function

variable {n : ℕ} {α : Type*} [DecidableEq α]

/-- The average of `G` when the key of slot `i` is uniform on `A i`, independently. -/
noncomputable def cav (A : Fin n → Finset α) (G : (Fin n → α) → ℝ) : ℝ :=
  (∑ c ∈ Fintype.piFinset A, G c) / ∏ i, ((A i).card : ℝ)

lemma cav_congr {A : Fin n → Finset α} {G H : (Fin n → α) → ℝ}
    (h : ∀ c, (∀ i, c i ∈ A i) → G c = H c) : cav A G = cav A H := by
  unfold cav
  congr 1
  exact sum_congr rfl fun c hc => h c (Fintype.mem_piFinset.1 hc)

lemma cav_mono {A : Fin n → Finset α} {G H : (Fin n → α) → ℝ}
    (h : ∀ c, (∀ i, c i ∈ A i) → G c ≤ H c) : cav A G ≤ cav A H := by
  unfold cav
  gcongr with c hc
  exact h c (Fintype.mem_piFinset.1 hc)

lemma cav_add (A : Fin n → Finset α) (G H : (Fin n → α) → ℝ) :
    cav A (fun c => G c + H c) = cav A G + cav A H := by
  simp only [cav, sum_add_distrib, add_div]

lemma cav_const_mul (A : Fin n → Finset α) (a : ℝ) (G : (Fin n → α) → ℝ) :
    cav A (fun c => a * G c) = a * cav A G := by
  simp only [cav, ← mul_sum, mul_div_assoc]

lemma cav_sub (A : Fin n → Finset α) (G H : (Fin n → α) → ℝ) :
    cav A (fun c => G c - H c) = cav A G - cav A H := by
  simp only [cav, sum_sub_distrib, sub_div]

lemma cav_sum {ι : Type*} (A : Fin n → Finset α) (s : Finset ι)
    (G : ι → (Fin n → α) → ℝ) :
    cav A (fun c => ∑ i ∈ s, G i c) = ∑ i ∈ s, cav A (G i) := by
  simp only [cav]
  rw [sum_comm, sum_div]

lemma cav_const {A : Fin n → Finset α} (hA : ∀ i, (A i).Nonempty) (a : ℝ) :
    cav A (fun _ => a) = a := by
  have h : (∏ i, ((A i).card : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun k _ => by exact_mod_cast (hA k).card_pos.ne'
  rw [cav, sum_const, nsmul_eq_mul, Fintype.card_piFinset]
  push_cast
  field_simp

lemma cav_nonneg {A : Fin n → Finset α} {G : (Fin n → α) → ℝ}
    (h : ∀ c, (∀ i, c i ∈ A i) → 0 ≤ G c) : 0 ≤ cav A G :=
  div_nonneg (sum_nonneg fun c hc => h c (Fintype.mem_piFinset.1 hc))
    (prod_nonneg fun _ _ => by positivity)

/-- If every slot is known, the average is a value. -/
lemma cav_singleton (c : Fin n → α) (G : (Fin n → α) → ℝ) : cav (fun i => {c i}) G = G c := by
  have : Fintype.piFinset (fun i => ({c i} : Finset α)) = {c} := by
    ext d; simp [funext_iff]
  simp [cav, this]

lemma sum_update (A : Fin n → Finset α) (B : Finset α) (i : Fin n) (G : (Fin n → α) → ℝ) :
    ∑ c ∈ Fintype.piFinset A, ∑ u ∈ B, G (update c i u) =
      (A i).card * ∑ c ∈ Fintype.piFinset (update A i B), G c := by
  rw [mul_sum]
  simp only [← nsmul_eq_mul, ← sum_const]
  rw [← sum_product', ← sum_product']
  refine sum_nbij' (fun p => (update p.1 i p.2, p.1 i)) (fun p => (update p.1 i p.2, p.1 i))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, u⟩ h
    simp only [mem_product, Fintype.mem_piFinset] at h ⊢
    refine ⟨fun k => ?_, h.1 i⟩
    by_cases hk : k = i
    · subst hk; simpa using h.2
    · simpa [hk] using h.1 k
  · rintro ⟨c, u⟩ h
    simp only [mem_product, Fintype.mem_piFinset] at h ⊢
    refine ⟨fun k => ?_, by simpa using h.1 i⟩
    by_cases hk : k = i
    · subst hk; simpa using h.2
    · simpa [hk] using h.1 k
  · rintro ⟨c, u⟩ _; simp
  · rintro ⟨c, u⟩ _; simp
  · rintro ⟨c, u⟩ _; simp

/-- Refilling slot `i` with a uniform key of `B`. -/
lemma cav_update_sum {A : Fin n → Finset α} {B : Finset α} {i : Fin n} (hi : (A i).Nonempty)
    (G : (Fin n → α) → ℝ) :
    cav A (fun c => ∑ u ∈ B, G (update c i u)) = B.card * cav (update A i B) G := by
  have h1 : ((A i).card : ℝ) ≠ 0 := by exact_mod_cast hi.card_pos.ne'
  have h2 : ∏ k, ((A k).card : ℝ) = (A i).card * ∏ k ∈ univ.erase i, ((A k).card : ℝ) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  have h3 : ∏ k, ((update A i B k).card : ℝ) =
      B.card * ∏ k ∈ univ.erase i, ((A k).card : ℝ) := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp
    · refine prod_congr rfl fun k hk => ?_
      rw [update_of_ne (ne_of_mem_erase hk)]
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [cav]
  have h4 : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  rw [cav, sum_update, cav, h2, h3]
  rw [mul_div_mul_left _ _ h1, ← mul_div_assoc, mul_div_mul_left _ _ h4]

lemma cav_update {A : Fin n → Finset α} {B : Finset α} {i : Fin n} (hi : (A i).Nonempty)
    (hB : B.Nonempty) (G : (Fin n → α) → ℝ) :
    cav A (fun c => (∑ u ∈ B, G (update c i u)) / B.card) = cav (update A i B) G := by
  have h4 : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  simp only [div_eq_inv_mul]
  rw [cav_const_mul, cav_update_sum hi, inv_mul_cancel_left₀ h4]

/-- Split according to whether the key of slot `i` is in `B`. -/
lemma cav_split {A : Fin n → Finset α} {i : Fin n} (hi : (A i).Nonempty) {B : Finset α}
    (hB : B ⊆ A i) (G : (Fin n → α) → ℝ) :
    (A i).card * cav A G =
      B.card * cav (update A i B) G + (A i \ B).card * cav (update A i (A i \ B)) G := by
  rw [← cav_update_sum hi, ← cav_update_sum hi, ← cav_add]
  have h := cav_update_sum (B := A i) hi G
  rw [update_eq_self] at h
  rw [← h]
  congr 1
  funext c
  rw [add_comm, sum_sdiff hB]

lemma cav_split_one {A : Fin n → Finset α} {i : Fin n} {a : α} (ha : a ∈ A i)
    (G : (Fin n → α) → ℝ) :
    cav A G = 1 / (A i).card * cav (update A i {a}) G +
      (1 - 1 / (A i).card) * cav (update A i ((A i).erase a)) G := by
  have h1 : ((A i).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 ⟨a, ha⟩).ne'
  have h := cav_split ⟨a, ha⟩ (singleton_subset_iff.2 ha) G
  rw [sdiff_singleton_eq_erase, card_singleton, card_erase_of_mem ha,
    Nat.cast_sub (card_pos.2 ⟨a, ha⟩)] at h
  field_simp
  push_cast at h
  linarith

end Coin
