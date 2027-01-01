import Mathlib.Tactic

/-! # Counting the triples with a given sum -/

namespace AlmostDisjoint

open Finset

/-- the third number of the pair `(i, j)`: the sum is `n + 1` or `2n + 1` -/
def third (n i j : ℕ) : ℕ := if i + j ≤ n then n + 1 - i - j else 2 * n + 1 - i - j

/-- the partner `j` for which the third number of `(i, j)` is `i` -/
def partner (n i : ℕ) : ℕ := if 2 * i ≤ n then n + 1 - 2 * i else 2 * n + 1 - 2 * i

/-- ordered pairs whose third number is a third, different number -/
def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 ≠ p.2 ∧ third n p.1 p.2 ≠ p.1 ∧ third n p.1 p.2 ≠ p.2

/-- the triples -/
def triples (n : ℕ) : Finset (Finset ℕ) :=
  (pairs n).image fun p => {p.1, p.2, third n p.1 p.2}

theorem pairs_card (n : ℕ) : n * (n - 3) ≤ (pairs n).card := by
  have hsub : Icc 1 n ×ˢ Icc 1 n ⊆ pairs n ∪ ((Icc 1 n).image (fun i => (i, i)) ∪
      ((Icc 1 n).image (fun i => (i, partner n i)) ∪
        (Icc 1 n).image (fun i => (partner n i, i)))) := by
    rintro ⟨i, j⟩ h
    rw [mem_product, mem_Icc, mem_Icc] at h
    simp only [mem_union, mem_image, pairs, mem_filter, mem_product, mem_Icc, Prod.mk.injEq]
    by_cases h1 : i = j
    · exact Or.inr (Or.inl ⟨i, h.1, rfl, h1⟩)
    by_cases h2 : third n i j = i
    · refine Or.inr (Or.inr (Or.inl ⟨i, h.1, rfl, ?_⟩))
      unfold third at h2; unfold partner; split_ifs at * <;> omega
    by_cases h3 : third n i j = j
    · refine Or.inr (Or.inr (Or.inr ⟨j, h.2, ?_, rfl⟩))
      unfold third at h3; unfold partner; split_ifs at * <;> omega
    · exact Or.inl ⟨⟨h.1, h.2⟩, h1, h2, h3⟩
  have h1 := card_le_card hsub
  rw [card_product, Nat.card_Icc] at h1
  have h2 := card_union_le (pairs n) ((Icc 1 n).image (fun i => (i, i)) ∪
      ((Icc 1 n).image (fun i => (i, partner n i)) ∪ (Icc 1 n).image (fun i => (partner n i, i))))
  have h3 := card_union_le ((Icc 1 n).image (fun i => (i, i)))
      ((Icc 1 n).image (fun i => (i, partner n i)) ∪ (Icc 1 n).image (fun i => (partner n i, i)))
  have h4 := card_union_le ((Icc 1 n).image (fun i => (i, partner n i)))
      ((Icc 1 n).image (fun i => (partner n i, i)))
  have c1 := card_image_le (s := Icc 1 n) (f := fun i => (i, i))
  have c2 := card_image_le (s := Icc 1 n) (f := fun i => (i, partner n i))
  have c3 := card_image_le (s := Icc 1 n) (f := fun i => (partner n i, i))
  rw [Nat.card_Icc] at c1 c2 c3
  simp only [Nat.add_sub_cancel] at h1 c1 c2 c3
  have h5 : n * (n - 3) ≤ n * n - 3 * n := by
    rw [Nat.mul_sub, mul_comm n 3]
  omega

theorem triple_spec {n : ℕ} {t : Finset ℕ} (h : t ∈ triples n) :
    t.card = 3 ∧ (∀ x ∈ t, 1 ≤ x ∧ x ≤ n) ∧ (∑ x ∈ t, x = n + 1 ∨ ∑ x ∈ t, x = 2 * n + 1) := by
  unfold triples pairs at h
  simp only [mem_image, mem_filter, mem_product, mem_Icc, Prod.exists] at h
  obtain ⟨i, j, ⟨⟨hi, hj⟩, h1, h2, h3⟩, rfl⟩ := h
  have hk : 1 ≤ third n i j ∧ third n i j ≤ n ∧
      (i + j + third n i j = n + 1 ∨ i + j + third n i j = 2 * n + 1) := by
    unfold third; split_ifs <;> omega
  refine ⟨card_eq_three.2 ⟨i, j, _, h1, h2.symm, h3.symm, rfl⟩, ?_, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact ⟨hk.1, hk.2.1⟩
  · rw [sum_insert (by simp [h1, h2.symm]), sum_insert (by simp [h3.symm]), sum_singleton]
    omega

theorem triples_card (n : ℕ) : n * (n - 3) ≤ 6 * (triples n).card := by
  refine (pairs_card n).trans (card_le_mul_card_image _ 6 fun t ht => ?_)
  have h3 := (triple_spec (n := n) ht).1
  calc _ ≤ t.offDiag.card := card_le_card fun p hp => by
        rw [mem_filter] at hp
        unfold pairs at hp
        rw [mem_filter] at hp
        rw [mem_offDiag, ← hp.2]
        exact ⟨by simp, by simp, hp.1.2.1⟩
    _ = 6 := by rw [offDiag_card, h3]

/-- two triples of the family with two common numbers are equal -/
theorem triples_inter {n : ℕ} {s t : Finset ℕ} (hs : s ∈ triples n) (ht : t ∈ triples n)
    (h : 2 ≤ (s ∩ t).card) : s = t := by
  obtain ⟨s3, sb, ss⟩ := triple_spec hs
  obtain ⟨t3, tb, ts⟩ := triple_spec ht
  by_contra hne
  have h2 : (s ∩ t).card = 2 := by
    have h1 : (s ∩ t).card ≤ 3 := s3 ▸ card_le_card inter_subset_left
    have : (s ∩ t).card ≠ 3 := fun h3 => by
      have e1 : s ∩ t = s := eq_of_subset_of_card_le inter_subset_left (by omega)
      have e2 : s ∩ t = t := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (e1.symm.trans e2)
    omega
  have ds : (s \ t).card = 1 := by have := card_sdiff_add_card_inter s t; omega
  have dt : (t \ s).card = 1 := by
    have := card_sdiff_add_card_inter t s; rw [inter_comm] at this; omega
  obtain ⟨x, hx⟩ := card_eq_one.1 ds
  obtain ⟨y, hy⟩ := card_eq_one.1 dt
  have es := sum_inter_add_sum_sdiff s t (fun x => x)
  have et := sum_inter_add_sum_sdiff t s (fun x => x)
  rw [inter_comm t s, hy, sum_singleton] at et
  rw [hx, sum_singleton] at es
  have xs := mem_sdiff.1 (hx ▸ mem_singleton_self x)
  have yt := mem_sdiff.1 (hy ▸ mem_singleton_self y)
  have bx := sb x xs.1
  have yb := tb y yt.1
  have hxy : x = y := by omega
  exact xs.2 (hxy ▸ yt.1)

end AlmostDisjoint
