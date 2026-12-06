import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.PtDefs
import conjectures.tilted_r_polynomial_comparison.GaleSort
import conjectures.tilted_r_polynomial_comparison.Gale

/-!
# The point count: the cyclic orders and cyclic intervals

Pure combinatorics on `Fin n`. Plan and proof sketches: `lean_dev/points/PLAN.md`, section
"PtKeys".
-/

namespace TiltedCore

open Finset

variable {n : ℕ}

theorem revKey_lt_iff (r x y : Fin n) : revKey r x < revKey r y ↔ keyR r y < keyR r x := by
  have hx := keyR_lt r x
  have hy := keyR_lt r y
  unfold revKey
  omega

theorem revKey_injective (r : Fin n) : Function.Injective (revKey r) := by
  intro x y hxy
  have hx := keyR_lt r x
  have hy := keyR_lt r y
  unfold revKey at hxy
  exact keyR_injective r (by omega)

theorem mem_cycIco (a b x : Fin n) : x ∈ cycIco a b ↔ keyR a x < keyR a b := by
  simp [cycIco]

theorem cycIco_self (r : Fin n) : cycIco r r = ∅ := by
  ext x
  simp [mem_cycIco, keyR_self]

theorem cycIco_lower (r i : Fin n) :
    ∀ e ∈ cycIco r i, ∀ e' : Fin n, keyR r e' < keyR r e → e' ∈ cycIco r i := by
  intro e he e' h
  rw [mem_cycIco] at he ⊢
  omega

theorem cycIco_revKey_upper (r i : Fin n) :
    ∀ e ∈ cycIco r i, ∀ e' : Fin n, revKey r e < revKey r e' → e' ∈ cycIco r i := by
  intro e he e' h
  rw [revKey_lt_iff] at h
  exact cycIco_lower r i e he e' h

theorem cycIco_compl (r i : Fin n) (h : i ≠ r) : cycIco i r = (cycIco r i)ᶜ := by
  have h' : i.val ≠ r.val := fun e => h (Fin.ext e)
  ext x
  rw [Finset.mem_compl, mem_cycIco, mem_cycIco, keyR_eq, keyR_eq, keyR_eq, keyR_eq]
  have := x.isLt
  have := i.isLt
  have := r.isLt
  split_ifs <;> omega

theorem cycIco_upper (r i : Fin n) :
    ∀ e ∈ cycIco i r, ∀ e' : Fin n, keyR r e < keyR r e' → e' ∈ cycIco i r := by
  intro e he e' h
  rw [mem_cycIco] at he ⊢
  rw [keyR_eq, keyR_eq] at he h ⊢
  have := e.isLt
  have := e'.isLt
  have := i.isLt
  have := r.isLt
  split_ifs at he h ⊢ <;> omega

theorem compl_cycIco_upper (r i : Fin n) :
    ∀ e ∈ (cycIco r i)ᶜ, ∀ e' : Fin n, keyR r e < keyR r e' → e' ∈ (cycIco r i)ᶜ := by
  intro e he e' h
  rw [Finset.mem_compl, mem_cycIco] at he ⊢
  omega

theorem keyR_lt_iff_in (r r' : Fin n) :
    ∀ e ∈ cycIco r r', ∀ e' ∈ cycIco r r', (keyR r e < keyR r e' ↔ keyR r' e < keyR r' e') := by
  intro e he e' he'
  rw [mem_cycIco] at he he'
  rw [keyR_eq, keyR_eq] at he he' ⊢
  rw [keyR_eq r' e, keyR_eq r' e']
  have := e.isLt
  have := e'.isLt
  have := r'.isLt
  have := r.isLt
  split_ifs at he he' ⊢ <;> omega

theorem keyR_lt_iff_out (r r' : Fin n) :
    ∀ e ∉ cycIco r r', ∀ e' ∉ cycIco r r', (keyR r e < keyR r e' ↔ keyR r' e < keyR r' e') := by
  intro e he e' he'
  rw [mem_cycIco] at he he'
  rw [keyR_eq, keyR_eq] at he he' ⊢
  rw [keyR_eq r' e, keyR_eq r' e']
  have := e.isLt
  have := e'.isLt
  have := r'.isLt
  have := r.isLt
  split_ifs at he he' ⊢ <;> omega

theorem revKey_lt_iff_in (r r' : Fin n) :
    ∀ e ∈ cycIco r r', ∀ e' ∈ cycIco r r',
      (revKey r e < revKey r e' ↔ revKey r' e < revKey r' e') := by
  intro e he e' he'
  rw [revKey_lt_iff, revKey_lt_iff]
  exact keyR_lt_iff_in r r' e' he' e he

theorem revKey_lt_iff_out (r r' : Fin n) :
    ∀ e ∉ cycIco r r', ∀ e' ∉ cycIco r r',
      (revKey r e < revKey r e' ↔ revKey r' e < revKey r' e') := by
  intro e he e' he'
  rw [revKey_lt_iff, revKey_lt_iff]
  exact keyR_lt_iff_out r r' e' he' e he

theorem inter_cycIco_eq_filter (r i : Fin n) (A : Finset (Fin n)) :
    A ∩ cycIco r i = A.filter fun x => keyR r x < keyR r i := by
  ext x
  simp [cycIco]

theorem exists_keyR_eq (r : Fin n) (c : ℕ) (hc : c < n) : ∃ i : Fin n, keyR r i = c := by
  have hr := r.isLt
  by_cases h : r.val + c < n
  · refine ⟨⟨r.val + c, h⟩, ?_⟩
    rw [keyR_of_le (by simp)]
    simp
  · refine ⟨⟨r.val + c - n, by omega⟩, ?_⟩
    rw [keyR_of_lt (by simp; omega)]
    simp
    omega

theorem filter_keyR_lt_of_ge (r : Fin n) (A : Finset (Fin n)) (c : ℕ) (hc : n ≤ c) :
    (A.filter fun x => keyR r x < c) = A := by
  rw [Finset.filter_eq_self]
  intro x _
  have := keyR_lt r x
  omega

theorem card_inter_add_card_inter_compl (A S : Finset (Fin n)) :
    (A ∩ S).card + (A ∩ Sᶜ).card = A.card := by
  have := Finset.card_filter_add_card_filter_not (s := A) (fun x => x ∈ S)
  rw [← Finset.filter_mem_eq_inter, ← Finset.filter_mem_eq_inter]
  simpa [Finset.filter_mem_eq_inter] using this

theorem card_filter_keyR_succ (r : Fin n) (A : Finset (Fin n)) (x : Fin n) :
    (A.filter fun y => keyR r y < keyR r x + 1).card =
      (A.filter fun y => keyR r y < keyR r x).card + (if x ∈ A then 1 else 0) := by
  have hsplit : (A.filter fun y => keyR r y < keyR r x + 1) =
      (A.filter fun y => keyR r y < keyR r x) ∪ (A.filter fun y => y = x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hy, hlt⟩
      by_cases he : keyR r y = keyR r x
      · exact Or.inr ⟨hy, keyR_injective r he⟩
      · exact Or.inl ⟨hy, by omega⟩
    · rintro (⟨hy, hlt⟩ | ⟨hy, rfl⟩)
      · exact ⟨hy, by omega⟩
      · exact ⟨hy, by omega⟩
  rw [hsplit, Finset.card_union_of_disjoint]
  · congr 1
    rw [Finset.filter_eq']
    split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_filter] at hy hy'
    rw [hy'.2] at hy
    omega

theorem galeLe_card {r : Fin n} {A B : Finset (Fin n)} (h : galeLe r A B) : A.card = B.card := by
  rw [← rKeys_length r A, ← rKeys_length r B]
  exact List.Forall₂.length_eq h

theorem galeLe_count_cycIco {r : Fin n} {A B : Finset (Fin n)} (h : galeLe r A B) (i : Fin n) :
    (B ∩ cycIco r i).card ≤ (A ∩ cycIco r i).card := by
  rw [inter_cycIco_eq_filter, inter_cycIco_eq_filter]
  exact (galeLe_iff_count (galeLe_card h)).1 h (keyR r i)

theorem galeLe_of_count_cycIco {r : Fin n} {A B : Finset (Fin n)} (hc : A.card = B.card)
    (h : ∀ i : Fin n, (B ∩ cycIco r i).card ≤ (A ∩ cycIco r i).card) : galeLe r A B := by
  rw [galeLe_iff_count hc]
  intro c
  by_cases hcn : c < n
  · obtain ⟨i, hi⟩ := exists_keyR_eq r c hcn
    have := h i
    rw [inter_cycIco_eq_filter, inter_cycIco_eq_filter, hi] at this
    exact this
  · rw [filter_keyR_lt_of_ge r A c (by omega), filter_keyR_lt_of_ge r B c (by omega), hc]

theorem card_inter_cycIco_eq {r r' : Fin n} {A B : Finset (Fin n)} (h : galeLe r A B)
    (h' : galeLe r' A B) : (A ∩ cycIco r r').card = (B ∩ cycIco r r').card := by
  by_cases hrr : r = r'
  · subst hrr
    simp [cycIco_self]
  have h1 := galeLe_count_cycIco h r'
  have h2 := galeLe_count_cycIco h' r
  rw [cycIco_compl r r' (Ne.symm hrr)] at h2
  have hA := card_inter_add_card_inter_compl A (cycIco r r')
  have hB := card_inter_add_card_inter_compl B (cycIco r r')
  have hc := galeLe_card h
  omega

theorem eq_of_count_cycIco {r : Fin n} {A B : Finset (Fin n)} (hc : A.card = B.card)
    (h : ∀ i : Fin n, (A ∩ cycIco r i).card = (B ∩ cycIco r i).card) : A = B := by
  have hall : ∀ c : ℕ, (A.filter fun x => keyR r x < c).card =
      (B.filter fun x => keyR r x < c).card := by
    intro c
    by_cases hcn : c < n
    · obtain ⟨i, hi⟩ := exists_keyR_eq r c hcn
      have := h i
      rw [inter_cycIco_eq_filter, inter_cycIco_eq_filter, hi] at this
      exact this
    · rw [filter_keyR_lt_of_ge r A c (by omega), filter_keyR_lt_of_ge r B c (by omega), hc]
  ext x
  have hA := card_filter_keyR_succ r A x
  have hB := card_filter_keyR_succ r B x
  rw [hall, hall] at hA
  constructor
  · intro hx
    by_contra hx'
    simp only [hx, hx', ite_true, ite_false] at hA hB
    omega
  · intro hx
    by_contra hx'
    simp only [hx, hx', ite_true, ite_false] at hA hB
    omega

end TiltedCore
