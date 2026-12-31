import Mathlib

/-!
Choose things one by one: each new one is put above the earlier ones, so that few things are known below or above it.
-/

namespace Rounds

open Finset

variable {n : ℕ}

open Classical in
/-- Among many candidates one has few neighbours in `B` and little weight on its neighbours in `X`. -/
lemma good_one (H : SimpleGraph (Fin n)) (C B X : Finset (Fin n)) (Δ c Z : ℕ) (p : Fin n → ℕ) (hc : 0 < c) (hC : c ≤ #C)
    (hB : ∀ y ∈ B, #{x ∈ C | H.Adj x y} ≤ Δ) (hX : ∀ y ∈ X, #{x ∈ C | H.Adj x y} ≤ Δ) (hZ : ∑ y ∈ X, p y < Z) (hB0 : 0 < #B) :
    ∃ x ∈ C, c * #{y ∈ B | H.Adj x y} ≤ 2 * Δ * #B ∧ c * ∑ y ∈ X with H.Adj x y, p y ≤ 2 * Δ * Z := by
  have key : ∀ (S : Finset (Fin n)) (q : Fin n → ℕ), (∀ y ∈ S, #{x ∈ C | H.Adj x y} ≤ Δ) →
      ∑ x ∈ C, ∑ y ∈ S with H.Adj x y, q y ≤ Δ * ∑ y ∈ S, q y := by
    intro S q hS
    simp only [sum_filter]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hS y hy)
  have h1 := key B (fun _ => 1) hB
  have h2 := key X p hX
  simp only [sum_const, smul_eq_mul, mul_one] at h1
  by_contra hcon
  push Not at hcon
  have h3 : ∀ x ∈ C, 2 * Δ * Z * #B < c * (Z * #{y ∈ B | H.Adj x y} + #B * ∑ y ∈ X with H.Adj x y, p y) := by
    intro x hx
    by_cases h : c * #{y ∈ B | H.Adj x y} ≤ 2 * Δ * #B
    · have := Nat.mul_lt_mul_of_pos_right (hcon x hx h) hB0
      calc _ < c * (∑ y ∈ X with H.Adj x y, p y) * #B := this
        _ ≤ c * (∑ y ∈ X with H.Adj x y, p y) * #B + c * (Z * #{y ∈ B | H.Adj x y}) := Nat.le_add_right _ _
        _ = _ := by ring
    · have := Nat.mul_lt_mul_of_pos_right (not_le.mp h) (show 0 < Z by omega)
      calc 2 * Δ * Z * #B = 2 * Δ * #B * Z := by ring
        _ < c * #{y ∈ B | H.Adj x y} * Z := this
        _ ≤ c * #{y ∈ B | H.Adj x y} * Z + c * (#B * ∑ y ∈ X with H.Adj x y, p y) := Nat.le_add_right _ _
        _ = _ := by ring
  have h4 := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < #C)) h3
  rw [sum_const, smul_eq_mul, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at h4
  have h5 : Z * ∑ x ∈ C, #{y ∈ B | H.Adj x y} + #B * ∑ x ∈ C, ∑ y ∈ X with H.Adj x y, p y ≤ 2 * Δ * Z * #B := by
    calc _ ≤ Z * (Δ * #B) + #B * (Δ * Z) :=
          add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ hZ.le)))
      _ = _ := by ring
  have h6 := Nat.mul_le_mul_left c h5
  have h7 := Nat.mul_le_mul_right (2 * Δ * Z * #B) hC
  omega

open Classical in
lemma pickX (H : SimpleGraph (Fin n)) (R : Fin n → Fin n → Prop) (hirr : ∀ x, ¬ R x x) (C B0 : Finset (Fin n))
    (Δ c g w : ℕ) (hc : 0 < c) (hδ : 2 * Δ < c) (hin : ∀ x ∈ C, #{y | H.Adj x y} ≤ Δ) (hB : ∀ y ∈ B0, #{x | H.Adj y x} ≤ Δ)
    (hR : ∀ x ∈ C, #{y ∈ C | R x y ∨ R y x} ≤ g) (hC : c + w * (1 + g) ≤ #C) (hB0 : 0 < #B0) (t : ℕ) (ht : t ≤ w) :
    ∃ X ⊆ C, ∃ B ⊆ B0, ∃ R' : Fin n → Fin n → Prop, ∃ r : Fin n → ℕ, #X = t ∧
      (∀ x ∈ X, ∀ y ∈ X, ¬ R x y) ∧ (∀ x ∈ X, ∀ y ∈ B, ¬ H.Adj x y) ∧ (∀ x y z, R' x y → R' y z → R' x z) ∧
      (∀ x y, R' x y → x ∈ X ∧ y ∈ X) ∧ (∀ x y, R' x y → r x < r y) ∧
      (∀ x ∈ X, ∀ y ∈ X, H.Adj x y → R' x y ∨ R' y x) ∧ #B0 * (c - 2 * Δ) ^ t ≤ #B * c ^ t ∧
      (1 + ∑ y ∈ X, (1 + #{u | R' u y})) * c ^ t ≤ (t + 1) * (c + 2 * Δ) ^ t := by
  induction t with
  | zero => exact ⟨∅, by simp, B0, Subset.rfl, fun _ _ => False, fun _ => 0, by simp⟩
  | succ t ih =>
    obtain ⟨X, hX, B, hBB, R', r, hcard, hfree, hno, htr, hRX, hr, hadj, hsize, hZ⟩ := ih (by omega)
    have hBpos : 0 < #B := by
      by_contra h
      have h0 : #B = 0 := by omega
      rw [h0, zero_mul] at hsize
      have : 0 < #B0 * (c - 2 * Δ) ^ t := Nat.mul_pos hB0 (Nat.pow_pos (by omega))
      omega
    set N : Finset (Fin n) := X.biUnion fun x => {y ∈ C | R x y ∨ R y x} with hN
    have hNc : #N ≤ t * g := by
      refine card_biUnion_le.trans ?_
      calc _ ≤ ∑ _x ∈ X, g := sum_le_sum fun x hx => hR x (hX hx)
        _ = _ := by simp [hcard]
    set P := C \ (X ∪ N) with hP
    have h1 : c ≤ #P := by
      have a1 := le_card_sdiff (X ∪ N) C
      have a2 := card_union_le X N
      have a3 : t * (1 + g) ≤ w * (1 + g) := Nat.mul_le_mul_right _ (by omega)
      have a4 : t * (1 + g) = t + t * g := by ring
      rw [← hP] at a1; omega
    have hdeg : ∀ y, #{x | H.Adj y x} ≤ Δ → #{x ∈ P | H.Adj x y} ≤ Δ := fun y hy =>
      (card_le_card fun x hx => by
        simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2.symm).trans hy
    set Z := 1 + ∑ y ∈ X, (1 + #{u | R' u y}) with hZd
    obtain ⟨x, hx, hxB, hxZ⟩ := good_one H P B X Δ c Z (fun y => 1 + #{u | R' u y}) hc h1
      (fun y hy => hdeg y (hB y (hBB hy))) (fun y hy => hdeg y (hin y (hX hy))) (by omega) hBpos
    rw [hP, mem_sdiff, mem_union, not_or] at hx
    obtain ⟨hxC, hxX, hxN⟩ := hx
    have hne : ∀ y ∈ X, y ≠ x := fun y hy h => hxX (h ▸ hy)
    have hN' : ∀ y ∈ X, ¬ (R y x ∨ R x y) := fun y hy h => hxN (mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hxC, h⟩⟩)
    set D : Fin n → Prop := fun u => ∃ y ∈ X, H.Adj x y ∧ (u = y ∨ R' u y) with hD
    have hDX : ∀ u, D u → u ∈ X := by
      rintro u ⟨y, hy, _, rfl | h⟩
      · exact hy
      · exact (hRX _ _ h).1
    have hx1 : ∀ u, ¬ R' u x := fun u h => hxX (hRX _ _ h).2
    have hx2 : ∀ u, ¬ R' x u := fun u h => hxX (hRX _ _ h).1
    obtain ⟨R2, hR2⟩ : ∃ R2 : Fin n → Fin n → Prop, ∀ u v, R2 u v ↔ (R' u v ∨ (v = x ∧ D u)) := ⟨_, fun _ _ => Iff.rfl⟩
    refine ⟨insert x X, insert_subset hxC hX, {y ∈ B | ¬ H.Adj x y}, (filter_subset _ _).trans hBB, R2, Function.update r x (1 + ∑ y ∈ X, r y), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hxX, hcard]
    · intro y hy z hz h
      rcases mem_insert.mp hy with h1 | h1 <;> rcases mem_insert.mp hz with h2 | h2
      · rw [h1, h2] at h; exact hirr _ h
      · exact hN' z h2 (Or.inr (h1 ▸ h))
      · exact hN' y h1 (Or.inl (h2 ▸ h))
      · exact hfree y h1 z h2 h
    · intro y hy z hz
      rw [mem_filter] at hz
      rcases mem_insert.mp hy with rfl | hy
      · exact hz.2
      · exact hno y hy z hz.1
    · simp only [hR2]
      rintro u v z (h | ⟨rfl, h⟩) (h' | ⟨rfl, h'⟩)
      · exact Or.inl (htr _ _ _ h h')
      · obtain ⟨y, hy, hxy, rfl | h''⟩ := h'
        · exact Or.inr ⟨rfl, _, hy, hxy, Or.inr h⟩
        · exact Or.inr ⟨rfl, y, hy, hxy, Or.inr (htr _ _ _ h h'')⟩
      · exact absurd h' (hx2 _)
      · exact absurd (hDX _ h') hxX
    · simp only [hR2]
      rintro u v (h | ⟨rfl, h⟩)
      · exact ⟨mem_insert_of_mem (hRX _ _ h).1, mem_insert_of_mem (hRX _ _ h).2⟩
      · exact ⟨mem_insert_of_mem (hDX _ h), mem_insert_self _ _⟩
    · simp only [hR2]
      rintro u v (h | ⟨rfl, h⟩)
      · rw [Function.update_of_ne (hne _ (hRX _ _ h).1), Function.update_of_ne (hne _ (hRX _ _ h).2)]; exact hr _ _ h
      · rw [Function.update_of_ne (hne _ (hDX _ h)), Function.update_self]
        have := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (hDX _ h); omega
    · simp only [hR2]
      intro y hy z hz h
      rcases mem_insert.mp hy with h1 | h1 <;> rcases mem_insert.mp hz with h2 | h2
      · exact absurd (h1.trans h2.symm) h.ne
      · exact Or.inr (Or.inr ⟨h1, z, h2, h1 ▸ h, Or.inl rfl⟩)
      · exact Or.inl (Or.inr ⟨h2, y, h1, h2 ▸ h.symm, Or.inl rfl⟩)
      · exact (hadj y h1 z h2 h).imp Or.inl Or.inl
    · have h2 := card_filter_add_card_filter_not (s := B) (fun y => H.Adj x y)
      have h3 : #B * (c - 2 * Δ) ≤ #{y ∈ B | ¬ H.Adj x y} * c := by
        rw [Nat.mul_sub, ← h2, add_mul]
        have : (#{y ∈ B | H.Adj x y} + #{y ∈ B | ¬ H.Adj x y}) * (2 * Δ) = 2 * Δ * #B := by rw [h2, mul_comm]
        rw [this]
        have : #{y ∈ B | H.Adj x y} * c = c * #{y ∈ B | H.Adj x y} := mul_comm _ _
        omega
      calc #B0 * (c - 2 * Δ) ^ (t + 1) = (#B0 * (c - 2 * Δ) ^ t) * (c - 2 * Δ) := by ring
        _ ≤ (#B * c ^ t) * (c - 2 * Δ) := Nat.mul_le_mul_right _ hsize
        _ = (#B * (c - 2 * Δ)) * c ^ t := by ring
        _ ≤ (#{y ∈ B | ¬ H.Adj x y} * c) * c ^ t := Nat.mul_le_mul_right _ h3
        _ = _ := by ring
    · have e1 : ∀ y ∈ X, #{u | R2 u y} = #{u | R' u y} := fun y hy => by
        congr 1; ext u; simp [hR2, hne y hy]
      have e2 : #{u | R2 u x} ≤ ∑ y ∈ X with H.Adj x y, (1 + #{u | R' u y}) := by
        calc _ ≤ #(({y ∈ X | H.Adj x y}).biUnion fun y => insert y ({u | R' u y} : Finset (Fin n))) := by
              refine card_le_card fun u hu => ?_
              simp only [mem_filter, mem_univ, true_and, hR2, hx1, false_or] at hu
              obtain ⟨y, hy, hxy, h⟩ := hu
              rw [mem_biUnion]
              exact ⟨y, mem_filter.mpr ⟨hy, hxy⟩, by simpa using h⟩
          _ ≤ _ := card_biUnion_le
          _ ≤ _ := sum_le_sum fun y _ => (card_insert_le _ _).trans (by omega)
      have e6 : ∑ y ∈ X, (1 + #{u | R2 u y}) = ∑ y ∈ X, (1 + #{u | R' u y}) :=
        sum_congr rfl fun y hy => by rw [e1 y hy]
      rw [sum_insert hxX]
      rw [e6]
      have e3 : c * #{u | R2 u x} ≤ 2 * Δ * Z := (Nat.mul_le_mul_left _ e2).trans hxZ
      set W := #{u | R2 u x}
      have e4 : 1 + (1 + W + ∑ y ∈ X, (1 + #{u | R' u y})) = Z + 1 + W := by omega
      rw [e4]
      have e5 : c ^ t ≤ (c + 2 * Δ) ^ t := Nat.pow_le_pow_left (by omega) t
      calc (Z + 1 + W) * c ^ (t + 1) = (c * Z + c + c * W) * c ^ t := by ring
        _ ≤ (c * Z + c + 2 * Δ * Z) * c ^ t := Nat.mul_le_mul_right _ (by omega)
        _ = (c + 2 * Δ) * (Z * c ^ t) + c * c ^ t := by ring
        _ ≤ (c + 2 * Δ) * ((t + 1) * (c + 2 * Δ) ^ t) + (c + 2 * Δ) * (c + 2 * Δ) ^ t :=
          add_le_add (Nat.mul_le_mul_left _ hZ) (Nat.mul_le_mul (by omega) e5)
        _ = _ := by ring

end Rounds
