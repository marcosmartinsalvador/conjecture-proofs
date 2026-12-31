import conjectures.round_selection.Adv

/-!
One round of the adversary for the middle place.
-/

namespace Rounds

open Finset

variable {n : ℕ}

open Classical in
/-- What the adversary chooses in one round: `X` in `A` and `Y` in one level of `B`. -/
lemma choose_parts (H : SimpleGraph (Fin n)) {A B : Finset (Fin n)} {lv : Fin n → ℕ} {R : Fin n → Fin n → Prop}
    (hirr : ∀ x, ¬ R x x) {e V a g : ℕ} (he : H.edgeSet.ncard ≤ e) (hV : 0 < V) (ha : 0 < a)
    (hlev : ∀ l < V, #{x ∈ B | lv x = l} = a) (hlv : ∀ x ∈ B, lv x < V)
    (hfew : 2 * (V * a) ≤ #{x ∈ A | #{y ∈ A | R x y ∨ R y x} ≤ g})
    {Δ c V' a' K : ℕ} (hΔ0 : 0 < Δ) (hΔ : 4 * e ≤ Δ * (V * a)) (hc : 2 * Δ < c) (hw0 : 0 < V' * a')
    (hC : c + 4 * (V' * a') * (1 + g) ≤ V * a) (hK1 : (c + 2 * Δ) ^ (4 * (V' * a')) ≤ K * c ^ (4 * (V' * a')))
    (hK2 : c ^ (4 * (V' * a')) ≤ K * (c - 2 * Δ) ^ (4 * (V' * a'))) (hB : 2 * K * (1 + V' * a' + a' * Δ) ≤ a) :
    ∃ l < V, ∃ X ⊆ A, ∃ Y : Finset (Fin n), ∃ f r : Fin n → ℕ, ∃ R' : Fin n → Fin n → Prop,
      (∀ y ∈ Y, y ∈ B ∧ lv y = l) ∧ #X = 4 * (V' * a') ∧ (∀ x ∈ X, #{y ∈ A | R x y ∨ R y x} ≤ g) ∧
      (∀ x ∈ X, ∀ y ∈ X, ¬ R x y) ∧ (∀ x ∈ X, ∀ y ∈ Y, ¬ H.Adj x y) ∧ (∀ x y z, R' x y → R' y z → R' x z) ∧
      (∀ x y, R' x y → x ∈ X ∧ y ∈ X) ∧ (∀ x y, R' x y → r x < r y) ∧
      (∀ x ∈ X, ∀ y ∈ X, H.Adj x y → R' x y ∨ R' y x) ∧
      (∀ l < V', #{x ∈ Y | f x = l} = a') ∧ (∀ x ∈ Y, f x < V') ∧ (∀ x ∈ Y, ∀ y ∈ Y, H.Adj x y → f x ≠ f y) ∧
      2 * (V' * a') ≤ #{x ∈ X | #{y ∈ X | R' x y ∨ R' y x} ≤ 8 * K} := by
  have hc0 : 0 < c := by omega
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, zero_mul] at hK2
      have : 0 < c ^ (4 * (V' * a')) := Nat.pow_pos hc0
      omega
    · exact h
  have hS0 : 0 < V * a := Nat.mul_pos hV ha
  have hd : ∑ x, #{y | H.Adj x y} ≤ 2 * e := by rw [deg_sum]; omega
  obtain ⟨l, hl, hle⟩ := good_level (fun x => #{y | H.Adj x y}) B lv hV hlv hd
  -- the level without the things that are asked too often
  set B1 : Finset (Fin n) := {x ∈ {x ∈ B | lv x = l} | ¬ Δ < #{y | H.Adj x y}} with hB1
  have hB1c : a ≤ 2 * #B1 := by
    have a1 := high (fun x => #{y | H.Adj x y}) {x ∈ B | lv x = l} Δ
    have a2 : #{x ∈ {x ∈ B | lv x = l} | Δ < #{y | H.Adj x y}} + #B1 = #{x ∈ B | lv x = l} := by
      rw [hB1]; exact card_filter_add_card_filter_not (s := {x ∈ B | lv x = l}) (fun x => Δ < #{y | H.Adj x y})
    rw [hlev l hl] at a2
    have a3 : V * Δ * (2 * #{x ∈ {x ∈ B | lv x = l} | Δ < #{y | H.Adj x y}}) ≤ V * Δ * a := by
      calc _ = 2 * (V * (Δ * #{x ∈ {x ∈ B | lv x = l} | Δ < #{y | H.Adj x y}})) := by ring
        _ ≤ 2 * (2 * e) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ a1).trans hle)
        _ ≤ Δ * (V * a) := by omega
        _ = _ := by ring
    have a4 := Nat.le_of_mul_le_mul_left a3 (Nat.mul_pos hV hΔ0)
    omega
  -- the same in `A`
  set A0 : Finset (Fin n) := {x ∈ A | #{y ∈ A | R x y ∨ R y x} ≤ g} with hA0
  set C1 : Finset (Fin n) := {x ∈ A0 | ¬ Δ < #{y | H.Adj x y}} with hC1
  have hC1c : V * a ≤ #C1 := by
    have a1 := high (fun x => #{y | H.Adj x y}) A0 Δ
    have a2 : #{x ∈ A0 | Δ < #{y | H.Adj x y}} + #C1 = #A0 := by
      rw [hC1]; exact card_filter_add_card_filter_not (s := A0) (fun x => Δ < #{y | H.Adj x y})
    have a3 : ∑ x ∈ A0, #{y | H.Adj x y} ≤ ∑ x, #{y | H.Adj x y} := sum_le_sum_of_subset (subset_univ _)
    have a4 : Δ * (2 * #{x ∈ A0 | Δ < #{y | H.Adj x y}}) ≤ Δ * (V * a) := by
      calc _ = 2 * (Δ * #{x ∈ A0 | Δ < #{y | H.Adj x y}}) := by ring
        _ ≤ 2 * (2 * e) := Nat.mul_le_mul_left _ (a1.trans (a3.trans hd))
        _ ≤ _ := by omega
    have a5 := Nat.le_of_mul_le_mul_left a4 hΔ0
    omega
  have hC1A : ∀ x ∈ C1, x ∈ A ∧ #{y ∈ A | R x y ∨ R y x} ≤ g := fun x hx => by
    rw [hC1, mem_filter, hA0, mem_filter] at hx; exact hx.1
  obtain ⟨X, hX, B', hBB, R', r, hXc, hfree, hno, htr, hRX, hr, hadj, hsize, hZ⟩ :=
    pickX H R hirr C1 B1 Δ c g (4 * (V' * a')) hc0 hc (fun x hx => not_lt.mp (mem_filter.mp hx).2)
      (fun x hx => not_lt.mp (mem_filter.mp hx).2)
      (fun x hx => (card_le_card (filter_subset_filter _ fun y hy => (hC1A y hy).1)).trans (hC1A x hx).2)
      (hC.trans hC1c) (by omega) _ le_rfl
  have hB' : 1 + V' * a' + a' * Δ ≤ #B' := by
    have a0 : 0 < (c - 2 * Δ) ^ (4 * (V' * a')) := Nat.pow_pos (by omega)
    have a1 : #B1 * (c - 2 * Δ) ^ (4 * (V' * a')) ≤ K * #B' * (c - 2 * Δ) ^ (4 * (V' * a')) := by
      calc _ ≤ #B' * c ^ (4 * (V' * a')) := hsize
        _ ≤ #B' * (K * (c - 2 * Δ) ^ (4 * (V' * a'))) := Nat.mul_le_mul_left _ hK2
        _ = _ := by ring
    have a2 := Nat.le_of_mul_le_mul_right a1 a0
    have a3 : 2 * K * (1 + V' * a' + a' * Δ) ≤ 2 * K * #B' := by
      calc _ ≤ a := hB
        _ ≤ 2 * #B1 := hB1c
        _ ≤ 2 * (K * #B') := Nat.mul_le_mul_left _ a2
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left a3 (by omega)
  obtain ⟨Y, hY, f, _, _, hYc, hf, hfp, _, _⟩ := pick H B' ∅ Δ 0 1 V' a' one_pos
    (fun x hx => (card_le_card (filter_subset_filter _ (subset_univ _))).trans
      (not_lt.mp (mem_filter.mp (hBB hx)).2)) (by simp) hB' _ le_rfl
  have hYB : ∀ y ∈ Y, y ∈ B ∧ lv y = l := fun y hy => by
    have := hBB (hY hy)
    rw [hB1, mem_filter, mem_filter] at this; exact this.1
  have ha' : 0 < a' := Nat.pos_of_mul_pos_left hw0
  refine ⟨l, hl, X, fun x hx => (hC1A x (hX hx)).1, Y, f, r, R', hYB, hXc, fun x hx => (hC1A x (hX hx)).2, hfree,
    fun x hx y hy => hno x hx y (hY hy), htr, hRX, hr, hadj, fun l hl => (hf l).trans (level_count hl), ?_, hfp, ?_⟩
  · intro x hx
    have a1 : 0 < #{y ∈ Y | f y = f x} := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
    rw [hf] at a1
    obtain ⟨i, hi⟩ := card_pos.mp a1
    rw [mem_filter, mem_range] at hi
    rw [← hi.2, Nat.div_lt_iff_lt_mul ha']; exact hi.1
  · have a0 : 0 < c ^ (4 * (V' * a')) := Nat.pow_pos hc0
    have a1 : (1 + ∑ y ∈ X, (1 + #{u | R' u y})) * c ^ (4 * (V' * a')) ≤
        (4 * (V' * a') + 1) * K * c ^ (4 * (V' * a')) := by
      calc _ ≤ (4 * (V' * a') + 1) * (c + 2 * Δ) ^ (4 * (V' * a')) := hZ
        _ ≤ (4 * (V' * a') + 1) * (K * c ^ (4 * (V' * a'))) := Nat.mul_le_mul_left _ hK1
        _ = _ := by ring
    have a2 := Nat.le_of_mul_le_mul_right a1 a0
    have a3 := half_few X R' K hK0 (by omega) (by rw [hXc]; omega)
    omega

end Rounds
