import conjectures.round_selection.Arr
import conjectures.round_selection.PickX
import conjectures.round_selection.Pick

/-!
The adversary for the middle place, round by round, with the numbers left free.
-/

namespace Rounds

open Finset

variable {n : ℕ}

open Classical in
/-- Where the adversary stands after `i` rounds. The wanted place is `t`. -/
def State {k : ℕ} (Q : Fin (k + 1) → Equiv.Perm (Fin n) → SimpleGraph (Fin n)) (t i V a g : ℕ) : Prop :=
  ∃ (b : Fin n → ℕ) (A B : Finset (Fin n)) (lv : Fin n → ℕ) (R : Fin n → Fin n → Prop) (m : ℕ) (σ0 : Equiv.Perm (Fin n)),
    Fam b B lv R σ0 ∧ (∀ x, b x = m ↔ x ∈ A ∨ x ∈ B) ∧ Disjoint A B ∧ (∀ x y, b x = b y → x = y ∨ b x = m) ∧
    (∀ x y z, R x y → R y z → R x z) ∧ (∀ x y, R x y → x ∈ A ∧ y ∈ A) ∧ #A = 4 * (V * a) ∧
    (∀ l < V, #{x ∈ B | lv x = l} = a) ∧ (∀ x ∈ B, lv x < V) ∧
    2 * (V * a) ≤ #{x ∈ A | #{y ∈ A | R x y ∨ R y x} ≤ g} ∧ #{x | b x < m} + 2 * (V * a) = t ∧
    ∀ j : Fin (k + 1), (j : ℕ) < i → ∀ σ τ, Fam b B lv R σ → Fam b B lv R τ → SameAnswers (Q j σ) σ τ

open Classical in
lemma high (d : Fin n → ℕ) (E : Finset (Fin n)) (Δ : ℕ) : Δ * #{x ∈ E | Δ < d x} ≤ ∑ x ∈ E, d x := by
  calc Δ * #{x ∈ E | Δ < d x} = ∑ x ∈ E with Δ < d x, Δ := by simp [mul_comm]
    _ ≤ ∑ x ∈ E with Δ < d x, d x := sum_le_sum fun y hy => (mem_filter.mp hy).2.le
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

open Classical in
lemma deg_sum (H : SimpleGraph (Fin n)) : ∑ x, #{y | H.Adj x y} = 2 * H.edgeSet.ncard := by
  have h2 := H.sum_degrees_eq_twice_card_edges
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset] at h2
  rw [← h2]
  refine sum_congr rfl fun y _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext x; simp

open Classical in
/-- A level with few questions. -/
lemma good_level (d : Fin n → ℕ) (B : Finset (Fin n)) (lv : Fin n → ℕ) {V e : ℕ} (hV : 0 < V) (hlv : ∀ x ∈ B, lv x < V)
    (hd : ∑ x, d x ≤ 2 * e) : ∃ l < V, V * ∑ x ∈ B with lv x = l, d x ≤ 2 * e := by
  obtain ⟨E, hE⟩ : ∃ E, E = 2 * e := ⟨_, rfl⟩
  rw [← hE] at hd ⊢
  by_contra hcon
  push Not at hcon
  have h1 : ∑ l ∈ range V, ∑ x ∈ B with lv x = l, d x = ∑ x ∈ B, d x :=
    sum_fiberwise_of_maps_to (fun x hx => mem_range.mpr (hlv x hx)) d
  have h2 : ∑ _l ∈ range V, E < ∑ l ∈ range V, V * ∑ x ∈ B with lv x = l, d x :=
    sum_lt_sum_of_nonempty ⟨0, mem_range.mpr hV⟩ fun l hl => hcon l (mem_range.mp hl)
  rw [← mul_sum, h1, sum_const, card_range, smul_eq_mul] at h2
  have h3 := Nat.lt_of_mul_lt_mul_left h2
  have h4 : ∑ x ∈ B, d x ≤ ∑ x, d x := sum_le_sum_of_subset (subset_univ _)
  omega

open Classical in
/-- Half of `X` has few things below and above. -/
lemma half_few (X : Finset (Fin n)) (R : Fin n → Fin n → Prop) (K : ℕ) (hK : 0 < K) (hX : 0 < #X)
    (h : ∑ y ∈ X, (1 + #{u | R u y}) ≤ (#X + 1) * K) : #X ≤ 2 * #{x ∈ X | #{y ∈ X | R x y ∨ R y x} ≤ 8 * K} := by
  have h1 : ∑ x ∈ X, #{y ∈ X | R x y ∨ R y x} ≤ 2 * ∑ y ∈ X, #{u | R u y} := by
    calc _ ≤ ∑ x ∈ X, (#{y ∈ X | R x y} + #{y ∈ X | R y x}) := by
          refine sum_le_sum fun x _ => ?_
          rw [filter_or]; exact card_union_le _ _
      _ = ∑ x ∈ X, #{y ∈ X | R x y} + ∑ x ∈ X, #{y ∈ X | R y x} := sum_add_distrib
      _ = ∑ x ∈ X, #{y ∈ X | R y x} + ∑ x ∈ X, #{y ∈ X | R y x} := by
          congr 1; simp only [card_filter]; exact sum_comm
      _ ≤ _ := by
          rw [two_mul]
          have : ∑ x ∈ X, #{y ∈ X | R y x} ≤ ∑ y ∈ X, #{u | R u y} :=
            sum_le_sum fun x _ => card_le_card (filter_subset_filter _ (subset_univ _))
          omega
  have h2 := high (fun x => #{y ∈ X | R x y ∨ R y x}) X (8 * K)
  have h3 := card_filter_add_card_filter_not (s := X) (fun x => #{y ∈ X | R x y ∨ R y x} ≤ 8 * K)
  simp only [not_le] at h3
  have h4 : ∑ y ∈ X, #{u | R u y} ≤ ∑ y ∈ X, (1 + #{u | R u y}) := sum_le_sum fun _ _ => by omega
  have h5 : (#X + 1) * K ≤ 2 * #X * K := Nat.mul_le_mul_right _ (by omega)
  have h6 : 4 * K * (2 * #{x ∈ X | 8 * K < #{y ∈ X | R x y ∨ R y x}}) ≤ 4 * K * #X := by
    calc _ = 8 * K * #{x ∈ X | 8 * K < #{y ∈ X | R x y ∨ R y x}} := by ring
      _ ≤ 2 * (2 * #X * K) := h2.trans (h1.trans (by omega))
      _ = _ := by ring
  have h7 := Nat.le_of_mul_le_mul_left h6 (by omega)
  omega

end Rounds
