import conjectures.erdos_579_density.Template
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
The uniform intersection bound via the Ray-Chaudhuri–Wilson rank argument.
All sets have size k. A linear dependence between the rows of the inclusion
matrix on s-subsets gives zero sums over the supersets of any s-set.
-/
open Finset Classical
namespace Oct

variable {I F : Type} [Fintype F] {k s : ℕ} {a : F → Finset I}

def Vanish (a : F → Finset I) (s : ℕ) (g : F → ℚ) : Prop :=
  ∀ U : Finset I, U.card = s → (∑ x, if U ⊆ a x then g x else 0) = 0

lemma lower [Fintype I] (size : ∀ x, (a x).card = k) {g : F → ℚ}
    (vg : Vanish a (s+1) g) (sk : s < k) : Vanish a s g := by
  intro U hu
  have z : (∑ i ∈ univ \ U, ∑ x, if insert i U ⊆ a x then g x else 0) = 0 := by
    refine sum_eq_zero fun i hi => vg _ ?_
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hu]
  rw [sum_comm] at z
  have aux (x : F) : (∑ i ∈ univ \ U, if insert i U ⊆ a x then g x else 0)
      = ((k - s : ℕ) : ℚ) * (if U ⊆ a x then g x else 0) := by
    by_cases h : U ⊆ a x
    · have eq : ((univ \ U).filter fun i => insert i U ⊆ a x) = a x \ U := by
        ext i
        simp [insert_subset_iff, h, and_comm]
      rw [← sum_filter, eq, sum_const, nsmul_eq_mul, card_sdiff_of_subset h, size, hu,
        ite_eq_left h]
    · simp [insert_subset_iff, h]
  rw [sum_congr rfl (fun x _ => aux x), ← mul_sum] at z
  exact (mul_eq_zero.mp z).resolve_left (by exact_mod_cast Nat.sub_ne_zero_of_lt sk)

lemma step [Fintype I] (size : ∀ x, (a x).card = k) {g : F → ℚ}
    (vg : Vanish a (s+1) g) (sk : s < k) (A : Finset I) (r : ℚ) :
    Vanish a s (fun x => ((A ∩ a x).card - r) * g x) := by
  intro U hu
  have v := lower size vg sk
  have z : (∑ i ∈ A, ∑ x, if insert i U ⊆ a x then g x else 0) = 0 := by
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ U
    · rw [insert_eq_of_mem hi]
      exact v U hu
    · exact vg _ (by rw [card_insert_of_notMem hi, hu])
  rw [sum_comm] at z
  have aux (x : F) : (if U ⊆ a x then (((A ∩ a x).card : ℚ) - r) * g x else 0)
      = (∑ i ∈ A, if insert i U ⊆ a x then g x else 0) -
        r * (if U ⊆ a x then g x else 0) := by
    by_cases h : U ⊆ a x
    · have eq : (A.filter fun i => insert i U ⊆ a x) = A ∩ a x := by
        ext i
        simp [insert_subset_iff, h]
      rw [← sum_filter, eq, sum_const, nsmul_eq_mul, ite_eq_left h, ite_eq_left h, sub_mul]
    · simp [insert_subset_iff, h]
  rw [sum_congr rfl (fun x _ => aux x), sum_sub_distrib, z, ← mul_sum, v _ hu, mul_zero, sub_zero]

lemma isolate [Fintype I] (size : ∀ x, (a x).card = k) (inj : Function.Injective a)
    (u : F) (sk : s ≤ k) (g : F → ℚ) (vg : Vanish a s g)
    (supp : ∀ x, g x ≠ 0 → k ≤ (a u ∩ a x).card + s) : g u = 0 := by
  induction s generalizing g with
  | zero =>
    have t := vg ∅ rfl
    simp only [empty_subset, ↓reduceIte] at t
    rw [sum_eq_single u] at t
    · exact t
    · intro x _ ne
      by_contra hn
      have sub : a u ∩ a x = a u := eq_of_subset_of_card_le inter_subset_left
        (by rw [size]; exact supp x hn)
      have same : a u = a x := eq_of_subset_of_card_le
        (by rw [← sub]; exact inter_subset_right) (by rw [size, size])
      exact ne (inj same.symm)
    · simp
  | succ s ih =>
    have st := step size vg sk (a u) ((k - (s + 1) : ℕ) : ℚ)
    have h := ih (by omega) _ st (by
      intro x hx
      obtain ⟨hd,hx⟩ := mul_ne_zero_iff.mp hx
      have hne : (a u ∩ a x).card ≠ k - (s+1) := by
        exact_mod_cast sub_ne_zero.mp hd
      have := supp x hx
      omega)
    rw [inter_self, size] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (by
      exact_mod_cast (show k ≠ k - (s+1) by omega)))

lemma intersection_bound [Fintype I] (size : ∀ x, (a x).card = k)
    (inj : Function.Injective a) (sk : s ≤ k)
    (meet : ∀ x y, k ≤ (a x ∩ a y).card + s) :
    Fintype.card F ≤ (Fintype.card I).choose s := by
  let D := (univ : Finset I).powersetCard s
  let row : F → (↥D → ℚ) := fun x U => if U.val ⊆ a x then 1 else 0
  have li : LinearIndependent ℚ row := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg u
    apply isolate size inj u sk g _ (fun x _ => meet u x)
    intro U hu
    have e := congrFun hg (⟨U, mem_powersetCard.mpr ⟨subset_univ _, hu⟩⟩ : ↥D)
    simpa [sum_apply, row] using e
  have b := li.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_coe] at b
  simpa [D] using b

lemma ratio (k s : ℕ) (sk : s ≤ k) :
    (s+1) * (3*k).choose (k-s) ≤ (3*k).choose k := by
  induction s with
  | zero => simp
  | succ s ih =>
    let r := k - (s + 1)
    have h : r + 1 = k - s := by unfold r; omega
    have d : 2 * (3*k).choose r ≤ (3*k).choose (k-s) := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < r+1 by omega)
      rw [← h, Nat.choose_succ_right_eq]
      have m : 2 * (r+1) ≤ 3*k - r := by omega
      nlinarith [Nat.mul_le_mul_left ((3*k).choose r) m]
    change (s + 1 + 1) * (3*k).choose r ≤ _
    exact le_trans (by nlinarith [Nat.mul_le_mul_left (s+1) d]) (ih (by omega))

theorem layers_proved : Layers := by
  intro h hh
  refine ⟨h,hh,?_⟩
  intro I fi div big
  obtain ⟨k,hk⟩ := div
  have sk : h ≤ k := by omega
  let X := (univ : Finset I).powersetCard k
  have cx : Fintype.card ↥X = (3*k).choose k := by simp [X, hk]
  refine ⟨↥X, inferInstance, Subtype.val, Fintype.card_pos_iff.mp
    (by rw [cx]; exact Nat.choose_pos (by omega)), ?_, ?_⟩
  · intro x
    rw [(mem_powersetCard.mp x.property).2, hk]
  intro f hf
  let F := (univ : Finset ↥X).filter f
  let a : ↥F → Finset I := fun x => x.val.val
  have sz (x : ↥F) : (a x).card = k := (mem_powersetCard.mp x.val.property).2
  have meet (x y : ↥F) : k ≤ (a x ∩ a y).card + (k-h) := by
    by_cases e : x.val = y.val
    · have eq : a x = a y := congrArg Subtype.val e
      rw [eq, inter_self, sz]
      omega
    have hn : h ≤ (a x ∩ a y).card := le_of_not_gt (fun b =>
      hf x.val y.val (mem_filter.mp x.property).2 (mem_filter.mp y.property).2 ⟨e,b⟩)
    omega
  have b := intersection_bound sz (fun x y e => Subtype.ext (Subtype.ext e)) (by omega) meet
  rw [hk, Fintype.card_coe] at b
  rw [one_mul, cx]
  exact (Nat.mul_le_mul (Nat.le_succ h) b).trans (ratio k h sk)
end Oct
