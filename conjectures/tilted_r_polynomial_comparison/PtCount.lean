import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement
import conjectures.tilted_r_polynomial_comparison.PtDefs

/-!
# The point count: the counting lemma

Pure counting; no linear algebra. Plan and proof sketch: `lean_dev/points/PLAN.md`, section
"PtCount".
-/

namespace TiltedCore

/-- The chosen representative in `X1` of the class of `x`. -/
noncomputable def pickRep {α : Type} (r : α → α → Prop) (F X1 : Set α) (x : α) : α :=
  by classical exact if h : ∃ y, y ∈ F ∧ r x y ∧ y ∈ X1 then h.choose else x

lemma pickRep_spec {α : Type} (r : α → α → Prop) (F X1 X2 : Set α)
    (hXu : ∀ x ∈ X1 ∪ X2, ∃! y : α, y ∈ F ∧ r x y ∧ y ∈ X1) {x : α} (hx : x ∈ X1 ∪ X2) :
    pickRep r F X1 x ∈ F ∧ r x (pickRep r F X1 x) ∧ pickRep r F X1 x ∈ X1 := by
  classical
  have h : ∃ y, y ∈ F ∧ r x y ∧ y ∈ X1 := (hXu x hx).exists
  unfold pickRep
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

lemma pickRep_eq {α : Type} (r : α → α → Prop) (F X1 X2 : Set α)
    (hXu : ∀ x ∈ X1 ∪ X2, ∃! y : α, y ∈ F ∧ r x y ∧ y ∈ X1) {x y : α} (hx : x ∈ X1 ∪ X2)
    (hy : y ∈ F ∧ r x y ∧ y ∈ X1) : pickRep r F X1 x = y :=
  (hXu x hx).unique (pickRep_spec r F X1 X2 hXu hx) hy

lemma count_inj {α : Type} [Finite α] (r : α → α → Prop) (hr : Equivalence r) (F : Set α)
    (X1 X2 O1 O2 : Set α) (hOF : O1 ∪ O2 ⊆ F) (hX : Disjoint X1 X2)
    (hXu : ∀ x ∈ X1 ∪ X2, ∃! y : α, y ∈ F ∧ r x y ∧ y ∈ X1)
    (hOcl : ∀ x ∈ O1 ∪ O2, ∀ y ∈ F, r x y → y ∈ O1 ∪ O2)
    (hOu : ∀ x ∈ O1 ∪ O2, ∃! y : α, y ∈ F ∧ r x y ∧ y ∈ O1) :
    (X2 ∩ O1).ncard ≤ (X1 ∩ O2).ncard := by
  apply Set.ncard_le_ncard_of_injOn (pickRep r F X1)
  · intro x hx
    have hxX : x ∈ X1 ∪ X2 := Or.inr hx.1
    have hxO : x ∈ O1 ∪ O2 := Or.inl hx.2
    obtain ⟨h1, h2, h3⟩ := pickRep_spec r F X1 X2 hXu hxX
    refine ⟨h3, ?_⟩
    rcases hOcl x hxO _ h1 h2 with h | h
    · exfalso
      have hxF : x ∈ F := hOF hxO
      have e1 := (hOu x hxO).unique ⟨h1, h2, h⟩ ⟨hxF, hr.refl x, hx.2⟩
      rw [e1] at h3
      exact Set.disjoint_left.mp hX h3 hx.1
    · exact h
  · intro x hx x' hx' he
    have hxX : x ∈ X1 ∪ X2 := Or.inr hx.1
    have hxX' : x' ∈ X1 ∪ X2 := Or.inr hx'.1
    have hxO : x ∈ O1 ∪ O2 := Or.inl hx.2
    obtain ⟨-, h2, -⟩ := pickRep_spec r F X1 X2 hXu hxX
    obtain ⟨-, h2', -⟩ := pickRep_spec r F X1 X2 hXu hxX'
    rw [he] at h2
    have hxx' : r x x' := hr.trans h2 (hr.symm h2')
    exact (hOu x hxO).unique ⟨hOF hxO, hr.refl x, hx.2⟩ ⟨hOF (Or.inl hx'.2), hxx', hx'.2⟩

lemma count_fib {α : Type} [Finite α] (r : α → α → Prop) (hr : Equivalence r) (F : Set α)
    (q : ℕ) (X1 X2 O : Set α)
    (hcard : ∀ x ∈ (X1 ∪ X2) ∩ O, Nat.card {y : α // y ∈ F ∧ r x y} = q + 1)
    (hXF : X1 ∪ X2 ⊆ F)
    (hXcl : ∀ x ∈ X1 ∪ X2, ∀ y ∈ F, r x y → y ∈ X1 ∪ X2)
    (hXu : ∀ x ∈ X1 ∪ X2, ∃! y : α, y ∈ F ∧ r x y ∧ y ∈ X1)
    (hOcl : ∀ x ∈ O, ∀ y ∈ F, r x y → y ∈ O) :
    ((X1 ∪ X2) ∩ O).ncard = (q + 1) * (X1 ∩ ((X1 ∪ X2) ∩ O)).ncard := by
  classical
  have : Fintype α := Fintype.ofFinite α
  set U := (X1 ∪ X2) ∩ O with hU
  rw [Set.ncard_eq_toFinset_card' U, Set.ncard_eq_toFinset_card' (X1 ∩ U)]
  have hmaps : ((U.toFinset : Finset α) : Set α).MapsTo (pickRep r F X1) ((X1 ∩ U).toFinset) := by
    intro x hx
    simp only [Set.coe_toFinset] at hx
    obtain ⟨h1, h2, h3⟩ := pickRep_spec r F X1 X2 hXu hx.1
    simp only [Set.coe_toFinset]
    exact ⟨h3, Or.inl h3, hOcl x hx.2 _ h1 h2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ y ∈ (X1 ∩ U).toFinset, ({a ∈ U.toFinset | pickRep r F X1 a = y} : Finset α).card = q + 1 := by
    intro y hy
    rw [Set.mem_toFinset] at hy
    have hyX : y ∈ X1 ∪ X2 := Or.inl hy.1
    rw [← hcard y hy.2, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter, Set.mem_toFinset, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxU, hxe⟩
      obtain ⟨h1, h2, -⟩ := pickRep_spec r F X1 X2 hXu hxU.1
      rw [hxe] at h2
      exact ⟨hXF hxU.1, hr.symm h2⟩
    · rintro ⟨hxF, hyx⟩
      have hxX : x ∈ X1 ∪ X2 := hXcl y hyX x hxF hyx
      refine ⟨⟨hxX, hOcl y hy.2.2 x hxF hyx⟩, ?_⟩
      exact pickRep_eq r F X1 X2 hXu hxX ⟨hXF hyX, hr.symm hyx, hy.1⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

theorem count_lemma {α : Type} [Finite α] (r : α → α → Prop) (hr : Equivalence r) (F : Set α)
    (q : ℕ) (X1 X2 O1 O2 : Set α)
    (hcard : ∀ x ∈ (X1 ∪ X2) ∩ (O1 ∪ O2), Nat.card {y : α // y ∈ F ∧ r x y} = q + 1)
    (hXF : X1 ∪ X2 ⊆ F) (hOF : O1 ∪ O2 ⊆ F)
    (hX : Disjoint X1 X2) (hO : Disjoint O1 O2)
    (hXcl : ∀ x ∈ X1 ∪ X2, ∀ y ∈ F, r x y → y ∈ X1 ∪ X2)
    (hXu : ∀ x ∈ X1 ∪ X2, ∃! y : α, y ∈ F ∧ r x y ∧ y ∈ X1)
    (hOcl : ∀ x ∈ O1 ∪ O2, ∀ y ∈ F, r x y → y ∈ O1 ∪ O2)
    (hOu : ∀ x ∈ O1 ∪ O2, ∃! y : α, y ∈ F ∧ r x y ∧ y ∈ O1) :
    Nat.card ↥(X2 ∩ O1) = Nat.card ↥(X1 ∩ O2) ∧
    Nat.card ↥(X2 ∩ O2) + Nat.card ↥(X1 ∩ O2)
      = q * (Nat.card ↥(X1 ∩ O1) + Nat.card ↥(X1 ∩ O2)) := by
  simp only [Nat.card_coe_set_eq]
  have i1 := count_inj r hr F X1 X2 O1 O2 hOF hX hXu hOcl hOu
  have i2 := count_inj r hr F O1 O2 X1 X2 hXF hO hOu hXcl hXu
  rw [Set.inter_comm O2 X1, Set.inter_comm O1 X2] at i2
  have f1 := count_fib r hr F q X1 X2 (O1 ∪ O2) hcard hXF hXcl hXu hOcl
  have f2 := count_fib r hr F q O1 O2 (X1 ∪ X2)
    (by rw [Set.inter_comm]; exact hcard) hOF hOcl hOu hXcl
  rw [Set.inter_comm (O1 ∪ O2)] at f2
  -- decompositions
  have hXU : X1 ∩ ((X1 ∪ X2) ∩ (O1 ∪ O2)) = (X1 ∩ O1) ∪ (X1 ∩ O2) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  have hOU : O1 ∩ ((X1 ∪ X2) ∩ (O1 ∪ O2)) = (X1 ∩ O1) ∪ (X2 ∩ O1) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  have hUU : (X1 ∪ X2) ∩ (O1 ∪ O2) = ((X1 ∩ O1) ∪ (X1 ∩ O2)) ∪ ((X2 ∩ O1) ∪ (X2 ∩ O2)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  have dO : ∀ A : Set α, Disjoint (A ∩ O1) (A ∩ O2) := fun A =>
    Set.disjoint_left.mpr fun x h1 h2 => Set.disjoint_left.mp hO h1.2 h2.2
  have dX : ∀ B : Set α, Disjoint (X1 ∩ B) (X2 ∩ B) := fun B =>
    Set.disjoint_left.mpr fun x h1 h2 => Set.disjoint_left.mp hX h1.1 h2.1
  have dXX : Disjoint ((X1 ∩ O1) ∪ (X1 ∩ O2)) ((X2 ∩ O1) ∪ (X2 ∩ O2)) :=
    Set.disjoint_left.mpr fun x h1 h2 => Set.disjoint_left.mp hX
      (by rcases h1 with h | h <;> exact h.1) (by rcases h2 with h | h <;> exact h.1)
  rw [hXU, Set.ncard_union_eq (dO X1)] at f1
  rw [hOU, Set.ncard_union_eq (dX O1)] at f2
  rw [hUU, Set.ncard_union_eq dXX, Set.ncard_union_eq (dO X1), Set.ncard_union_eq (dO X2)]
    at f1 f2
  have e : (X2 ∩ O1).ncard = (X1 ∩ O2).ncard := le_antisymm i1 i2
  refine ⟨e, ?_⟩
  rw [e] at f2
  nlinarith [f1, f2, e]

end TiltedCore
