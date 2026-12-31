import conjectures.product_dimension.Statement
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! Realizers from monotone maps, restriction, and the product lemma. -/

namespace ProductDimension

/-- Monotone maps into a linear order that reverse every non-relation give a realizer. -/
theorem realizes_of_maps {P : Type} [PartialOrder P] {ι : Type} [Fintype ι]
    {β : Type} [LinearOrder β] (f : ι → P → β) (mono : ∀ i, Monotone (f i))
    (rev : ∀ x y : P, ¬ x ≤ y → ∃ i, f i y < f i x) : Realizes (Fintype.card ι) P := by
  classical
  let e := Fintype.equivFin ι
  let g : ι → P → β ×ₗ LinearExtension P := fun i x => toLex (f i x, toLinearExtension x)
  have hg : ∀ i, Function.Injective (g i) := by
    intro i x y h
    have h2 := congrArg (fun z => (ofLex z).2) h
    exact h2
  refine ⟨fun i => LinearOrder.lift' (g (e.symm i)) (hg _), ?_⟩
  intro x y
  constructor
  · intro h i
    change g (e.symm i) x ≤ g (e.symm i) y
    rw [Prod.Lex.toLex_le_toLex]
    rcases (mono (e.symm i) h).lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, toLinearExtension.monotone h⟩
  · intro h
    by_contra hxy
    obtain ⟨i, hi⟩ := rev x y hxy
    have h1 : g (e.symm (e i)) x ≤ g (e.symm (e i)) y := h (e i)
    rw [Equiv.symm_apply_apply, Prod.Lex.toLex_le_toLex] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (not_lt.2 hi.le)
    · exact absurd h1.1 (ne_of_gt hi)

/-- A realizer restricts along an order embedding. -/
theorem Realizes.comap {P R : Type} [PartialOrder P] [PartialOrder R] {d : ℕ}
    (h : Realizes d R) (f : P ↪o R) : Realizes d P := by
  obtain ⟨L, hL⟩ := h
  refine ⟨fun i => @LinearOrder.lift' P R (L i) f f.injective, ?_⟩
  intro x y
  rw [← f.le_iff_le, hL]
  exact Iff.rfl

theorem dimension_le {P : Type} [PartialOrder P] {d : ℕ} (h0 : 0 < d) (h : Realizes d P) :
    dimension P ≤ d := Nat.sInf_le ⟨h0, h⟩

/-- If some realizer exists, the dimension is the size of one. -/
theorem realizes_dimension {P : Type} [PartialOrder P] {d : ℕ} (h0 : 0 < d) (h : Realizes d P) :
    0 < dimension P ∧ Realizes (dimension P) P :=
  Nat.sInf_mem (s := {d | 0 < d ∧ Realizes d P}) ⟨d, h0, h⟩

/-- **Product lemma.** `Q` sits inside the subsets of `ι`; if `i` ranges over the coordinates
outside `φ q' \ φ q`, the maps `h i` still reverse every non-relation of `P`. -/
theorem realizes_prod {P Q : Type} [PartialOrder P] [PartialOrder Q] {ι : Type} [Fintype ι]
    [DecidableEq ι] {β : Type} [LinearOrder β] (φ : Q → Finset ι)
    (hφ : ∀ q q', q ≤ q' ↔ φ q ⊆ φ q') (h : ι → P → β) (mono : ∀ i, Monotone (h i))
    (rev : ∀ q q', q ≤ q' → ∀ p p' : P, ¬ p ≤ p' → ∃ i, i ∉ φ q' \ φ q ∧ h i p' < h i p) :
    Realizes (Fintype.card ι) (P × Q) := by
  refine realizes_of_maps (β := Bool ×ₗ β)
    (fun i x => toLex (decide (i ∈ φ x.2), h i x.1)) ?_ ?_
  · rintro i ⟨p, q⟩ ⟨p', q'⟩ ⟨hp, hq⟩
    have hq1 := (hφ q q').1 hq
    rw [Prod.Lex.toLex_le_toLex]
    by_cases h1 : i ∈ φ q
    · exact Or.inr ⟨by simp [h1, hq1 h1], mono i hp⟩
    · by_cases h2 : i ∈ φ q'
      · left; simp [h1, h2]
      · exact Or.inr ⟨by simp [h1, h2], mono i hp⟩
  · rintro ⟨p, q⟩ ⟨p', q'⟩ hn
    by_cases hq : q ≤ q'
    · have hp : ¬ p ≤ p' := fun hp => hn ⟨hp, hq⟩
      obtain ⟨i, hi, hlt⟩ := rev q q' hq p p' hp
      refine ⟨i, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      right
      refine ⟨?_, hlt⟩
      have hq1 := (hφ q q').1 hq
      by_cases h1 : i ∈ φ q
      · simp [h1, hq1 h1]
      · have h2 : i ∉ φ q' := fun h2 => hi (Finset.mem_sdiff.2 ⟨h2, h1⟩)
        simp [h1, h2]
    · rw [hφ, Finset.not_subset] at hq
      obtain ⟨i, h1, h2⟩ := hq
      refine ⟨i, ?_⟩
      rw [Prod.Lex.toLex_lt_toLex]
      left
      simp [h1, h2]

/-- Both factors embed in the product. -/
theorem Realizes.fst {P Q : Type} [PartialOrder P] [PartialOrder Q] [Nonempty Q] {d : ℕ}
    (h : Realizes d (P × Q)) : Realizes d P := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  exact h.comap (OrderEmbedding.ofMapLEIff (fun p => (p, q)) (by simp [Prod.mk_le_mk]))

theorem Realizes.snd {P Q : Type} [PartialOrder P] [PartialOrder Q] [Nonempty P] {d : ℕ}
    (h : Realizes d (P × Q)) : Realizes d Q := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact h.comap (OrderEmbedding.ofMapLEIff (fun q => (p, q)) (by simp [Prod.mk_le_mk]))

end ProductDimension
