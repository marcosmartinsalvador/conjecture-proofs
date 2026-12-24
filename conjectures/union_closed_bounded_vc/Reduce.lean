import conjectures.union_closed_bounded_vc.Statement
import conjectures.union_closed_bounded_vc.End

/-! The claim from the bound on the loss: numbering the elements, and the VC dimension. -/

namespace UCL
open Finset Real

variable {α : Type} [DecidableEq α]

/-- a numbering of the elements -/
lemma exists_enum (F : Finset (Finset α)) (x0 : α) :
    ∃ (l : ℕ → α) (n : ℕ), (∀ A ∈ F, A ⊆ pre l n) ∧ Set.InjOn l (range n) := by
  classical
  set S := F.sup id with hS
  refine ⟨fun i => if hi : i < S.card then (S.equivFin.symm ⟨i, hi⟩ : α) else x0, S.card, ?_, ?_⟩
  · intro A hA x hx
    have hxS : x ∈ S := (le_sup (f := id) hA : A ≤ S) hx
    refine mem_image.2 ⟨(S.equivFin ⟨x, hxS⟩ : ℕ), mem_range.2 (S.equivFin ⟨x, hxS⟩).2, ?_⟩
    simp
  · intro i hi j hj hij
    have hi : i < S.card := by simpa using hi
    have hj : j < S.card := by simpa using hj
    simp only [hi, hj, dif_pos] at hij
    have := S.equivFin.symm.injective (Subtype.ext hij)
    simpa using this

/-- a set of `d + 1` questions misses a pattern -/
lemma missing_pattern {F A : Finset (Finset α)} {l : ℕ → α} {n d : ℕ} (hAF : A ⊆ F)
    (hinj : Set.InjOn l (range n)) (hd : F.vcDim ≤ d) (S : Finset ℕ) (hS : S ⊆ range n)
    (hSc : S.card = d + 1) :
    ∃ T ⊆ S, ∀ x ∈ A, ∃ i ∈ S, ¬(X l x i = true ↔ i ∈ T) := by
  have hc : (S.image l).card = d + 1 := by
    rw [card_image_of_injOn (hinj.mono (by exact_mod_cast hS)), hSc]
  have hns : ¬ F.Shatters (S.image l) := fun h => by
    have := h.card_le_vcDim; omega
  unfold Shatters at hns
  push Not at hns
  obtain ⟨t, htS, ht⟩ := hns
  refine ⟨S.filter (fun i => l i ∈ t), filter_subset _ _, fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  refine ht x (hAF hx) ?_
  ext y
  rw [mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
    have := (hcon i hi).1 (by simp [X, h2])
    exact (mem_filter.1 this).2
  · intro h1
    have h2 := htS h1
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h2
    have := (hcon i hi).2 (mem_filter.2 ⟨hi, h1⟩)
    exact ⟨h2, by simpa [X] using this⟩

theorem claim_of_loss
    (hloss : ∀ d : ℕ, ∃ K : ℝ, ∀ (ι : Type) [DecidableEq ι] (A : Finset ι) (X : ι → ℕ → Bool)
      (n : ℕ), A.Nonempty →
      (∀ S ⊆ range n, S.card = d + 1 → ∃ T ⊆ S, ∀ x ∈ A, ∃ i ∈ S, ¬(X x i = true ↔ i ∈ T)) →
      ∑ i ∈ range n, (c A X i) ^ 2 ≤ K) : Claim := by
  intro d
  obtain ⟨K, hK⟩ := hloss d
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (exp (thr K))
  refine ⟨max N₀ 2, fun α _ F hU hd hN => ?_⟩
  have h2 : 2 ≤ F.card := le_trans (le_max_right _ _) hN
  have h1 : (N₀ : ℝ) ≤ F.card := by exact_mod_cast le_trans (le_max_left _ _) hN
  have hF : F.Nonempty := card_pos.1 (by omega)
  obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 (show 1 < F.card by omega)
  have hx : ∃ x0 : α, True := by
    by_contra hcon
    push Not at hcon
    exact hAB (Finset.ext fun x => absurd trivial (by simpa using hcon x))
  obtain ⟨x0, _⟩ := hx
  obtain ⟨l, n, hcov, hinj⟩ := exists_enum F x0
  refine main (K := K) hU hcov hF (fun A hA hAn => hK _ A (X l) n hAn
    (fun S hS hSc => missing_pattern hA hinj hd S hS hSc)) ?_
  have h3 : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  rw [lt_log_iff_exp_lt h3]
  linarith

end UCL
