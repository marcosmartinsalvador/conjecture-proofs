import conjectures.union_closed_loglog.Defs
import conjectures.union_closed_loglog.Traces

/-! Hit patterns: elements of `S` carry labels; a member hits the labels of its elements. Without a matching of size `q + 1` there
are at most `(B + 1) ^ q` patterns on `B` labels. -/

namespace UCL
open Finset

variable {ι β : Type} [DecidableEq ι] [DecidableEq β]

/-- the labels hit by `x` -/
def pat (X : ι → ℕ → Bool) (S : Finset ℕ) (L : ℕ → β) (x : ι) : Finset β :=
  (S.filter fun i => X x i = true).image L

omit [DecidableEq ι] in
lemma mem_pat {X : ι → ℕ → Bool} {S : Finset ℕ} {L : ℕ → β} {x : ι} {c : β} :
    c ∈ pat X S L x ↔ ∃ i ∈ S, X x i = true ∧ L i = c := by
  simp only [pat, mem_image, mem_filter]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, h3⟩; exact ⟨i, h1, h2, h3⟩
  · rintro ⟨i, h1, h2, h3⟩; exact ⟨i, ⟨h1, h2⟩, h3⟩

omit [DecidableEq ι] in
theorem card_pat_le {A : Finset ι} {X : ι → ℕ → Bool} {n q : ℕ}
    (hM : ∀ (s : Fin (q + 1) → ℕ) (y : Fin (q + 1) → ι), (∀ j, s j < n) → (∀ j, y j ∈ A) →
      ¬ ∀ j k, (X (y j) (s k) = true ↔ j = k))
    (S : Finset ℕ) (hS : ∀ i ∈ S, i < n) (L : ℕ → β) :
    (A.image (pat X S L)).card ≤ ((S.image L).card + 1) ^ q := by
  have hv : (A.image (pat X S L)).vcDim ≤ q := by
    unfold vcDim
    refine Finset.sup_le fun T hT => ?_
    rw [mem_shatterer] at hT
    by_contra hcon
    have hc : q + 1 ≤ T.card := by omega
    let e : Fin (q + 1) ↪ T := (Fin.castLEEmb hc).trans T.equivFin.symm.toEmbedding
    have h1 : ∀ j, ∃ y ∈ A, T ∩ pat X S L y = {(e j : β)} := fun j => by
      obtain ⟨u, hu, hu2⟩ := hT (show {(e j : β)} ⊆ T by simp)
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hu
      exact ⟨y, hy, hu2⟩
    choose y hy h2 using h1
    have h3 : ∀ j, ∃ i ∈ S, X (y j) i = true ∧ L i = e j := fun j => by
      have : (e j : β) ∈ T ∩ pat X S L (y j) := by rw [h2]; simp
      exact mem_pat.1 (mem_inter.1 this).2
    choose s hs h4 h5 using h3
    refine hM s y (fun j => hS _ (hs j)) hy fun j k => ⟨fun h => ?_, ?_⟩
    · have : (e k : β) ∈ T ∩ pat X S L (y j) :=
        mem_inter.2 ⟨(e k).2, mem_pat.2 ⟨s k, hs k, h, h5 k⟩⟩
      rw [h2, mem_singleton] at this
      exact (e.injective (Subtype.ext this)).symm
    · rintro rfl; exact h4 j
  have := traces_le_pow (A.image (pat X S L)) (S.image L) hv
  refine le_trans (le_of_eq ?_) this
  congr 1
  rw [image_image]
  refine image_congr fun x _ => ?_
  simp only [Function.comp]
  rw [inter_eq_left.2]
  exact image_subset_image (filter_subset _ _)

end UCL
