import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Sauer and Shelah for the traces of a family on a set. -/

namespace UCL
open Finset Real

variable {α : Type*} [DecidableEq α]

/-- number of traces on `S`, counted by the subsets of `S` of size at most the VC dimension -/
lemma traces_le (F : Finset (Finset α)) (S : Finset α) :
    (F.image (fun A => A ∩ S)).card ≤ ∑ k ∈ range (F.vcDim + 1), S.card.choose k := by
  refine le_trans (card_le_card_shatterer _) ?_
  have h : (F.image (fun A => A ∩ S)).shatterer ⊆
      (range (F.vcDim + 1)).biUnion (fun k => S.powersetCard k) := by
    intro T hT
    have hT := mem_shatterer.1 hT
    have hTS : T ⊆ S := by
      obtain ⟨u, hu, h⟩ := hT (Subset.refl T)
      obtain ⟨A, _, rfl⟩ := mem_image.1 hu
      intro x hx
      have := inter_eq_left.1 h hx
      exact (mem_inter.1 this).2
    have hF : F.Shatters T := by
      intro t ht
      obtain ⟨u, hu, h⟩ := hT ht
      obtain ⟨A, hA, rfl⟩ := mem_image.1 hu
      refine ⟨A, hA, ?_⟩
      rw [← h]; ext x; simp only [mem_inter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, hTS h1⟩
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
    refine mem_biUnion.2 ⟨T.card, mem_range.2 (Nat.lt_succ_of_le hF.card_le_vcDim), ?_⟩
    exact mem_powersetCard.2 ⟨hTS, rfl⟩
  refine le_trans (card_le_card h) (le_trans card_biUnion_le ?_)
  simp

lemma sum_choose_le_pow (m : ℕ) : ∀ q, ∑ k ∈ range (q + 1), m.choose k ≤ (m + 1) ^ q := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, pow_succ]
    have h1 : m.choose (q + 1) ≤ m ^ (q + 1) := Nat.choose_le_pow _ _
    have h2 : m ^ (q + 1) ≤ (m + 1) ^ q * m := by
      rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) q)
    calc _ ≤ (m + 1) ^ q + (m + 1) ^ q * m := add_le_add ih (h1.trans h2)
      _ = _ := by ring

theorem traces_le_pow (F : Finset (Finset α)) (S : Finset α) {q : ℕ} (hq : F.vcDim ≤ q) :
    (F.image (fun A => A ∩ S)).card ≤ (S.card + 1) ^ q :=
  (traces_le F S).trans ((sum_choose_le_pow _ _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hq))

end UCL
