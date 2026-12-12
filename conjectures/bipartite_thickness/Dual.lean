import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! A counting certificate for the lower bound. Orient each edge arbitrarily.
The difference of face values across each edge is a circulation. The dual
is connected, so a nonconstant assignment gives a nonzero circulation.
Both properties persist when deleting or contracting edges. -/
namespace BT
open Finset

abbrev Pixel := ℕ × ℕ

def Dual {α : Type} (E : Finset α) (s t : α → Pixel) (v : ℕ) :=
  ∃ (F : Finset Pixel) (l r : α → Pixel),
    E.card + 2 ≤ v + F.card ∧
    (∀ f g : Pixel → ℤ, ∑ e ∈ E, (f (l e) - f (r e)) * (g (s e) - g (t e)) = 0) ∧
    ∀ f : Pixel → ℤ, (∀ e ∈ E, f (l e) = f (r e)) →
      ∀ a ∈ F, ∀ b ∈ F, f a = f b

def fuse (a b x : Pixel) := if x = a then b else x

theorem fuse_card (F : Finset Pixel) (a b : Pixel) :
    F.card ≤ (F.image (fuse a b)).card + 1 := by
  apply le_trans _ (card_insert_le a _)
  apply card_le_card
  intro x hx
  by_cases h : x = a
  · simp [h]
  · exact mem_insert_of_mem (mem_image.mpr ⟨x,hx,ite_eq_right h⟩)

variable {α : Type} [DecidableEq α] {E D : Finset α} {s t : α → Pixel} {v : ℕ}

theorem Dual.delete (d : Dual E s t v) {a : α} (ha : a ∈ E) :
    Dual (E.erase a) s t v := by
  obtain ⟨F,l,r,c,h,k⟩ := d
  let p := fuse (l a) (r a)
  have eq : p (l a) = p (r a) := by simp [p,fuse]
  refine ⟨F.image p,p ∘ l,p ∘ r,?_,?_,?_⟩
  · have := fuse_card F (l a) (r a)
    rw [card_erase_of_mem ha]
    have := card_pos.mpr (show E.Nonempty from ⟨a,ha⟩)
    unfold p
    omega
  · intro f g
    specialize h (f ∘ p) g
    rw [← sum_erase_add _ _ ha] at h
    simpa [Function.comp_def,eq] using h
  · intro f hf x hx y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    refine k (f ∘ p) (fun e he => ?_) i hi j hj
    by_cases h' : e = a
    · simp [h',eq]
    · exact hf e (mem_erase.mpr ⟨h',he⟩)

theorem Dual.restrict (d : Dual E s t v) (sub : D ⊆ E) : Dual D s t v := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : E ⊆ D
    · rwa [Subset.antisymm sub h]
    obtain ⟨a,ha,hn⟩ := Set.not_subset.mp h
    exact ih (E.erase a) (erase_ssubset ha) (d.delete ha)
      (fun x hx => mem_erase.mpr ⟨fun eq => hn (eq ▸ hx),sub hx⟩)

theorem Dual.contract (d : Dual E s t v) {a : α} (ha : a ∈ E) (ne : s a ≠ t a)
    (p : Pixel → Pixel) (eq : p (s a) = p (t a)) {w : ℕ} (hw : v ≤ w+1) :
    Dual (E.erase a) (p ∘ s) (p ∘ t) w := by
  obtain ⟨F,l,r,c,h,k⟩ := d
  refine ⟨F,l,r,?_,?_,?_⟩
  · rw [card_erase_of_mem ha]
    have := card_pos.mpr (show E.Nonempty from ⟨a,ha⟩)
    omega
  · intro f g
    specialize h f (g ∘ p)
    rw [← sum_erase_add _ _ ha] at h
    simpa [Function.comp_def,eq] using h
  · intro f hf
    apply k
    intro e he
    by_cases he' : e = a
    · subst e
      specialize h f (fun x => if x = s a then 1 else 0)
      rw [sum_eq_single_of_mem a ha (fun b hb hn => by
        rw [hf b (mem_erase.mpr ⟨hn,hb⟩), sub_self, zero_mul])] at h
      simpa [Ne.symm ne,sub_eq_zero] using h
    · exact hf e (mem_erase.mpr ⟨he',he⟩)

end BT
