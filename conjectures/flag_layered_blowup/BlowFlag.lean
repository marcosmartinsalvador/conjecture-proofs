import Mathlib
import conjectures.flag_layered_blowup.Statement
import conjectures.flag_layered_blowup.BlowDefs

namespace FlagBlow

open Finset

/-- A copy `(v, a)` lies in `M(E, i)` exactly when `v ∈ E` and `a = i v`. -/
lemma flag_inl_mem_M_iff {n s : ℕ} {E : Finset (Fin n)} {i : Fin n → Fin s} {v : Fin n}
    {a : Fin s} : (Sum.inl (v, a) : W n s) ∈ M E i ↔ v ∈ E ∧ i v = a := by
  constructor
  · intro h
    rw [M, mem_insert] at h
    rcases h with h | h
    · exact absurd h (by simp)
    · rw [mem_map] at h
      obtain ⟨b, hb, hb'⟩ := h
      change Sum.inl (b, i b) = Sum.inl (v, a) at hb'
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨hb, rfl⟩
  · rintro ⟨hv, rfl⟩
    exact mem_insert_of_mem (mem_map_of_mem (copyEmb i) hv)

/-- The label `x_{E'}` lies in `M(E, i)` exactly when `E' = E`. -/
lemma flag_inr_mem_M_iff {n s : ℕ} {E E' : Finset (Fin n)} {i : Fin n → Fin s} :
    (Sum.inr E' : W n s) ∈ M E i ↔ E' = E := by
  simp [M, copyEmb]

/-! Theorem 1 of `PROOF.md`, "Flag". The label `x_E` lies only in members `M(E, i')`, so a
vertex adjacent to it is a copy `(v, j)` with `v ∈ E`; two copies of one base vertex are
never adjacent. So a `w ∉ M(E, i)` adjacent to all of `M(E, i)` would be `(v, j)` with
`j ≠ i v`, and could not be adjacent to `(v, i v)`. This holds for any number `T` of
layers (fewer layers only remove adjacencies). -/

theorem blow_flag {n t s : ℕ} (L : Fin t → Set (Finset (Fin n))) (T : ℕ) :
    IsFlag (fun ℓ : Fin T => BlowLayer s L ℓ) := by
  rintro ℓ F ⟨τ, E, hE, i, rfl, -⟩ ⟨w, hw, hadj⟩
  obtain ⟨-, ℓ', F', ⟨τ', E', hE', i', rfl, -⟩, h1, h2⟩ :=
    hadj (Sum.inr E) (flag_inr_mem_M_iff.2 rfl)
  rw [flag_inr_mem_M_iff] at h1
  subst h1
  rcases w with ⟨v, a⟩ | E''
  · rw [flag_inl_mem_M_iff] at h2 hw
    obtain ⟨hv, rfl⟩ := h2
    have hne : i v ≠ i' v := fun h => hw ⟨hv, h⟩
    obtain ⟨-, ℓ'', F'', ⟨τ'', E'', hE'', i'', rfl, -⟩, h3, h4⟩ :=
      hadj (Sum.inl (v, i v)) (flag_inl_mem_M_iff.2 ⟨hv, rfl⟩)
    rw [flag_inl_mem_M_iff] at h3 h4
    exact hne (h3.2.symm.trans h4.2)
  · rw [flag_inr_mem_M_iff] at h2 hw
    exact hw h2

end FlagBlow
