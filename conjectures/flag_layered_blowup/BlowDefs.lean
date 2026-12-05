import Mathlib
import conjectures.flag_layered_blowup.Statement

namespace FlagBlow

open Finset

/-! The construction of Theorem 1 of `PROOF.md` (the blow-up), on a big vertex type.

The vertices are the copies `(v, i)` (`Sum.inl`) and one label per subset `E` of the base
ground set (`Sum.inr E`; only the labels of members are used). For a member `E` and
`i : Fin n → Fin s` (only its values on `E` matter) the new member is
`M E i = {x_E} ∪ {(v, i v) : v ∈ E}` and it lies in layer `s * λ(E) + ∑_{v ∈ E} i v`. -/

/-- The big vertex type of the blow-up. -/
abbrev W (n s : ℕ) : Type := (Fin n × Fin s) ⊕ Finset (Fin n)

/-- The copy map `v ↦ (v, i v)`, an embedding. -/
def copyEmb {n s : ℕ} (i : Fin n → Fin s) : Fin n ↪ W n s :=
  ⟨fun v => Sum.inl (v, i v), fun a b h => by
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.1⟩

/-- The member `M(E, i)`. -/
def M {n s : ℕ} (E : Finset (Fin n)) (i : Fin n → Fin s) : Finset (W n s) :=
  insert (Sum.inr E) (E.map (copyEmb i))

/-- Layer `ℓ` of the blow-up (indexed by all natural numbers; it is empty for
`ℓ > s * (t - 1) + q * (s - 1)`). -/
def BlowLayer {n t : ℕ} (s : ℕ) (L : Fin t → Set (Finset (Fin n))) (ℓ : ℕ) :
    Set (Finset (W n s)) :=
  {F | ∃ τ : Fin t, ∃ E ∈ L τ, ∃ i : Fin n → Fin s,
    F = M E i ∧ s * (τ : ℕ) + ∑ v ∈ E, (i v : ℕ) = ℓ}

/-- The blow-up with its `s * (t - 1) + q * (s - 1) + 1` layers. -/
def Blow {n t : ℕ} (q s : ℕ) (L : Fin t → Set (Finset (Fin n))) :
    Fin (s * (t - 1) + q * (s - 1) + 1) → Set (Finset (W n s)) :=
  fun ℓ => BlowLayer s L ℓ

end FlagBlow
