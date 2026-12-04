import Mathlib
import conjectures.flag_layered_blowup.Statement
import conjectures.flag_layered_blowup.BlowDefs
import conjectures.flag_layered_blowup.SumSplit

namespace FlagBlow

open Finset

/-! Theorem 1 of `PROOF.md`: the layers are nonempty, the members have `q + 1` elements,
and no member lies in two layers. -/

/-! Basic facts about the members `M E i`. -/

@[simp] theorem copyEmb_apply {n s : ℕ} (i : Fin n → Fin s) (v : Fin n) :
    copyEmb i v = (Sum.inl (v, i v) : W n s) := rfl

/-- The only label in `M E i` is the label of `E`. -/
theorem inr_mem_M_iff {n s : ℕ} (E E' : Finset (Fin n)) (i : Fin n → Fin s) :
    (Sum.inr E' : W n s) ∈ M E i ↔ E' = E := by
  simp [M]

/-- The copies in `M E i` are the `(v, i v)` with `v ∈ E`. -/
theorem inl_mem_M_iff {n s : ℕ} (E : Finset (Fin n)) (i : Fin n → Fin s) (v : Fin n)
    (a : Fin s) : (Sum.inl (v, a) : W n s) ∈ M E i ↔ v ∈ E ∧ i v = a := by
  simp only [M, mem_insert, reduceCtorEq, false_or, mem_map, copyEmb_apply, Sum.inl.injEq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩
    exact ⟨hw, rfl⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨v, hv, rfl, rfl⟩

/-- `M E i` has `|E| + 1` elements. -/
theorem card_M {n s : ℕ} (E : Finset (Fin n)) (i : Fin n → Fin s) :
    (M E i).card = E.card + 1 := by
  unfold M
  rw [card_insert_of_notMem, card_map]
  simp

/-- `M E i` determines `E`. -/
theorem M_eq_left {n s : ℕ} {E E' : Finset (Fin n)} {i i' : Fin n → Fin s}
    (h : M E i = M E' i') : E = E' := by
  have hmem : (Sum.inr E : W n s) ∈ M E' i' := h ▸ (inr_mem_M_iff E E i).2 rfl
  exact (inr_mem_M_iff E' E i').1 hmem

/-- `M E i` determines `i` on `E`. -/
theorem M_eq_agree {n s : ℕ} {E : Finset (Fin n)} {i i' : Fin n → Fin s}
    (h : M E i = M E i') : ∀ v ∈ E, i v = i' v := by
  intro v hv
  have hmem : (Sum.inl (v, i v) : W n s) ∈ M E i' :=
    h ▸ (inl_mem_M_iff E i v (i v)).2 ⟨hv, rfl⟩
  exact ((inl_mem_M_iff E i' v (i v)).1 hmem).2.symm

/-- `M E i = M E' i'` iff `E = E'` and `i`, `i'` agree on `E`. -/
theorem M_eq_iff {n s : ℕ} {E E' : Finset (Fin n)} {i i' : Fin n → Fin s} :
    M E i = M E' i' ↔ E = E' ∧ ∀ v ∈ E, i v = i' v := by
  constructor
  · intro h
    have hE := M_eq_left h
    subst hE
    exact ⟨rfl, M_eq_agree h⟩
  · rintro ⟨rfl, hag⟩
    unfold M
    congr 1
    ext x
    simp only [mem_map, copyEmb_apply]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, by rw [hag v hv]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, by rw [hag v hv]⟩

/-- Every layer `0, ..., s (t - 1) + q (s - 1)` has a member. (For fixed `E` the sums take
every value `0, ..., q (s - 1)`, and consecutive blocks touch because `q (s - 1) ≥ s - 1`.) -/
theorem blow_nonempty {q n t s : ℕ} (hq : 1 ≤ q) (ht : 1 ≤ t) (hs : 1 ≤ s)
    {L : Fin t → Set (Finset (Fin n))} (hL : IsOneLayered q L)
    (ℓ : ℕ) (hℓ : ℓ ≤ s * (t - 1) + q * (s - 1)) :
    (BlowLayer s L ℓ).Nonempty := by
  classical
  have hs0 : 0 < s := hs
  have hdiv : s * (ℓ / s) ≤ ℓ := Nat.mul_div_le ℓ s
  have hmod : ℓ % s + s * (ℓ / s) = ℓ := Nat.mod_add_div ℓ s
  have hmodlt : ℓ % s < s := Nat.mod_lt ℓ hs0
  have hsq : s - 1 ≤ q * (s - 1) := Nat.le_mul_of_pos_left (s - 1) hq
  obtain ⟨τ, hτt, hτℓ, hd⟩ : ∃ τ : ℕ, τ < t ∧ s * τ ≤ ℓ ∧ ℓ - s * τ ≤ q * (s - 1) := by
    rcases le_total (ℓ / s) (t - 1) with h | h
    · exact ⟨ℓ / s, by omega, hdiv, by omega⟩
    · have hmono : s * (t - 1) ≤ s * (ℓ / s) := Nat.mul_le_mul_left s h
      exact ⟨t - 1, by omega, by omega, by omega⟩
  obtain ⟨E, hE⟩ := hL.1 ⟨τ, hτt⟩
  have hcard : E.card = q := hL.2.1 _ E hE
  obtain ⟨i, -, hi⟩ := sum_split E hs (d := ℓ - s * τ) (by rw [hcard]; exact hd)
    (fun _ => ⟨0, hs0⟩)
  refine ⟨M E i, ⟨τ, hτt⟩, E, hE, i, rfl, ?_⟩
  simp only
  rw [hi]
  omega

/-- Every member has `q + 1` elements. -/
theorem blow_card {q n t s : ℕ} {L : Fin t → Set (Finset (Fin n))} (hL : IsOneLayered q L)
    (ℓ : ℕ) : ∀ F ∈ BlowLayer s L ℓ, F.card = q + 1 := by
  rintro F ⟨τ, E, hE, i, rfl, -⟩
  rw [card_M, hL.2.1 τ E hE]

/-- No member lies in two layers (`M E i` determines `E` and `i` on `E`, and `E` lies in
one layer of the base). -/
theorem blow_disj {q n t s : ℕ} {L : Fin t → Set (Finset (Fin n))} (hL : IsOneLayered q L)
    (ℓ ℓ' : ℕ) (F : Finset (W n s)) (h : F ∈ BlowLayer s L ℓ) (h' : F ∈ BlowLayer s L ℓ') :
    ℓ = ℓ' := by
  obtain ⟨τ, E, hE, i, rfl, hℓ⟩ := h
  obtain ⟨τ', E', hE', i', hEq, hℓ'⟩ := h'
  obtain ⟨rfl, hag⟩ := M_eq_iff.1 hEq
  have hττ : τ = τ' := hL.2.2.1 τ τ' E hE hE'
  subst hττ
  rw [← hℓ, ← hℓ']
  congr 1
  exact Finset.sum_congr rfl (fun v hv => by rw [hag v hv])

end FlagBlow
