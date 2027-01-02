import Mathlib

/-!
Relations between two sets that are Boolean functions of `n` comparisons `α i x < β i y`.
The function may depend on the instance.
-/

namespace BDP

open Classical

def Cost {X Y : Type*} (n : ℕ) (R : X → Y → Prop) : Prop :=
  ∃ (Φ : (Fin n → Prop) → Prop) (α : Fin n → X → ℤ) (β : Fin n → Y → ℤ),
    ∀ x y, R x y ↔ Φ (fun i => α i x < β i y)

variable {X Y : Type*} {m n : ℕ} {R S : X → Y → Prop}

theorem Cost.congr (h : Cost n R) (e : ∀ x y, S x y ↔ R x y) : Cost n S := by
  obtain ⟨Φ, α, β, h⟩ := h
  exact ⟨Φ, α, β, fun x y => (e x y).trans (h x y)⟩

theorem Cost.lt (a : X → ℤ) (b : Y → ℤ) : Cost 1 (fun x y => a x < b y) :=
  ⟨fun p => p 0, fun _ => a, fun _ => b, fun _ _ => Iff.rfl⟩

theorem Cost.gt (a : X → ℤ) (b : Y → ℤ) : Cost 1 (fun x y => b y < a x) :=
  ⟨fun p => ¬ p 0, fun _ x => a x - 1, fun _ => b, fun _ _ => by dsimp only; omega⟩

theorem Cost.un (p : X → Prop) : Cost 1 (fun x (_ : Y) => p x) :=
  ⟨fun p => p 0, fun _ x => if p x then 0 else 1, fun _ _ => 1, fun x _ => by
    by_cases h : p x <;> simp [h]⟩

theorem Cost.key {L : Type*} [LinearOrder L] [Finite X] (f : X → L) (g : Y → L) :
    Cost 1 (fun x y => f x < g y) := by
  haveI := Fintype.ofFinite X
  refine ⟨fun p => p 0, fun _ x => ((Finset.univ.image f).filter fun z => z < f x).card,
    fun _ y => ((Finset.univ.image f).filter fun z => z < g y).card, fun x y => ?_⟩
  simp only [Nat.cast_lt]
  constructor
  · intro h
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans h⟩
    · intro q
      have : f x ∈ (Finset.univ.image f).filter fun w => w < f x := q (by simp [h])
      simp at this
  · intro h
    by_contra q
    have : ((Finset.univ.image f).filter fun w => w < g y) ⊆ ((Finset.univ.image f).filter fun w => w < f x) := by
      intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_of_lt_of_le hw.2 (not_lt.1 q)⟩
    exact absurd (Finset.card_le_card this) (by omega)

theorem Cost.keygt {L : Type*} [LinearOrder L] [Finite X] (f : X → L) (g : Y → L) :
    Cost 1 (fun x y => g y < f x) :=
  (Cost.key (fun x => OrderDual.toDual (f x)) (fun y => OrderDual.toDual (g y))).congr fun _ _ => Iff.rfl

theorem Cost.not (h : Cost n R) : Cost n (fun x y => ¬ R x y) := by
  obtain ⟨Φ, α, β, h⟩ := h
  exact ⟨fun p => ¬ Φ p, α, β, fun x y => not_congr (h x y)⟩

theorem Cost.bin (op : Prop → Prop → Prop) (h : Cost m R) (k : Cost n S) :
    Cost (m + n) (fun x y => op (R x y) (S x y)) := by
  obtain ⟨Φ, α, β, h⟩ := h
  obtain ⟨Ψ, α', β', k⟩ := k
  refine ⟨fun p => op (Φ fun i => p (Fin.castAdd n i)) (Ψ fun i => p (Fin.natAdd m i)),
    Fin.append α α', Fin.append β β', fun x y => ?_⟩
  simp only [Fin.append_left, Fin.append_right]
  rw [h x y, k x y]

theorem Cost.or (h : Cost m R) (k : Cost n S) : Cost (m + n) (fun x y => R x y ∨ S x y) := h.bin Or k

theorem Cost.and (h : Cost m R) (k : Cost n S) : Cost (m + n) (fun x y => R x y ∧ S x y) := h.bin And k

theorem Cost.comp {X' Y' : Type*} (h : Cost n R) (u : X' → X) (v : Y' → Y) :
    Cost n (fun x y => R (u x) (v y)) := by
  obtain ⟨Φ, α, β, h⟩ := h
  exact ⟨Φ, fun i x => α i (u x), fun i y => β i (v y), fun x y => h _ _⟩

theorem Cost.zero : Cost 0 (fun (_ : X) (_ : Y) => False) :=
  ⟨fun _ => False, fun _ _ => 0, fun _ _ => 0, fun _ _ => Iff.rfl⟩

theorem Cost.fin {k : ℕ} {R : Fin k → X → Y → Prop} (h : ∀ i, Cost n (R i)) :
    Cost (k * n) (fun x y => ∃ i, R i x y) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]
    exact Cost.zero.congr fun x y => by simp
  | succ k ih =>
    have h1 := (ih (fun i => h i.castSucc)).or (h (Fin.last k))
    rw [show (k + 1) * n = k * n + n by ring]
    exact h1.congr fun x y => by rw [Fin.exists_fin_succ']

end BDP
