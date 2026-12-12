import conjectures.bipartite_thickness.Minor
import Mathlib.Data.Fintype.Sum

namespace BT
open Finset
variable {N m n : ℕ} {A : Finset (Fin m × Fin n)} {x y : Pixel} {P Q : Pixel → Prop}

theorem Linked.symm (h : Linked N P x y) : Linked N P y x := by
  intro U hy he
  by_contra hn
  exact h (fun a => ¬ U a) hn (fun e h₁ h₂ h₃ => not_congr (he e h₁ h₂ h₃)) hy

theorem Linked.mono (h : Linked N P x y) (sub : ∀ a, P a → Q a) : Linked N Q x y :=
  fun U hx he => h U hx (fun e h₁ h₂ h₃ => he e h₁ (sub _ h₂) (sub _ h₃))

def Component (N : ℕ) (P : Pixel → Prop) (x y : Pixel) := P y ∧ Linked N P x y

theorem Component.conn (h : Component N P x y) : Linked N (Component N P x) x y := by
  intro U hx he
  have step (e) (ha : e ∈ links N) (hs : P (start e)) (ht : P (finish e)) :
      Linked N P (start e) (finish e) := fun _ h' eq => (eq e ha hs ht).mp h'
  apply (h.2 (fun p => Linked N P x p → U p) (fun _ => hx) ?_ h.2)
  intro e ha hs ht
  have k := step e ha hs ht
  constructor
  · intro l t
    have s : Linked N P x (start e) := fun f h' g => k.symm f (t f h' g) g
    exact (he e ha ⟨hs,s⟩ ⟨ht,t⟩).mp (l s)
  · intro l s
    have t : Linked N P x (finish e) := fun f h' g => k f (s f h' g) g
    exact (he e ha ⟨hs,s⟩ ⟨ht,t⟩).mpr (l t)

def Touch (N : ℕ) (P Q : Pixel → Prop) :=
  ∃ e ∈ links N, (P (start e) ∧ Q (finish e)) ∨ (P (finish e) ∧ Q (start e))

/-- Follow one edge from its row until it meets the column region. -/
theorem first_touch {T : Pixel → Prop} (hx : P x) (off : ¬ P y)
    (path : Linked N T x y) (sub : ∀ p, T p → P p ∨ Q p) :
    Touch N (Component N P x) Q := by
  by_contra hn
  have base : Component N P x x := ⟨hx,fun _ h _ => h⟩
  apply off
  apply And.left (path (Component N P x) base ?_)
  intro e he hs ht
  constructor
  · intro a
    rcases sub _ ht with b|b
    · exact ⟨b,fun U h k => (k e he a.1 b).mp (a.2 U h k)⟩
    · exact (hn ⟨e,he,Or.inl ⟨a,b⟩⟩).elim
  · intro b
    rcases sub _ hs with a|a
    · exact ⟨a,fun U h k => (k e he a b.1).mpr (b.2 U h k)⟩
    · exact (hn ⟨e,he,Or.inr ⟨b,a⟩⟩).elim

theorem grid_bound (hs : 3 ≤ m+n) (r : Fin m → Pixel) (c : Fin n → Pixel)
    (R : Fin m → Pixel → Prop) (C : Fin n → Pixel → Prop)
    (ir : ∀ i, r i ∈ box N) (ic : ∀ j, c j ∈ box N)
    (mr : ∀ i, R i (r i)) (mc : ∀ j, C j (c j))
    (cr : ∀ i p, R i p → Linked N (R i) (r i) p)
    (cc : ∀ j p, C j p → Linked N (C j) (c j) p)
    (rr : ∀ i k p, R i p → R k p → i = k)
    (cd : ∀ j k p, C j p → C k p → j = k)
    (rc : ∀ i j p, R i p → ¬ C j p)
    (cross : ∀ a ∈ A, Touch N (R a.1) (C a.2)) :
    A.card ≤ 2*(m+n-2) := by
  let I := Fin m ⊕ Fin n
  let s : I → Pixel := Sum.elim r c
  let P : I → Pixel → Prop := Sum.elim R C
  have : Nonempty I := by
    by_cases h : 0 < m
    · exact ⟨.inl ⟨0,h⟩⟩
    · exact ⟨.inr ⟨0,by omega⟩⟩
  have dis : ∀ i j p, P i p → P j p → i = j := by
    rintro (i|i) (j|j) p h k
    · exact congrArg Sum.inl (rr i j p h k)
    · exact (rc i j p h k).elim
    · exact (rc j i p k h).elim
    · exact congrArg Sum.inr (cd i j p h k)
  obtain ⟨D,φ,sep,d,live,flat⟩ := shrink (P := P) s
    (by rintro (i|i); exact ir i; exact ic i) dis
    (by rintro (i|i); exact cr i; exact cc i)
  have ix : Function.Injective (φ ∘ s) := by
    have self : ∀ i, P i (s i) := by rintro (i|i); exact mr i; exact mc i
    exact fun i j he => sep i j _ _ (self i) (self j) he
  have ne (i j) : φ (r i) ≠ φ (c j) := by
    intro he
    cases ix (a₁ := Sum.inl i) (a₂ := Sum.inr j) he
  have pick (a : Fin m × Fin n) : ∃ e, a ∈ A →
      e ∈ D ∧ Joins (φ (start e)) (φ (finish e)) (φ (r a.1)) (φ (c a.2)) := by
    by_cases ha : a ∈ A
    · obtain ⟨e,he,h⟩ := cross a ha
      have j : Joins (φ (start e)) (φ (finish e)) (φ (r a.1)) (φ (c a.2)) := by
        rcases h with ⟨l,u⟩|⟨l,u⟩
        · exact Or.inl ⟨flat (.inl a.1) _ l,flat (.inr a.2) _ u⟩
        · exact Or.inr ⟨flat (.inr a.2) _ u,flat (.inl a.1) _ l⟩
      refine ⟨e,fun _ => ⟨live e he ?_,j⟩⟩
      have := ne a.1 a.2
      unfold Joins at j
      grind
    · exact ⟨(false,0,0),fun h => (ha h).elim⟩
  choose i hi using pick
  have sub : A.image i ⊆ D := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact (hi a ha).1
  simp only [I,Fintype.card_sum,Fintype.card_fin] at d
  exact face_bound i (φ ∘ r) (φ ∘ c) (fun _ _ h => Sum.inl.inj (ix (a₁ := .inl _)
    (a₂ := .inl _) h)) (fun _ _ h => Sum.inr.inj (ix (a₁ := .inr _) (a₂ := .inr _) h))
    ne _ _ (fun a ha => (hi a ha).2) (d.restrict sub) hs

end BT
