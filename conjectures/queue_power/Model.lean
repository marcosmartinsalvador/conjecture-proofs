import conjectures.queue_power.Statement
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.CardEmbedding

namespace QueuePower
open Finset

abbrev Old (g : ℕ) := Fin (2*g)
abbrev Sample (g a : ℕ) := Fin a → Old g
abbrev Child (g a b : ℕ) := Fin b × Sample g a
abbrev Rows (g a b : ℕ) (R : Type) := Old g ⊕ Fin b ⊕ (Child g a b × R)
abbrev Cols (g a b : ℕ) (C : Type) := Child g a b × C

variable {R C : Type} {E : R → C → Prop} {g a b U : ℕ}

/-- A branch index and an ordered sample identify a copy. -/
def extend (g a b : ℕ) (E : R → C → Prop) :
    Rows g a b R → Cols g a b C → Prop
  | .inl x, (j, _) => ∃ i, j.2 i = x
  | .inr (.inl z), (j, _) => j.1 = z
  | .inr (.inr (i, x)), (j, y) => i = j ∧ E x y

structure Ranked (E : R → C → Prop) (U : ℕ) where
  row : R → ℕ
  col : C → ℕ
  ri : Function.Injective row
  ci : Function.Injective col
  rank : R → C → Fin U
  along : ∀ x y v, E x y → E x v → col y < col v → rank x y ≤ rank x v
  equal : ∀ x y u v, E x y → E u v → col y < col v →
    rank x y = rank u v → row x ≤ row u

def Increases (o : C → ℕ) (f : C → Fin U) : Prop :=
  ∀ y v, o y < o v → f y ≤ f v

/-- Some occurring label sees at least n different ranks. -/
def Rich (E : R → C → Prop) (U n : ℕ) : Prop :=
  ∀ (o : Ranked E U) (l : C → Fin U), Increases o.col l →
    ∃ (y : C) (S : Finset (Fin U)), n ≤ S.card ∧
      ∀ t ∈ S, ∃ x v, E x v ∧ l v = l y ∧ o.rank x v = t

/-- At most two indices per type can be first or last. -/
theorem middle {T : Type} [Fintype T] (x : Fin b → ℕ) (inj : Function.Injective x)
    (has : Fin b → T → Prop) (large : 2*Fintype.card T < b) :
    ∃ i, ∀ t, has i t → (∃ j, x j < x i ∧ has j t) ∧ (∃ j, x i < x j ∧ has j t) := by
  classical
  by_contra! h
  have bad : ∀ i, ∃ p : Bool × T, has i p.2 ∧
      ∀ j, has j p.2 → if p.1 then x i ≤ x j else x j ≤ x i := by
    intro i
    obtain ⟨t, hit, loss⟩ := h i
    by_cases earlier : ∃ j, x j < x i ∧ has j t
    · refine ⟨(false, t), hit, fun j hj => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_of_not_gt (fun he => loss earlier j he hj)
    · refine ⟨(true, t), hit, fun j hj => ?_⟩
      simp only [↓reduceIte]
      exact le_of_not_gt fun he => earlier ⟨j, he, hj⟩
  choose p hp using bad
  have hi : Function.Injective p := by
    intro i j eq
    have H := hp i
    rw [eq] at H
    have a1 := H.2 j (hp j).1
    have a2 := (hp j).2 i H.1
    apply inj
    split at a1 <;> split at a2 <;> first | contradiction | omega
  have := Fintype.card_le_of_injective p hi
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this
  omega

/-- No U sets of size at most g cover all a-tuples on 2g points. -/
theorem sample (P : Fin U → Finset (Old g)) (pg : 0 < g) (big : U < 2^a) :
    ∃ A : Sample g a, ∀ L, (∀ i, A i ∈ P L) → g < (P L).card := by
  classical
  by_contra! h
  choose f hf using h
  let S (l : Fin U) := if (P l).card ≤ g then P l else ∅
  have sm : ∀ l, (S l).card ≤ g := by
    intro l
    unfold S
    split <;> simp_all only [card_empty, Nat.zero_le]
  have sub : ∀ A i, A i ∈ S (f A) := by
    intro A i
    simp only [S, ite_eq_left (hf A).2]
    exact (hf A).1 i
  have emb : ∀ l, Nonempty (↥(S l) ↪ Fin g) := fun l =>
    Function.Embedding.nonempty_of_card_le (by simpa using sm l)
  let e (l : Fin U) := Classical.choice (emb l)
  let enc (A : Sample g a) : Fin U × (Fin a → Fin g) :=
    (f A, fun i => e (f A) ⟨A i, sub A i⟩)
  have hi : Function.Injective enc := by
    intro A B eq
    have h1 : f A = f B := congrArg Prod.fst eq
    funext i
    have h2 : e (f A) ⟨A i, sub A i⟩ = e (f B) ⟨B i, sub B i⟩ :=
      congrFun (congrArg Prod.snd eq) i
    have HH : ∀ (l r : Fin U), l = r → ∀ (x : ↥(S l)) (y : ↥(S r)),
        e l x = e r y → x.val = y.val := by
      rintro l r rfl x y hxy
      exact congrArg Subtype.val ((e l).injective hxy)
    exact HH _ _ h1 _ _ h2
  have small := Fintype.card_le_of_injective enc hi
  simp only [Sample, Old, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow] at small
  exact (not_lt_of_ge small) (Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos pg))

end QueuePower
