import conjectures.queue_quadratic.Statement
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.CardEmbedding

namespace Packets

/-- Nodes index both parts. Each bag gives the neighbours of its column.
The set below a node includes the node itself. -/
structure Arena (X : Type) (k M H : ℕ) where
  bag : X → Finset X
  below : X → Set X
  level : X → ℕ
  root : X
  start : level root = 0
  self : ∀ t, t ∈ below t
  step : ∀ t, level t < H → ∀ A : Finset X, A ⊆ bag t → A.card < k →
    ∃ f : Fin M → X, Function.Injective f ∧
      (∀ i j y, y ∈ below (f i) → y ∈ below (f j) → i = j) ∧
      ∀ i, level (f i) = level t + 1 ∧ below (f i) ⊆ below t ∧
        t ∉ below (f i) ∧ f i ∈ bag (f i) ∧ A ⊆ bag (f i)
  bags : Decomp (fun x y => x ∈ bag y) k

namespace Words
open Finset
noncomputable section

variable {X : Type} {k M H : ℕ}

private theorem options (k : ℕ) (B : Finset X) :
    ∃ p : Fin (2^k) → Finset X, (∀ i, p i ⊆ B ∧ (p i).card + 1 ≤ max 1 k) ∧
      (B.card ≤ k → ∀ A : Finset X, A ⊆ B → A.card < k → ∃ i, p i = A) := by
  classical
  by_cases hk : B.card ≤ k
  · have h : Fintype.card ↥B.powerset ≤ Fintype.card (Fin (2^k)) := by
      rw [Fintype.card_coe, card_powerset, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) hk
    let e := Classical.choice (Function.Embedding.nonempty_of_card_le h)
    let w : ↥B.powerset := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    let : Nonempty ↥B.powerset := ⟨w⟩
    let g := Function.invFun e
    refine ⟨fun i => if (g i).val.card < k then (g i).val else ∅, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · exact ⟨mem_powerset.mp (g i).property, by omega⟩
      · exact ⟨empty_subset _, by simp⟩
    · intro _ A hs ha
      let a : ↥B.powerset := ⟨A, mem_powerset.mpr hs⟩
      have l : g (e a) = a := Function.leftInverse_invFun e.injective a
      exact ⟨e a, by simp only [l, show a.val = A from rfl, ite_eq_left ha]⟩
  exact ⟨fun _ => ∅, fun _ => ⟨empty_subset _, by simp⟩, fun h => (hk h).elim⟩

abbrev Letter (k M : ℕ) := Fin (2^k) × Fin M
abbrev Word (k M H : ℕ) := {w : List (Letter k M) // w.length ≤ H}

def bagAux (k M H : ℕ) :
    (w : List (Letter k M)) → w.length ≤ H → Finset (Word k M H)
  | [], h => {⟨[], h⟩}
  | a :: w, h => insert ⟨a :: w, h⟩
      ((options k (bagAux k M H w (by simp at h; omega))).choose a.1)

def bag (t : Word k M H) := bagAux k M H t.val t.property

def parent (t : Word k M H) : Word k M H :=
  ⟨t.val.tail, by have := t.property; simp; omega⟩

theorem size (t : Word k M H) : (bag t).card ≤ max 1 k := by
  rcases t with ⟨_ | ⟨⟨i,j⟩,w⟩,h⟩
  · simp [bag, bagAux]
  rw [bag, bagAux]
  exact (card_insert_le _ _).trans ((options k _).choose_spec.1 i).2

theorem owns (t : Word k M H) : t ∈ bag t := by
  rcases t with ⟨_ | ⟨a,w⟩,h⟩ <;> simp [bag, bagAux]

def arena (k M H : ℕ) (hk : 0 < k) : Arena (Word k M H) k M H where
  bag := bag
  below t := {y | t.val <:+ y.val}
  level t := t.val.length
  root := ⟨[], by simp⟩
  start := rfl
  self t := List.suffix_refl _
  step := by
    intro t ht A hA ha
    obtain ⟨i,hi⟩ := (options k (bag t)).choose_spec.2
      ((size t).trans (max_le hk le_rfl)) A hA ha
    let f : Fin M → Word k M H := fun j => ⟨(i,j)::t.val, by simp; omega⟩
    have inj : Function.Injective f := by
      intro j j' he
      simpa [f] using congrArg Subtype.val he
    refine ⟨f, inj, ?_, ?_⟩
    · intro j l y hj hl
      apply inj
      apply Subtype.ext
      exact (List.suffix_iff_eq_drop.mp hj).trans (List.suffix_iff_eq_drop.mp hl).symm
    · intro j
      refine ⟨rfl, fun y hy => (List.suffix_cons _ _).trans hy, ?_, owns _, ?_⟩
      · intro hc
        have hle := List.IsSuffix.length_le hc
        simp [f] at hle
        omega
      · unfold bag f
        rw [bagAux]
        exact hi ▸ subset_insert _ _
  bags := {
    Node := Word k M H
    finite := (List.finite_length_le _ _).to_subtype
    root := ⟨[], by simp⟩
    parent := parent
    depth := fun t => t.val.length
    rootParent := rfl
    down := by
      rintro ⟨_ | ⟨a,w⟩,h⟩ hn
      · exact (hn rfl).elim
      · simp [parent]
    rows := bag
    cols := fun t => {t}
    bound := by
      intro t
      rw [card_singleton]
      exact Nat.add_le_add_right ((size t).trans (max_le hk le_rfl)) _
    cover := fun x y h => ⟨y,h,mem_singleton_self _⟩
    rowTree := by
      intro x
      refine ⟨x, owns x, ?_⟩
      rintro ⟨_ | ⟨a,w⟩,h⟩ hx ne
      · simp [bag, bagAux] at hx
        exact (ne hx.symm).elim
      · rw [bag, bagAux, mem_insert] at hx
        refine ⟨by simp, ?_⟩
        exact ((options k _).choose_spec.1 a.1).1 (hx.resolve_left (Ne.symm ne))
    colTree := fun x => ⟨x, mem_singleton_self _, fun i hi ne =>
      (ne (mem_singleton.mp hi).symm).elim⟩
  }

end
end Words
end Packets
