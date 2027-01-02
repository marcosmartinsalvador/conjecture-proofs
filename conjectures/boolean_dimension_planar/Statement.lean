import Mathlib

/-!
Nešetřil and Pudlák (1989) asked whether planar orders have bounded Boolean dimension. Blake, Micek and
Trotter (arXiv:2206.06942) ask this for orders with a planar cover graph (Problem A), and whether planar
digraphs have reachability labels of `O(log n)` bits (Problem C). The claim says yes to both.
-/

namespace BooleanDimensionPlanar

/-- The digraph `G` is planar: its vertices can be placed at different points of the plane such that the
straight segments that join the ends of two edges meet at most in common ends. Directions play no role,
and two edges between the same two vertices are drawn as one. (By the theorem of Wagner and Fáry
straight segments are no restriction.) -/
def Planar {V : Type} (G : V → V → Prop) : Prop :=
  ∃ φ : V → ℝ × ℝ, Function.Injective φ ∧
    ∀ a b c d : V, G a b → G c d → s(a, b) ≠ s(c, d) →
      ∀ p ∈ segment ℝ (φ a) (φ b) ∩ segment ℝ (φ c) (φ d),
        (p = φ a ∨ p = φ b) ∧ (p = φ c ∨ p = φ d)

/-- The order on `α` has Boolean dimension at most `d`: there are `d` linear orders and a function `Φ`
of `d` truth values such that, for different `x` and `y`, the answers to the questions "is `x`
before `y` in the `i`-th linear order?" decide through `Φ` whether `x < y`. -/
def BooleanDimensionLE (α : Type) [PartialOrder α] (d : ℕ) : Prop :=
  ∃ (L : Fin d → LinearOrder α) (Φ : (Fin d → Prop) → Prop),
    ∀ x y : α, x ≠ y → (x < y ↔ Φ fun i => (L i).lt x y)

/-- Every finite partial order with a planar cover graph has Boolean dimension at most `d`. -/
def BoundedBy (d : ℕ) : Prop :=
  ∀ (α : Type) [Finite α] [PartialOrder α], Planar (fun x y : α => x ⋖ y) → BooleanDimensionLE α d

/-- Planar digraphs have reachability labels of `O(log n)` bits: there are a constant `C` and one rule
`D` such that the vertices of every planar digraph with `n` vertices can be given labels of at most
`C (log₂ n + 1)` bits, and `D` tells from the labels of `u` and `v` alone whether there is a directed
path from `u` to `v`. -/
def LogLabels : Prop :=
  ∃ (C : ℕ) (D : List Bool → List Bool → Bool),
    ∀ (V : Type) [Finite V] (G : V → V → Prop), Planar G →
      ∃ l : V → List Bool, (∀ v, (l v).length ≤ C * (Nat.log 2 (Nat.card V) + 1)) ∧
        ∀ u v, Relation.ReflTransGen G u v ↔ D (l u) (l v) = true

end BooleanDimensionPlanar

open BooleanDimensionPlanar in
/-- Every finite partial order with a planar cover graph has Boolean dimension at most 3922, and planar
digraphs have reachability labels of `O(log n)` bits. -/
def Claim : Prop := BoundedBy 3922 ∧ LogLabels
