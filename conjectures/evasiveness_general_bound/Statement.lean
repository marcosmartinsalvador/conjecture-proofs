import Mathlib

/-!
# Monotone graph properties need (3/8 − o(1)) n² questions

`Claim` says: every nontrivial monotone property of graphs on `n` vertices needs, for large `n`, at
least `(3/8 − ε) n²` questions "is this pair an edge?" in the worst case.
-/

namespace Evasive

/-- `DecidedIn f d`: some decision tree of depth at most `d` computes `f`. The tree asks questions
"is `x a` true?" about the unknown answers `x`. Either it asks nothing and `f` is constant; or it
asks some `a` first and goes on, after each of the two answers, with a tree of depth at most `d`;
then its own depth is at most `d + 1`. -/
inductive DecidedIn {α : Type} : ((α → Bool) → Prop) → ℕ → Prop
  | const (b : Prop) (d : ℕ) : DecidedIn (fun _ => b) d
  | ask (a : α) (f₀ f₁ : (α → Bool) → Prop) (d : ℕ) : DecidedIn f₀ d → DecidedIn f₁ d →
      DecidedIn (fun x => if x a = true then f₁ x else f₀ x) (d + 1)

/-- The pairs of distinct vertices of a graph on `Fin n`: the possible questions. -/
abbrev Pair (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- The graph whose edges are the pairs answered `true`. -/
def graphOf {n : ℕ} (x : Pair n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ h : ¬ e.IsDiag, x ⟨e, h⟩ = true}

end Evasive

/-- For every `ε > 0` and all large `n`, if a decision tree of depth
at most `d` computes a nontrivial monotone (increasing or decreasing) property `P` of graphs on
`Fin n`, invariant under renaming the vertices, then `d` is at least `(3/8 − ε) n²`. -/
def Claim : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ P : SimpleGraph (Fin n) → Prop,
    ((∀ G H : SimpleGraph (Fin n), G ≤ H → P G → P H) ∨
      (∀ G H : SimpleGraph (Fin n), G ≤ H → P H → P G)) →
    (∀ (G : SimpleGraph (Fin n)) (σ : Fin n ≃ Fin n), P (G.map σ.toEmbedding) ↔ P G) →
    (∃ G, P G) → (∃ G, ¬ P G) →
    ∀ d : ℕ, Evasive.DecidedIn (fun x : Evasive.Pair n → Bool => P (Evasive.graphOf x)) d →
      ((3 : ℝ) / 8 - ε) * (n : ℝ) ^ 2 ≤ d
