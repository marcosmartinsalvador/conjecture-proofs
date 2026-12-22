import conjectures.online_chains.Statement
import conjectures.online_chains.Basic

/-! The local game, as an interface between its solution and the step back to posets. -/

namespace OnlineChains
open Finset
open scoped Classical

/-- A way to win the local game of size `n` for ever, from `k` colours on each of the `n * n` pairs.
`Inv G c` says that the state "core `G`, `c a b` colours private to the pair `(a, b)`" is good. -/
structure Strategy (n k : ℕ) where
  Inv : Rel n → (Fin n → Fin n → ℕ) → Prop
  start : Inv (fun _ _ => True) (fun _ _ => k)
  mono : ∀ G c c', Inv G c → (∀ a b, c a b ≤ c' a b) → Inv G c'
  pos : ∀ G c, IsCore G → Inv G c → ∀ a b, G a b → 0 < c a b
  step : ∀ (H : Rel n) (c : Fin n → Fin n → ℕ) (G₁ G₂ : Rel n), IsCore H → IsCore G₁ → IsCore G₂ →
    (∀ l m t, G₁ l m → G₂ m t → H l t) → Inv H c →
    ∃ x : Fin n → Fin n → Fin n → ℕ, (∀ l m t, x l m t ≠ 0 → G₁ l m ∧ G₂ m t) ∧
      (∀ l t, ∑ m, x l m t ≤ c l t) ∧
      Inv G₁ (fun l m => ∑ t, x l m t) ∧ Inv G₂ (fun m t => ∑ l, x l m t)

end OnlineChains
