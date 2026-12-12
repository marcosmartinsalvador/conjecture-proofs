import Mathlib.Data.Sym.Sym2
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace TripartiteC7

/-- The vertices of the complete tripartite graph `K_{r,s,t}`: three parts with `r`, `s` and
`t` vertices. -/
abbrev V (r s t : ℕ) : Type := Fin r ⊕ Fin s ⊕ Fin t

/-- The part (0, 1 or 2) that a vertex lies in. Two vertices are joined by an edge of
`K_{r,s,t}` exactly when they lie in different parts. -/
def part {r s t : ℕ} : V r s t → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- `K_{r,s,t}` has a decomposition into 7-cycles: there are `n` cycles, the `k`-th one being
the cyclic sequence `c k 0, c k 1, c k 2, c k 3, c k 4, c k 5, c k 6` (the index is in `Fin 7`, so `i + 1` is
taken modulo 7), such that
* the seven vertices of each cycle are distinct,
* consecutive vertices of a cycle lie in different parts (so the seven sides are edges), and
* every edge `{u, v}` of `K_{r,s,t}` is a side of exactly one cycle, at exactly one position. -/
def HasC7Decomposition (r s t : ℕ) : Prop :=
  ∃ (n : ℕ) (c : Fin n → Fin 7 → V r s t),
    (∀ k, Function.Injective (c k)) ∧
    (∀ k i, part (c k i) ≠ part (c k (i + 1))) ∧
    ∀ u v : V r s t, part u ≠ part v →
      ∃! p : Fin n × Fin 7, s(c p.1 p.2, c p.1 (p.2 + 1)) = s(u, v)

end TripartiteC7

/-- The length-seven case of Billington's question, §2.4. -/
def Claim : Prop :=
  ∀ r s t : ℕ, 0 < r → r ≤ s → s ≤ t →
    (TripartiteC7.HasC7Decomposition r s t ↔
      7 ≤ r + s + t ∧ r % 2 = s % 2 ∧ s % 2 = t % 2 ∧
      7 ∣ r * s + r * t + s * t ∧ t * (r + s) ≤ 6 * r * s)
