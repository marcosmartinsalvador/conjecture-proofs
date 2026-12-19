import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace TripartiteOdd

/-- The vertices of the complete tripartite graph `K_{r,s,t}`: three parts with `r`, `s` and
`t` vertices. -/
abbrev V (r s t : ℕ) : Type := Fin r ⊕ Fin s ⊕ Fin t

/-- The part (0, 1 or 2) that a vertex lies in. Two vertices are joined by an edge of
`K_{r,s,t}` exactly when they lie in different parts. -/
def part {r s t : ℕ} : V r s t → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

/-- `K_{r,s,t}` has a decomposition into cycles of length `L`: there are `n` cycles, the
`k`-th one being the cyclic sequence `c k 0, c k 1, ..., c k (L - 1)` (the index is in
`Fin L`, so `i + 1` is taken modulo `L`), such that
* the `L` vertices of each cycle are distinct,
* consecutive vertices of a cycle lie in different parts (so the `L` sides are edges), and
* every edge `{u, v}` of `K_{r,s,t}` is a side of exactly one cycle, at exactly one position. -/
def HasCycleDecomposition (L r s t : ℕ) [NeZero L] : Prop :=
  ∃ (n : ℕ) (c : Fin n → Fin L → V r s t),
    (∀ k, Function.Injective (c k)) ∧
    (∀ k i, part (c k i) ≠ part (c k (i + 1))) ∧
    ∀ u v : V r s t, part u ≠ part v →
      ∃! p : Fin n × Fin L, s(c p.1 p.2, c p.1 (p.2 + 1)) = s(u, v)

end TripartiteOdd

/-- Decompositions of complete tripartite graphs `K_{r,s,t}` into cycles of one odd length
`2k + 1 ≥ 9` (Billington's question, §2.4).

1. Necessary conditions, for all positive `r ≤ s ≤ t`: the three sizes have the same parity,
   `2k + 1` divides the number of edges, `t (r + s) ≤ 2k r s`, and the further test
   `(2k + 1)(s + t) ≤ 2 (rs + rt + st)` (a vertex of the smallest part lies on `(s + t)/2`
   different cycles).
2. A common divisor: if `m ≥ ⌊(k - 1)/2⌋`, the three sizes are divisible by `g = 4m`,
   `(2k + 1) g²` divides the number of edges and `t (r + s) ≤ 2k r s`, the decomposition
   exists.
3. One end of the boundary `t (r + s) = 2k r s`: the sizes `r, (2k - 1) r, (2k - 1) r`.
4. The other end: the sizes `r, r, k r`, whenever the parity test and the further test of
   item 1 hold (`r` even if `k` is even, and `k + 1 ≤ 2r`).
5. Large parts: if `2·10⁹ k⁸ ≤ r ≤ s ≤ t`, the decomposition exists exactly when the three
   sizes have the same parity, `2k + 1` divides the number of edges and
   `t (r + s) ≤ 2k r s`. -/
def Claim : Prop :=
  (∀ k r s t : ℕ, 4 ≤ k → 0 < r → r ≤ s → s ≤ t →
    TripartiteOdd.HasCycleDecomposition (2 * k + 1) r s t →
      r % 2 = s % 2 ∧ s % 2 = t % 2 ∧ (2 * k + 1) ∣ r * s + r * t + s * t ∧
      t * (r + s) ≤ 2 * k * r * s ∧ (2 * k + 1) * (s + t) ≤ 2 * (r * s + r * t + s * t)) ∧
  (∀ k m r s t : ℕ, 4 ≤ k → (k - 1) / 2 ≤ m → 0 < r → r ≤ s → s ≤ t →
    4 * m ∣ r → 4 * m ∣ s → 4 * m ∣ t →
    (2 * k + 1) * (4 * m) ^ 2 ∣ r * s + r * t + s * t → t * (r + s) ≤ 2 * k * r * s →
      TripartiteOdd.HasCycleDecomposition (2 * k + 1) r s t) ∧
  (∀ k r : ℕ, 4 ≤ k → 0 < r →
    TripartiteOdd.HasCycleDecomposition (2 * k + 1) r ((2 * k - 1) * r) ((2 * k - 1) * r)) ∧
  (∀ k r : ℕ, 4 ≤ k → 0 < r → (k % 2 = 0 → r % 2 = 0) → k + 1 ≤ 2 * r →
    TripartiteOdd.HasCycleDecomposition (2 * k + 1) r r (k * r)) ∧
  (∀ k r s t : ℕ, 4 ≤ k → 2000000000 * k ^ 8 ≤ r → r ≤ s → s ≤ t →
    (TripartiteOdd.HasCycleDecomposition (2 * k + 1) r s t ↔
      r % 2 = s % 2 ∧ s % 2 = t % 2 ∧ (2 * k + 1) ∣ r * s + r * t + s * t ∧
      t * (r + s) ≤ 2 * k * r * s))
