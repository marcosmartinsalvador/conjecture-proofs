import conjectures.queue_by_stack.Statement
import conjectures.queue_by_stack.Classical

/-!
# The statement about orderings

`Core` is a statement about orderings of `ℤ/2^m` only (no graphs). The graph half of the
proof (`Graph.lean`) shows that `Core` implies `NoBound`; the analytic half (`Main.lean`)
proves `Core` from the three classical theorems of `Classical.lean`.
-/

namespace QueueByStack

/-- What a layout with few queues forces on the `2^m` points `ℤ/2^m` (proved in `Forced.lean`).
`S i` are the `64 m` residues, the `i`-th reflection is `x ↦ S i - x`, `Y x` is the rank of the
point `x` in the queue order, and `C i` is a colouring of the points with `K` colours.
* `Y` is a bijection from the points to `{0, …, 2^m - 1}`;
* on every colour class of `C i` the `i`-th reflection is strictly increasing in `Y`;
* the colour of the reflected point is determined by the colour of the point;
* for every `j ≤ m`, the pairs (first `j` binary digits of `x`, first `j` binary digits of
  `Y x`), both written with `m` digits, take at most `2 K 2^j` values. -/
structure Constraints (m K : ℕ) (S : Fin (64 * m) → ZMod (2 ^ m)) (Y : ZMod (2 ^ m) → ℕ)
    (C : Fin (64 * m) → ZMod (2 ^ m) → Fin K) : Prop where
  rank_injective : Function.Injective Y
  rank_lt : ∀ x, Y x < 2 ^ m
  increasing : ∀ i x x', C i x = C i x' → Y x < Y x' → Y (S i - x) < Y (S i - x')
  colour_of_image : ∀ i x x', C i x = C i x' → C i (S i - x) = C i (S i - x')
  support : ∀ j, j ≤ m →
    (Finset.univ.image fun x : ZMod (2 ^ m) =>
      (x.val / 2 ^ (m - j), Y x / 2 ^ (m - j))).card ≤ 2 * K * 2 ^ j

/-- The statement about orderings: for every
exponent `c`, for all large `m` there are `64 m` residues modulo `2^m` such that no ordering
`Y` of the points and no colourings with `m ^ c` colours satisfy the constraints. -/
def Core : Prop :=
  ∀ c : ℕ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ S : Fin (64 * m) → ZMod (2 ^ m),
    ∀ (Y : ZMod (2 ^ m) → ℕ) (C : Fin (64 * m) → ZMod (2 ^ m) → Fin (m ^ c)),
      ¬ Constraints m (m ^ c) S Y C

end QueueByStack
