import Mathlib
import conjectures.tilted_r_polynomial_comparison.Statement

/-!
# The point count: definitions

Definitions used by the files `Pt*.lean`, which prove `PointCountClaim` of `Statement.lean`
(plan: `lean_dev/points/PLAN.md`). Vectors are functions `Fin n → K`; a "key" is an injective
map `κ : Fin n → ℕ`, read as a linear order on the coordinates.
-/

namespace TiltedCore

open Finset

variable {n : ℕ} {K : Type} [Field K]

/-- `p` is the top of the vector `c` for the key `κ`: `c p ≠ 0` and `c` vanishes at every
coordinate of larger key. -/
def IsTop (κ : Fin n → ℕ) (c : Fin n → K) (p : Fin n) : Prop :=
  c p ≠ 0 ∧ ∀ e : Fin n, κ p < κ e → c e = 0

/-- The set of tops of the vectors of `W` for the key `κ`. -/
def topSupp (κ : Fin n → ℕ) (W : Submodule K (Fin n → K)) : Set (Fin n) :=
  {p | ∃ c ∈ W, IsTop κ c p}

/-- The vectors vanishing at every coordinate of `S`. -/
def vanishOn (K : Type) [Field K] (S : Set (Fin n)) : Submodule K (Fin n → K) where
  carrier := {c | ∀ e ∈ S, c e = 0}
  add_mem' := by
    intro x y hx hy e he
    simp [hx e he, hy e he]
  zero_mem' := by
    intro e _
    rfl
  smul_mem' := by
    intro r x hx e he
    simp [hx e he]

/-- The key of the reversed order `≥_r`. -/
def revKey (r x : Fin n) : ℕ := n - 1 - keyR r x

/-- The tops for `≤_r`: the last nonzero coordinates of the vectors of `W`. -/
def maxSupp (r : Fin n) (W : Submodule K (Fin n → K)) : Set (Fin n) := topSupp (keyR r) W

/-- The tops for `≥_r`: the first nonzero coordinates (for `≤_r`) of the vectors of `W`. -/
def minSupp (r : Fin n) (W : Submodule K (Fin n → K)) : Set (Fin n) := topSupp (revKey r) W

/-- The cell of `w` for a family of keys `κ k` (one for each step `k`): the flags `V` such that
for each `k` some vector of `V (k+1)` vanishes at `w 0, …, w (k-1)` and has top `w k` for the
key `κ k`. -/
def Cell (κ : Fin n → Fin n → ℕ) (w : Perm n) : Set (Flags K n) :=
  {V | IsFlag V ∧ ∀ k : Fin n, ∃ c ∈ V k.succ,
      (∀ j : Fin n, j < k → c (w j) = 0) ∧ IsTop (κ k) c (w k)}

/-- The cell of `w` for the orders `≤_{a_k}` (it plays the role of GGG's `X°_{w,a}`). -/
def XCell (K : Type) [Field K] (a : Fin n → Fin n) (w : Perm n) : Set (Flags K n) :=
  Cell (fun k => keyR (a k)) w

/-- The cell of `w` for the reversed orders (it plays the role of GGG's `Ω°_{w,a}`). -/
def OCell (K : Type) [Field K] (a : Fin n → Fin n) (w : Perm n) : Set (Flags K n) :=
  Cell (fun k => revKey (a k)) w

/-- `V'` agrees with `V` except possibly at the subspace of dimension `i + 1`. -/
def Adj (i : ℕ) (V V' : Flags K n) : Prop :=
  ∀ j : Fin (n + 1), j.val ≠ i + 1 → V' j = V j

end TiltedCore
